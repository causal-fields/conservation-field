package field

import (
	"math"
	"slices"
	"sort"
)

const (
	gap             = 8
	rangeEvery      = 8
	fanout          = 2
	memory          = 6
	horizon         = 96
	friction        = 0.25
	frictionHorizon = 8
	// Until an edge has ranged once, a probe must outlive the unknown round
	// trip. Doubling from 16 steps reaches any WAN RTT in a few probes, while
	// a fixed expiry shorter than the RTT would reissue forever.
	unrangedBackoff = 16
	maxBackoff      = 2048
	// n*(n+1)+2*Epoch stays below MaxInt64 for n below this bound.
	maxProbeSerial = 3_000_000_000
)

var smooth = 1 - math.Exp(-1.0/memory)

type key struct{ epoch, q int64 }

func (k key) newer(o key) bool { return k.epoch > o.epoch || k.epoch == o.epoch && k.q > o.q }

type hint struct {
	k         key
	a, demand int64
}
type edge struct {
	k, served                                                        key
	a, r, dq, pulse, seen, lastProbe, probe, serial, echo, peerProbe int64
	openCI, openStep, unacked, lastEcho, anchorI, anchorJ            int64
	backoff                                                          int64
	hold, afterCredit, ranged, anchored, healing, peerHealing        bool
	w, variance, rttCI, u, v, cycle                                  float64
}

func (b *edge) limit() float64 { return 5 * (b.w + 3*math.Sqrt(b.variance)) }
func (b *edge) nu() float64 {
	if b.cycle == 0 {
		return 0
	}
	return b.v * b.w / b.cycle
}
func (e *engine) retired(j int) bool { return e.Frozen[j] || e.Contracts[j] != nil }

func (e *engine) expired(b *edge) bool {
	if !b.ranged {
		return e.step-b.openStep > b.backoff
	}
	return float64(e.step-b.openStep) > max(b.limit(), 2*gap, float64(2*e.N))
}
func (e *engine) stale(b *edge) bool {
	return b.seen < 0 || float64(e.step-b.seen) > max(float64(e.N), 2*gap, b.limit())
}
func (e *engine) packet(j int, tag string, ping bool) Packet {
	e.seq++
	b := &e.edges[j]
	p := Packet{Tag: tag, From: e.ID, To: j, Epoch: e.Epoch, Q: e.seq, S: e.Sent[j], R: e.recv[j], A: e.available(), C: e.requests, AQ: b.echo}
	if b.healing {
		p.H = 1
	}
	b.echo = 0
	if !ping {
		return p
	}
	b.lastProbe = e.step
	if (b.probe == 0 || e.expired(b)) && e.Epoch+b.serial < maxProbeSerial {
		if b.probe != 0 {
			if !b.ranged {
				b.backoff = min(2*b.backoff, maxBackoff)
			} else {
				// An already-ranged edge whose probe expired (e.g. sudden RTT jump
				// or a dropped WAN probe) drops back to local-step exponential
				// backoff sized from its prior RTT so it re-ranges cleanly.
				b.ranged = false
				b.backoff = min(max(unrangedBackoff, int64(math.Ceil(2*b.w))), maxBackoff)
			}
		}
		b.serial++
		n := e.Epoch + b.serial
		b.probe = n*(n+1) + 2*e.Epoch
		// Only an even probe ranges, so probes stay even until both RTT and
		// demand cycle have closed once on this edge.
		if b.ranged && b.cycle > 0 && b.serial%rangeEvery != 0 {
			b.probe++
		}
		p.P = b.probe
		b.openCI = e.requests
		b.openStep = e.step
		b.afterCredit = b.hold
	}
	if e.N-1 > fanout {
		for range e.N - 2 {
			e.cursor = (e.cursor + 1) % e.N
			for e.cursor == e.ID || e.cursor == j {
				e.cursor = (e.cursor + 1) % e.N
			}
			h := &e.edges[e.cursor]
			if h.seen >= 0 && !e.retired(e.cursor) {
				p.HintID = int64(e.cursor)
				p.HintEpoch = h.k.epoch
				p.HintQ = h.k.q
				p.HintA = h.a
				p.HintDemand = int64(math.RoundToEven(h.nu() * 1000))
				break
			}
		}
	}
	return p
}
func (e *engine) emit(j int, tag string, ping bool) { e.out = append(e.out, e.packet(j, tag, ping)) }
func (e *engine) closeProbe(b *edge) {
	if b.probe%2 == 0 {
		flight := float64(e.requests - b.openCI)
		beta := smooth
		if !b.ranged {
			beta = 1
		}
		diff := float64(max(1, e.step-b.openStep)) - b.w
		b.w += beta * diff
		b.variance = (1 - beta) * (b.variance + beta*diff*diff)
		if e.pooled {
			e.pool += smooth * (flight - e.pool)
		} else {
			e.pool = flight
			e.pooled = true
		}
		b.rttCI += beta * (flight - b.rttCI)
		b.ranged = true
		b.backoff = unrangedBackoff
	}
	b.probe = 0
	if b.afterCredit {
		b.hold = false
	}
}
func (e *engine) observe(b *edge, cj int64, echo, pulse bool) {
	if b.anchored && cj >= b.anchorJ {
		du, dv := float64(e.requests-b.anchorI), float64(cj-b.anchorJ)
		weight := smooth
		if pulse && b.cycle > 0 && dv > memory*max(1, b.v) && dv > 2*du {
			weight = dv / (dv + memory*b.v)
		} else if !echo {
			return
		} else if b.cycle == 0 {
			weight = 1
		}
		b.u += weight * (du - b.u)
		b.v += weight * (dv - b.v)
		b.cycle += weight * (float64(max(1, e.step-b.lastEcho)) - b.cycle)
	} else if !echo {
		return
	}
	b.anchored = true
	b.anchorI = e.requests
	b.anchorJ = cj
	b.lastEcho = e.step
}
func (e *engine) receive(p Packet) {
	j := p.From
	b := &e.edges[j]
	advanced := p.S > e.recv[j]
	if advanced {
		if p.S > e.Witness[j] {
			e.log(record{Kind: RecordReceipt, A: int64(j), B: p.S})
		}
		e.recv[j] = p.S
		b.hold = true
		b.afterCredit = false
	}
	k := key{p.Epoch, p.Q}
	fresh := k.newer(b.k)
	if fresh {
		if p.Epoch != b.k.epoch {
			b.echo = 0
			b.peerProbe = 0
			b.u = 0
			b.v = 0
			b.cycle = 0
			b.anchored = false
		} else if e.stale(b) {
			b.anchored = false
		}
		if p.R == e.Sent[j] {
			b.unacked = -1
		} else if p.R > b.r || b.unacked < 0 {
			b.unacked = e.step
		}
		b.k = k
		b.peerHealing = p.H == 1
		b.a = p.A
		b.r = p.R
		b.dq = p.C
		b.seen = e.step
		if p.Tag == PL {
			b.pulse = e.step
		}
	}
	if p.HintEpoch > 0 {
		hk := key{p.HintEpoch, p.HintQ}
		if hk.newer(e.hints[p.HintID].k) {
			e.hints[p.HintID] = hint{hk, p.HintA, p.HintDemand}
		}
	}
	echo := b.probe != 0 && p.AQ == b.probe && p.Epoch == b.k.epoch
	pulse := fresh && p.Tag == PL
	if echo {
		// The echo rides on a packet that carries the peer's full cumulative
		// Sent, so this incarnation's recv for j is rebuilt.
		b.healing = false
		e.closeProbe(b)
	}
	if echo || pulse {
		e.observe(b, p.C, echo, pulse)
	}
	newProbe := p.Epoch == b.k.epoch && p.P > b.peerProbe
	if newProbe {
		b.peerProbe = p.P
		b.echo = p.P
	}
	urgent := p.R < e.Sent[j] || p.Tag == PL
	if advanced || newProbe || urgent && fresh {
		e.emit(j, ST, false)
	}
}
func (e *engine) low(a int64) bool {
	for i := range e.edges {
		b := &e.edges[i]
		if float64(a) <= max(2, gap/max(1, b.w))*b.rttCI {
			return true
		}
	}
	return false
}
func (e *engine) afterRequest() {
	a := e.available()
	if e.lastPulse == e.step || !e.low(a) {
		return
	}
	sum := a
	var rich []int
	stock := func(j int) int64 { b := e.edges[j]; return max(0, satAdd(b.a, e.Sent[j]-b.r)) }
	for j := range e.edges {
		if e.retired(j) || e.stale(&e.edges[j]) {
			continue
		}
		s := stock(j)
		sum = satAdd(sum, s)
		if s > max(0, a) {
			rich = append(rich, j)
		}
	}
	if sum <= 0 || len(rich) == 0 {
		return
	}
	sort.Slice(rich, func(i, j int) bool {
		x, y := rich[i], rich[j]
		return stock(x) > stock(y) || stock(x) == stock(y) && x > y
	})
	e.lastPulse = e.step
	for _, j := range rich[:min(len(rich), fanout)] {
		e.emit(j, PL, false)
	}
	select {
	case e.kick <- struct{}{}:
	default:
	}
}
func (e *engine) targets() []int {
	var due []int
	for j := range e.edges {
		b := &e.edges[j]
		if j == e.ID || e.retired(j) {
			continue
		}
		if b.probe != 0 && b.echo == 0 && b.unacked < 0 && !e.expired(b) {
			continue
		}
		if b.lastProbe < 0 || b.probe != 0 && e.expired(b) || b.ranged && b.cycle == 0 && b.probe == 0 || float64(e.step-b.lastProbe) >= max(gap, b.w) {
			due = append(due, j)
		}
	}
	if len(due) <= fanout {
		return due
	}
	priority := func(j int) int64 {
		b := e.edges[j]
		if b.unacked >= 0 {
			return b.lastProbe - 1
		}
		return b.lastProbe
	}
	oldest := due[0]
	for _, j := range due[1:] {
		x, y := priority(j), priority(oldest)
		s, t := e.edges[j].seen, e.edges[oldest].seen
		if x < y || x == y && (s < t || s == t && (j-e.ID+e.N)%e.N < (oldest-e.ID+e.N)%e.N) {
			oldest = j
		}
	}
	low := e.low(e.available())
	best := -1
	score := math.Inf(-1)
	for _, j := range due {
		if j == oldest {
			continue
		}
		b := &e.edges[j]
		h := e.hints[j]
		stock, demand := satAdd(b.a, e.Sent[j]-b.r), b.nu()
		if h.k.newer(b.k) && (low || h.a <= 0 || e.step-b.lastProbe > gap) {
			stock = h.a
			demand = float64(h.demand) / 1000
		}
		g := demand / (1 + float64(max(0, stock)))
		if low {
			g = float64(stock)
		}
		if g > score || g == score && b.lastProbe < e.edges[best].lastProbe {
			best = j
			score = g
		}
	}
	return []int{oldest, best}
}
func (e *engine) wake() {
	e.step++
	debt := e.available() < 0
	urgent := false
	for j := range e.edges {
		b := &e.edges[j]
		if j == e.ID || e.retired(j) {
			continue
		}
		if e.Epoch > 1 && e.step == 1 || debt && b.seen < 0 {
			e.emit(j, PL, false)
		}
		if b.pulse >= e.lastControl || b.seen >= 0 && b.a <= 0 {
			urgent = true
		}
	}
	targets := e.targets()
	if e.step-e.lastControl >= 2 || urgent {
		e.control(targets)
	}
	for _, j := range targets {
		e.emit(j, ST, true)
	}
}

type peer struct {
	j         int
	b         *edge
	stock, nu float64
	inflight  int64
}
type candidate struct {
	flow float64
	j    int
	room int64
}

func (e *engine) control(targets []int) {
	elapsed := e.step - e.lastControl
	e.lastControl = e.step
	a := e.available()
	if a <= 0 {
		return
	}
	var peers []peer
	A := float64(a)
	var cuts, local, remote, rtt, flights, width float64
	allPositive := true
	for j := range e.edges {
		b := &e.edges[j]
		if e.stale(b) || e.retired(j) {
			continue
		}
		in := e.Sent[j] - b.r
		nu := b.nu()
		aj := float64(max(0, satAdd(b.a, in)))
		if b.a > 0 {
			aj = float64(in) + max(0, float64(b.a)-(float64(e.step-b.seen)+b.w/2)*nu/b.w)
		}
		peers = append(peers, peer{j, b, aj, nu, in})
		A += aj
		allPositive = allPositive && aj > 0
		flights += nu
		if b.cycle > 0 {
			cuts++
			local += b.u / b.cycle
			remote += b.v / b.cycle
			rtt += b.u * b.w / b.cycle
			width += b.w
		}
	}
	if cuts == 0 {
		return
	}
	local /= cuts
	total := local + remote
	if total == 0 {
		return
	}
	req := A / max(rtt/cuts+flights, 1)
	alpha := 1 / (1 + math.Pow(req/horizon, 2))
	prior := (1 - alpha) / (cuts + 1)
	wi := prior + alpha*local/total
	barrier := 0.0
	if allPositive {
		barrier = (1-alpha)*math.Sqrt(wi*(1-wi)*A) + alpha*A*wi*friction*req/(req+frictionHorizon)
	}
	reserve := int64(max(math.RoundToEven(local*width/(2*cuts)), math.Ceil(A*wi+barrier-0.5)))
	free := a - reserve
	if a == 1 {
		free = 1
	}
	if free <= 0 {
		return
	}
	ni := e.pool
	if ni < smooth {
		ni = 0
	}
	colder := slices.ContainsFunc(peers, func(p peer) bool { return p.stock >= 1 && p.nu < ni })
	var choices []candidate
	var sum float64
	for _, p := range peers {
		b := p.b
		// A negative report requests replay only. Its missing credit may be from another edge.
		// No gift crosses an edge whose recv is still being rebuilt on either side.
		if b.healing || b.peerHealing || b.a < 0 || b.cycle == 0 || b.hold && b.a != 0 && b.pulse < e.step-elapsed {
			continue
		}
		unacked := 0.0
		if b.unacked >= 0 {
			unacked = float64(e.step - b.unacked)
		}
		if p.inflight > 0 && unacked > b.limit() {
			continue
		}
		avg := (b.u + b.v) * 0.5
		u, v := (1-alpha)*avg+alpha*b.u, (1-alpha)*avg+alpha*b.v
		if u+v == 0 {
			continue
		}
		room := max(2, int64(math.Ceil(2.2*p.nu+1))) - p.inflight
		if room <= 0 {
			continue
		}
		qStar := (float64(a)*v - p.stock*u) / (u + v)
		if qStar <= 0 {
			continue
		}
		flow := p.nu
		if a == 1 {
			if !(p.stock == 0 && p.inflight == 0 && ni < 0.45 && b.v > 0 && b.v > 2*b.u && b.dq > 0 && (key{b.k.epoch, b.dq}).newer(b.served) && !colder) {
				continue
			}
			room = 1
		} else {
			deficit := A*(prior+alpha*(b.v/b.cycle)/total) - p.stock
			if deficit <= 0 || qStar < 1 && p.stock != 0 {
				continue
			}
			w := max(b.w, unacked)
			if b.probe != 0 && b.probe%2 == 0 {
				w = max(w, float64(e.step-b.openStep))
			}
			gamma := -math.Expm1(-float64(elapsed) / (math.Exp(1-alpha) * w))
			flow = gamma * min(qStar, deficit)
			if p.stock == 0 || deficit >= 1 && req < horizon/2 {
				flow = max(1, flow)
			}
			flow = min(float64(room), flow)
		}
		choices = append(choices, candidate{flow, p.j, room})
		sum += flow
	}
	if len(choices) == 0 {
		return
	}
	scale := min(1, float64(free)/sum)
	sort.Slice(choices, func(i, j int) bool {
		x, y := choices[i], choices[j]
		return x.flow > y.flow || x.flow == y.flow && x.j > y.j
	})
	for _, c := range choices {
		if free == 0 {
			break
		}
		b := &e.edges[c.j]
		d := int64(math.RoundToEven(c.flow * scale))
		if b.a <= 0 || a == 1 {
			d = max(1, d)
		}
		d = min(d, free, c.room)
		if d == 0 {
			continue
		}
		if err := e.transfer(c.j, d); err != nil {
			panic(err)
		}
		if a == 1 {
			e.coalesced++
		}
		b.served = key{b.k.epoch, b.dq}
		if b.unacked < 0 {
			b.unacked = e.step
		}
		free -= d
		if !slices.Contains(targets, c.j) {
			e.emit(c.j, ST, false)
		}
	}
}
