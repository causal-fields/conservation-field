package field

import (
	"container/heap"
	"context"
	"crypto/ecdh"
	"crypto/sha256"
	"errors"
	"fmt"
	"math/rand/v2"
	"net"
	"reflect"
	"slices"
	"sync"
	"testing"
	"time"
)

// mkProxy is a ledger-less, keyless loopback fault injector: asymmetric
// latency, random jitter, drops and duplicates. It re-validates the payload of
// every node-originated datagram with ValidateMultiKeyZeroTimeFrame and
// forwards the authenticated datagram unchanged.
type mkProxyStats struct {
	Captured, ZeroTimeOK, Bad, Dropped, Duplicated, Forwarded, Bytes, Empty, MaxSize int
}
type mkDelayed struct {
	due time.Time
	b   []byte
	to  int
}
type mkQueue []mkDelayed

func (q mkQueue) Len() int           { return len(q) }
func (q mkQueue) Less(i, j int) bool { return q[i].due.Before(q[j].due) }
func (q mkQueue) Swap(i, j int)      { q[i], q[j] = q[j], q[i] }
func (q *mkQueue) Push(x any)        { *q = append(*q, x.(mkDelayed)) }
func (q *mkQueue) Pop() any          { o := *q; x := o[len(o)-1]; *q = o[:len(o)-1]; return x }

type mkRawDatagram struct {
	raw  []byte
	port int
}

type mkProxy struct {
	conn    *net.UDPConn
	n, keys int
	addrs   []*net.UDPAddr
	rawCh   chan mkRawDatagram
	mu      sync.Mutex
	rng     *rand.Rand
	queue   mkQueue
	wake    chan struct{}
	stats   mkProxyStats
	wg      sync.WaitGroup
	done    chan struct{}
}

func newMKProxy(t *testing.T, n, keys int, seed uint64) *mkProxy {
	conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	check(t, conn.SetReadBuffer(4<<20))
	_ = conn.SetReadBuffer(7 << 20)
	check(t, conn.SetWriteBuffer(4<<20))
	p := &mkProxy{conn: conn, n: n, keys: keys, addrs: make([]*net.UDPAddr, n), rawCh: make(chan mkRawDatagram, 65536), rng: rand.New(rand.NewPCG(seed, 0x5eed)), wake: make(chan struct{}, 1), done: make(chan struct{})}
	p.wg.Go(p.readLoop)
	p.wg.Go(p.ingestLoop)
	p.wg.Go(p.sendLoop)
	t.Cleanup(func() { close(p.done); conn.Close(); p.wg.Wait() })
	return p
}
func (p *mkProxy) snapshot() mkProxyStats { p.mu.Lock(); defer p.mu.Unlock(); return p.stats }
func (p *mkProxy) readLoop() {
	defer close(p.rawCh)
	buf := make([]byte, 2048)
	for {
		size, src, err := p.conn.ReadFromUDP(buf)
		if err != nil {
			return
		}
		p.rawCh <- mkRawDatagram{raw: slices.Clone(buf[:size]), port: src.Port}
	}
}
func (p *mkProxy) ingestLoop() {
	for pkt := range p.rawCh {
		raw := pkt.raw
		size := len(raw)
		f, err := MultiKeyFrame{}, ErrMKWire
		if size >= WireTagSize {
			f, err = ValidateMultiKeyZeroTimeFrame(raw[:size-WireTagSize], p.n, p.keys)
		}
		p.mu.Lock()
		p.stats.Captured++
		p.stats.MaxSize = max(p.stats.MaxSize, size)
		if err != nil || p.addrs[f.From] == nil || p.addrs[f.From].Port != pkt.port {
			p.stats.Bad++
			p.mu.Unlock()
			continue
		}
		p.stats.ZeroTimeOK++
		p.stats.Bytes += size
		if len(f.Deltas) == 0 {
			p.stats.Empty++
		}
		if p.rng.IntN(100) < 4 {
			p.stats.Dropped++
			p.mu.Unlock()
			continue
		}
		delay := 4 * time.Millisecond // asymmetric: high -> low ID is slower
		if f.From < f.To {
			delay = time.Millisecond
		}
		delay += time.Duration(p.rng.IntN(3000)) * time.Microsecond
		now := time.Now()
		heap.Push(&p.queue, mkDelayed{now.Add(delay), raw, int(f.To)})
		if p.rng.IntN(100) < 2 {
			p.stats.Duplicated++
			heap.Push(&p.queue, mkDelayed{now.Add(delay + 2*time.Millisecond), raw, int(f.To)})
		}
		p.mu.Unlock()
		select {
		case p.wake <- struct{}{}:
		default:
		}
	}
}
func (p *mkProxy) sendLoop() {
	timer := time.NewTimer(time.Hour)
	defer timer.Stop()
	for {
		p.mu.Lock()
		var ready []mkDelayed
		now := time.Now()
		for len(p.queue) > 0 && !p.queue[0].due.After(now) {
			ready = append(ready, heap.Pop(&p.queue).(mkDelayed))
		}
		next := time.Hour
		if len(p.queue) > 0 {
			next = p.queue[0].due.Sub(now)
		}
		p.mu.Unlock()
		for _, d := range ready {
			p.mu.Lock()
			to := p.addrs[d.to]
			p.mu.Unlock()
			if _, err := p.conn.WriteToUDP(d.b, to); err == nil {
				p.mu.Lock()
				p.stats.Forwarded++
				p.mu.Unlock()
			}
		}
		timer.Reset(next)
		select {
		case <-p.done:
			return
		case <-p.wake:
		case <-timer.C:
		}
	}
}

type mkFabric struct {
	t      *testing.T
	proxy  *mkProxy
	nodes  []*MultiNode
	cfgs   []MKConfig
	conns  []*net.UDPConn
	cancel context.CancelFunc
	wg     sync.WaitGroup
}

// testWireKeys derives deterministic X25519 keys so a test cluster can be
// reopened with the same pairwise UDP keys.
func testWireKeys(t *testing.T, n int) ([]*ecdh.PrivateKey, []*ecdh.PublicKey) {
	t.Helper()
	privs := make([]*ecdh.PrivateKey, n)
	pubs := make([]*ecdh.PublicKey, n)
	for i := range n {
		seed := sha256.Sum256(fmt.Appendf([]byte("test-wire-key"), "%d", i))
		priv, err := ecdh.X25519().NewPrivateKey(seed[:])
		check(t, err)
		privs[i], pubs[i] = priv, priv.PublicKey()
	}
	return privs, pubs
}

const mkTestCluster = "mk-test-cluster"

// keyMK gives every config the cluster's wire identity, in place.
func keyMK(t *testing.T, cfgs []MKConfig) {
	t.Helper()
	privs, pubs := testWireKeys(t, len(cfgs))
	for i := range cfgs {
		cfgs[i].ClusterID, cfgs[i].WireKey, cfgs[i].WirePeers = mkTestCluster, privs[i], pubs
	}
}

func newMKFabric(t *testing.T, cfgs []MKConfig, seed uint64) *mkFabric {
	keyMK(t, cfgs)
	f := &mkFabric{t: t, cfgs: cfgs, proxy: newMKProxy(t, len(cfgs), cfgs[0].Keys, seed)}
	for i, c := range cfgs {
		conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		check(t, conn.SetReadBuffer(4<<20))
		check(t, conn.SetWriteBuffer(4<<20))
		f.conns = append(f.conns, conn)
		f.proxy.mu.Lock()
		f.proxy.addrs[i] = conn.LocalAddr().(*net.UDPAddr)
		f.proxy.mu.Unlock()
		c.Bootstrap = true
		n, err := OpenMulti(c)
		check(t, err)
		f.nodes = append(f.nodes, n)
	}
	t.Cleanup(f.stop)
	return f
}
func (f *mkFabric) run(tick time.Duration) {
	ctx, cancel := context.WithCancel(context.Background())
	f.cancel = cancel
	routes := []*net.UDPAddr{f.proxy.conn.LocalAddr().(*net.UDPAddr)}
	for i, n := range f.nodes {
		f.wg.Go(func() {
			if err := n.RunUDP(ctx, f.conns[i], routes, tick); err != nil && !errors.Is(err, net.ErrClosed) {
				f.t.Errorf("node %d RunUDP: %v", i, err)
			}
		})
	}
}

// halt stops every RunUDP loop but keeps the nodes open.
func (f *mkFabric) halt() {
	if f.cancel != nil {
		f.cancel()
		f.wg.Wait()
		f.cancel = nil
	}
}
func (f *mkFabric) stop() {
	f.halt()
	for _, c := range f.conns {
		c.Close()
	}
	for _, n := range f.nodes {
		n.Close()
	}
}
func (f *mkFabric) snaps() []MKState {
	out := make([]MKState, len(f.nodes))
	for i, n := range f.nodes {
		s, err := n.Snapshot()
		check(f.t, err)
		out[i] = s
	}
	return out
}

// inflight is the sum over every directed (edge, key) of sent minus received.
func inflight(s []MKState) int64 {
	var total int64
	for i := range s {
		for j := range s {
			if i == j {
				continue
			}
			for k := range s[i].Sent[j] {
				total += s[i].Sent[j][k] - s[j].Recv[i][k]
			}
		}
	}
	return total
}
func waitMK(t *testing.T, f *mkFabric, timeout time.Duration, what string, cond func([]MKState) bool) ([]MKState, time.Duration) {
	t.Helper()
	begin := time.Now()
	for {
		s := f.snaps()
		if cond(s) {
			return s, time.Since(begin)
		}
		if time.Since(begin) > timeout {
			t.Fatalf("timeout waiting for %s: inflight=%d backlog=%v", what, inflight(s), func() (b []int) {
				for _, x := range s {
					b = append(b, x.Backlog)
				}
				return
			}())
		}
		time.Sleep(5 * time.Millisecond)
	}
}

// checkMass asserts per-key conservation and returns the net consumed units.
func checkMass(t *testing.T, s []MKState, cfgs []MKConfig) []int64 {
	t.Helper()
	keys := cfgs[0].Keys
	net := make([]int64, keys)
	for k := range keys {
		var initial, held int64
		for i := range s {
			initial += cfgs[i].Initial[k]
			held += s[i].Avail[k]
			net[k] += s[i].Consumed[k] - s[i].Returned[k]
			if s[i].Avail[k] < 0 {
				t.Fatalf("negative availability node %d key %d", i, k)
			}
		}
		var flight int64
		for i := range s {
			for j := range s {
				if i != j {
					flight += s[i].Sent[j][k] - s[j].Recv[i][k]
				}
			}
		}
		if flight < 0 || held+net[k]+flight != initial || net[k] > initial {
			t.Fatalf("key %d: initial=%d held=%d net_consumed=%d in_flight=%d", k, initial, held, net[k], flight)
		}
	}
	return net
}
func auditMK(t *testing.T, f *mkFabric, final []MKState) {
	t.Helper()
	f.stop()
	for i, c := range f.cfgs {
		l, err := AuditMultiWAL(c)
		check(t, err)
		if !slices.Equal(l.Consumed, final[i].Consumed) || !slices.Equal(l.Returned, final[i].Returned) || len(l.Orders) != len(final[i].Orders) || l.Epoch != 1 {
			t.Fatalf("node %d WAL replay mismatch", i)
		}
		for j := range c.N {
			if !slices.Equal(l.Sent[j], final[i].Sent[j]) {
				t.Fatalf("node %d edge %d WAL replay mismatch", i, j)
			}
		}
	}
	// Restart one node from disk: durable counters survive; received units
	// are volatile, so availability may only under-report while every peer
	// edge is healing.
	c := f.cfgs[0]
	n, err := OpenMulti(c)
	check(t, err)
	s, err := n.Snapshot()
	check(t, err)
	check(t, n.Close())
	if s.Epoch != 2 || !slices.Equal(s.Consumed, final[0].Consumed) || !slices.Equal(s.Returned, final[0].Returned) {
		t.Fatal("restart lost state")
	}
	for k := range s.Avail {
		if s.Avail[k] > final[0].Avail[k] {
			t.Fatalf("restart over-reports key %d: %d > %d", k, s.Avail[k], final[0].Avail[k])
		}
	}
	for j := range c.N {
		if j != c.ID && (!s.Healing[j] || slices.ContainsFunc(s.Recv[j], func(v int64) bool { return v != 0 })) {
			t.Fatalf("restart edge %d not healing from zero", j)
		}
	}
}

func TestMultiKeyZeroTimeWire(t *testing.T) {
	for _, typ := range []reflect.Type{reflect.TypeFor[KeyDelta](), reflect.TypeFor[MultiKeyFrame]()} {
		for f := range typ.Fields() {
			switch f.Type.Kind() {
			case reflect.Uint16, reflect.Uint32, reflect.Uint64, reflect.Int64:
			case reflect.Slice:
				if f.Type.Elem() != reflect.TypeFor[KeyDelta]() {
					t.Fatal(f)
				}
			default:
				t.Fatalf("non-integer wire field %s %s", typ.Name(), f.Name)
			}
		}
	}
	full := MultiKeyFrame{From: 1, To: 2, Epoch: 1, Q: 9, Echo: 4, Cover: 2, P: 9, AQ: 3}
	for k := range MKMaxDeltas {
		full.Deltas = append(full.Deltas, KeyDelta{KeyID: uint32(3 * k), Sent: 5, Recv: 2, Ack: 1, Avail: 7, Dem: 3, Rank: 2})
	}
	b, err := full.MarshalBinary()
	check(t, err)
	if len(b)+WireTagSize > MKMaxDatagram {
		t.Fatal(len(b))
	}
	got, err := ValidateMultiKeyZeroTimeFrame(b, 3, 1000)
	check(t, err)
	if !reflect.DeepEqual(got, full) {
		t.Fatal("round trip")
	}
	unsorted := slices.Clone(b)
	copy(unsorted[mkHeaderSize:], b[mkHeaderSize+mkDeltaSize:mkHeaderSize+mkDeltaSize+4])
	negative := slices.Clone(b)
	negative[mkHeaderSize+28] = 0x80 // Avail sign bit
	huge := slices.Clone(b)
	huge[mkHeaderSize+4] = 0x80 // Sent above MaxInt64
	for name, bad := range map[string][]byte{"trailing": append(slices.Clone(b), 0), "short": b[:len(b)-1], "magic": append([]byte("TS"), b[2:]...), "unsorted": unsorted, "negative": negative, "huge": huge, "keyrange": b} {
		keys := 1000
		if name == "keyrange" {
			keys = 3
		}
		if _, err := ValidateMultiKeyZeroTimeFrame(bad, 3, keys); err == nil {
			t.Fatal("accepted", name)
		}
	}
	over := full
	over.Deltas = append(slices.Clone(full.Deltas), KeyDelta{KeyID: 9999})
	if _, err := over.MarshalBinary(); err == nil {
		t.Fatal("frame above MTU budget accepted")
	}
	for name, d := range map[string]KeyDelta{"ack>sent": {Sent: 1, Ack: 2}, "negative avail": {Avail: -1}, "dem>int64": {Dem: 1 << 63}} {
		if _, err := (MultiKeyFrame{From: 0, To: 1, Epoch: 1, Q: 1, Deltas: []KeyDelta{d}}).MarshalBinary(); err == nil {
			t.Fatal("encoded", name)
		}
	}
	t.Logf("header=%dB delta=%dB max_deltas/frame=%d max_frame=%dB+%dB tag <= %dB, fields all integer within int64, canonical re-encode enforced", mkHeaderSize, mkDeltaSize, MKMaxDeltas, len(b), WireTagSize, MKMaxDatagram)
}

type mkFabricResult struct {
	name                                         string
	datagrams, bytes, keepalives, deltas, frames int64
	sendErrors                                   int64
	proxy                                        mkProxyStats
	drain                                        time.Duration
	syncs                                        int64
}

func runSKUFabric(t *testing.T, perKey bool) mkFabricResult {
	const nodes, keys, perSKU = 3, 1000, 6
	cfgs := make([]MKConfig, nodes)
	for i := range cfgs {
		cfgs[i] = MKConfig{ID: i, N: nodes, Keys: keys, Initial: make([]int64, keys), Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, PerKeyPlanes: perKey}
		for k := range keys {
			if k%nodes == i {
				cfgs[i].Initial[k] = perSKU
			}
		}
	}
	f := newMKFabric(t, cfgs, 42)
	// Each SKU is stocked on one home node; each node receives 2 of the 6 orders.
	orders := make([][]GroupOrder, nodes)
	for k := range keys {
		for r := range perSKU {
			orders[r%nodes] = append(orders[r%nodes], GroupOrder{int64(k*perSKU + r + 1), []Leg{{uint32(k), 1}}})
		}
	}
	local := 0
	for i, n := range f.nodes {
		filled, err := n.SubmitGroups(orders[i])
		check(t, err)
		local += filled
	}
	f.run(3 * time.Millisecond)
	_, drain := waitMK(t, f, 60*time.Second, "1000-SKU drain", func(s []MKState) bool {
		for _, x := range s {
			if x.Backlog != 0 {
				return false
			}
		}
		return inflight(s) == 0
	})
	f.halt() // freeze emitters so engine and wire counters are read at one cut
	final := f.snaps()
	r := mkFabricResult{drain: drain}
	for i, n := range f.nodes {
		r.datagrams += n.Wire.Datagrams.Load()
		r.bytes += n.Wire.Bytes.Load()
		r.sendErrors += n.Wire.SendErrors.Load()
		r.keepalives += final[i].Stats.Keepalives
		r.deltas += final[i].Stats.Deltas
		r.frames += final[i].Stats.Frames
		r.syncs += final[i].Syncs
	}
	// Drain the proxy: every datagram the kernel accepted must be captured
	// and every captured datagram must validate.
	sent := r.datagrams - r.sendErrors
	for deadline := time.Now().Add(10 * time.Second); int64(f.proxy.snapshot().Captured) < sent; {
		if time.Now().After(deadline) {
			t.Fatalf("proxy captured %d of %d accepted datagrams", f.proxy.snapshot().Captured, sent)
		}
		time.Sleep(5 * time.Millisecond)
	}
	r.proxy = f.proxy.snapshot()
	if int64(r.proxy.Captured) != sent || r.proxy.ZeroTimeOK != r.proxy.Captured {
		t.Fatalf("captured=%d datagrams-sendErrors=%d zero_time_ok=%d", r.proxy.Captured, sent, r.proxy.ZeroTimeOK)
	}
	// Oversell probes: every SKU is exhausted everywhere.
	for i, n := range f.nodes {
		for k := 0; k < keys; k += 7 {
			if err := n.ConsumeGroup(int64(1e9+i*keys+k), []Leg{{uint32(k), 1}}); !errors.Is(err, ErrQuota) {
				t.Fatalf("oversell probe node %d key %d: %v", i, k, err)
			}
		}
	}
	net := checkMass(t, final, cfgs)
	filled := 0
	for _, x := range final {
		filled += len(x.Orders)
	}
	for k := range keys {
		if net[k] != perSKU {
			t.Fatalf("key %d net consumed %d", k, net[k])
		}
	}
	if filled != keys*perSKU || r.proxy.Bad != 0 || r.proxy.ZeroTimeOK != r.proxy.Captured {
		t.Fatalf("filled=%d proxy=%+v", filled, r.proxy)
	}
	var granted int64
	for _, x := range final {
		granted += x.Stats.GrantedUnits
	}
	auditMK(t, f, final)
	t.Logf("perKey=%v local_fills=%d remote_fills=%d units_moved=%d orders=%d/%d oversell=0 leak=0 in_flight=0 WAL_replay=exact", perKey, local, filled-local, granted, filled, keys*perSKU)
	return r
}

func TestMultiKey1000SKUSharedFabric(t *testing.T) {
	shared := runSKUFabric(t, false)
	shared.name = "Shared fabric (1 plane)"
	perKey := runSKUFabric(t, true)
	perKey.name = "Per-key planes (1000)"
	t.Log("3 nodes, 1000 SKUs x 6 units, 6000 single-unit orders, loopback UDP via fault proxy: 4% drop, 2% dup, 1ms/4ms asymmetric latency + 0-3ms jitter, F_FULLFSYNC group-commit WAL")
	t.Log("fabric                   datagrams  payload KiB  +IPv4/UDP KiB  keepalives  deltas  deltas/frame  max B  drain ms  WAL flushes  ZeroTimeOK/captured  dropped  dup  send_err")
	for _, r := range []mkFabricResult{shared, perKey} {
		t.Logf("%-24s %9d %12.1f %14.1f %11d %7d %13.2f %6d %9.0f %12d %10d/%-9d %7d %4d %9d", r.name, r.datagrams, float64(r.bytes)/1024, float64(r.bytes+28*r.datagrams)/1024, r.keepalives, r.deltas, float64(r.deltas)/float64(r.frames), r.proxy.MaxSize, r.drain.Seconds()*1000, r.syncs, r.proxy.ZeroTimeOK, r.proxy.Captured, r.proxy.Dropped, r.proxy.Duplicated, r.sendErrors)
	}
	t.Logf("control-plane reduction: datagrams %.1fx, payload bytes %.1fx, on-wire bytes incl. 28B IPv4+UDP %.1fx; excluding keepalives: datagrams %.1fx",
		float64(perKey.datagrams)/float64(shared.datagrams), float64(perKey.bytes)/float64(shared.bytes), float64(perKey.bytes+28*perKey.datagrams)/float64(shared.bytes+28*shared.datagrams),
		float64(perKey.datagrams-perKey.keepalives)/float64(shared.datagrams-shared.keepalives))
	if perKey.datagrams <= 10*shared.datagrams {
		t.Fatal("shared fabric did not cut datagrams by 10x")
	}
}

// bundleStats counts complete bundles and the units stranded in partial ones.
func bundleStats(s []MKState, owner []int, legsOf func(b int) []int64) (complete, partial, stranded int) {
	for b := range owner {
		got := 0
		for _, id := range legsOf(b) {
			if s[owner[b]].Orders[id] != nil {
				got++
			}
		}
		switch {
		case got == 4:
			complete++
		case got > 0:
			partial++
			stranded += got
		}
	}
	return
}

func TestCoupledVectorGroupsDualMonotone(t *testing.T) {
	const keys = 4
	bundle := []Leg{{0, 1}, {1, 1}, {2, 1}, {3, 1}}
	initial := [][]int64{{20, 0, 20, 0}, {0, 20, 0, 20}}
	demand := []int{20, 8} // bundles requested at node 0 and node 1
	mk := func() []MKConfig {
		var cfgs []MKConfig
		for i := range 2 {
			cfgs = append(cfgs, MKConfig{ID: i, N: 2, Keys: keys, Initial: slices.Clone(initial[i]), Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync})
		}
		return cfgs
	}
	bundleID := func(node, b int) int64 { return int64(100*(node+1) + b) }
	var owner []int
	var ids [][2]int
	for i, d := range demand {
		for b := range d {
			owner = append(owner, i)
			ids = append(ids, [2]int{i, b})
		}
	}
	settled := func(s []MKState) bool { return inflight(s) == 0 }

	// A. Independent per-key legs: each leg is its own single-key order.
	cfgs := mk()
	f := newMKFabric(t, cfgs, 7)
	for i, n := range f.nodes {
		var orders []GroupOrder
		for b := range demand[i] {
			for l, g := range bundle {
				orders = append(orders, GroupOrder{bundleID(i, b)*10 + int64(l), []Leg{g}})
			}
		}
		_, err := n.SubmitGroups(orders)
		check(t, err)
	}
	f.run(3 * time.Millisecond)
	waitMK(t, f, 20*time.Second, "independent grants", func(s []MKState) bool { return settled(s) && s[0].Stats.Fills+s[1].Stats.Fills >= 12*2 })
	time.Sleep(300 * time.Millisecond) // let any further grants (there are none) arrive
	indep, _ := waitMK(t, f, 5*time.Second, "independent settle", settled)
	legIDs := func(b int) []int64 {
		var out []int64
		for l := range bundle {
			out = append(out, bundleID(ids[b][0], ids[b][1])*10+int64(l))
		}
		return out
	}
	ic, ip, is := bundleStats(indep, owner, legIDs)
	checkMass(t, indep, cfgs)
	pi := f.proxy.snapshot()
	auditMK(t, f, indep)
	t.Logf("Independent per-key legs: complete_bundles=%d/28 partial_bundles=%d stranded_units_in_partial_holds=%d backlog_legs=%d+%d ZeroTimeOK=%d/%d dropped=%d oversell=0", ic, ip, is, indep[0].Backlog, indep[1].Backlog, pi.ZeroTimeOK, pi.Captured, pi.Dropped)

	// B. Coupled vector groups with dual-monotone release.
	cfgs = mk()
	f = newMKFabric(t, cfgs, 11)
	for i, n := range f.nodes {
		var orders []GroupOrder
		for b := range demand[i] {
			orders = append(orders, GroupOrder{bundleID(i, b), bundle})
		}
		filled, err := n.SubmitGroups(orders)
		check(t, err)
		if filled != 0 {
			t.Fatal("complementary stranded node filled locally")
		}
	}
	f.run(3 * time.Millisecond)
	s, d1 := waitMK(t, f, 20*time.Second, "coupled coalescence", func(s []MKState) bool { return len(s[0].Orders) == 20 && settled(s) })
	if len(s[1].Orders) != 0 || s[1].Backlog != 8 {
		t.Fatal("phase A", len(s[1].Orders), s[1].Backlog)
	}
	t.Logf("Coupled phase A: node0 [20,0,20,0] + node1 [0,20,0,20] -> node0 filled 20/20 full 4-leg bundles in %.0f ms, node1 backlog 8 (stock exhausted), stranded=0", d1.Seconds()*1000)

	// Mid-run refunds at node 0 flow to node 1's backlog over UDP.
	for b := range 8 {
		check(t, f.nodes[0].ReleaseGroup(bundleID(0, b)))
		check(t, f.nodes[0].ReleaseGroup(bundleID(0, b))) // idempotent
	}
	if err := f.nodes[0].ReleaseGroup(999); !errors.Is(err, ErrOrder) {
		t.Fatal("released unknown order")
	}
	s, d2 := waitMK(t, f, 20*time.Second, "refund recirculation", func(s []MKState) bool { return len(s[1].Orders) == 8 && settled(s) })
	t.Logf("Coupled phase B: node0 ReleaseGroup x8 (Returned 0->8 per key) -> node1 filled 8/8 bundles in %.0f ms", d2.Seconds()*1000)

	// Reverse circulation: node1 refunds 3, node0 books 3 new bundles.
	for b := range 3 {
		check(t, f.nodes[1].ReleaseGroup(bundleID(1, b)))
	}
	var again []GroupOrder
	for b := 20; b < 23; b++ {
		again = append(again, GroupOrder{bundleID(0, b), bundle})
	}
	_, err := f.nodes[0].SubmitGroups(again)
	check(t, err)
	s, d3 := waitMK(t, f, 20*time.Second, "reverse circulation", func(s []MKState) bool { return len(s[0].Orders) == 23 && s[0].Backlog == 0 && settled(s) })
	t.Logf("Coupled phase C: node1 ReleaseGroup x3 + node0 3 new bundles -> filled in %.0f ms", d3.Seconds()*1000)

	for i, n := range f.nodes {
		if err := n.ConsumeGroup(int64(9000+i), bundle); !errors.Is(err, ErrQuota) {
			t.Fatalf("oversell probe node %d: %v", i, err)
		}
	}
	net := checkMass(t, s, cfgs)
	for k := range keys {
		if net[k] != 20 || s[0].Avail[k] != 0 || s[1].Avail[k] != 0 {
			t.Fatal("final", k, net[k])
		}
	}
	if s[0].Consumed[0] != 23 || s[0].Returned[0] != 8 || s[1].Consumed[0] != 8 || s[1].Returned[0] != 3 || len(s[0].Orders[bundleID(0, 0)]) != 4 {
		t.Fatal("dual-monotone counters", s[0].Consumed, s[0].Returned, s[1].Consumed, s[1].Returned)
	}
	pc := f.proxy.snapshot()
	var moved int64
	for _, x := range s {
		moved += x.Stats.GrantedUnits
	}
	auditMK(t, f, s)
	l, err := AuditMultiWAL(cfgs[0])
	check(t, err)
	if len(l.Orders[bundleID(0, 0)]) != 4 || !l.Released[bundleID(0, 0)] {
		t.Fatal("bundle is not one WAL record")
	}
	t.Logf("Coupled vector groups: complete_bundles live=%d (node0 15 + node1 5) == stock 20 per key, consumed=[%d,%d] returned=[%d,%d] per key, units_moved=%d, net_consumed=%v, avail=0, in_flight=0, oversell=0, leak=0, ZeroTimeOK=%d/%d dropped=%d dup=%d, WAL replay + restart exact",
		len(s[0].Orders)-len(s[0].Released)+len(s[1].Orders)-len(s[1].Released), s[0].Consumed[0], s[1].Consumed[0], s[0].Returned[0], s[1].Returned[0], moved, net, pc.ZeroTimeOK, pc.Captured, pc.Dropped, pc.Duplicated)
	if ic >= 20 || is == 0 || pc.Bad != 0 || pi.Bad != 0 {
		t.Fatal(fmt.Sprintf("independent=%d stranded=%d", ic, is))
	}
	t.Logf("verdict: independent per-key strands %d units in %d partial bundles (%d complete); coupled vector coalescence completes 20/20 (max possible) with 0 stranded", is, ip, ic)
}

func runDirectMKCluster(t *testing.T, initial [][]int64) ([]*MultiNode, []MKConfig, []*net.UDPConn, []*net.UDPAddr, func()) {
	t.Helper()
	n := len(initial)
	keys := len(initial[0])
	cfgs := make([]MKConfig, n)
	for i := range n {
		cfgs[i] = MKConfig{
			ID:        i,
			N:         n,
			Keys:      keys,
			Initial:   slices.Clone(initial[i]),
			Dir:       scratch(t),
			Mode:      ModeGroupCommit,
			Barrier:   SyncFullFsync,
			Bootstrap: true,
		}
	}
	keyMK(t, cfgs)
	nodes := make([]*MultiNode, n)
	conns := make([]*net.UDPConn, n)
	routes := make([]*net.UDPAddr, n)
	for i, c := range cfgs {
		conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		conns[i] = conn
		routes[i] = conn.LocalAddr().(*net.UDPAddr)
		m, err := OpenMulti(c)
		check(t, err)
		nodes[i] = m
	}
	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	for i, m := range nodes {
		wg.Go(func() {
			if err := m.RunUDP(ctx, conns[i], routes, 3*time.Millisecond); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("node %d RunUDP: %v", i, err)
			}
		})
	}
	var stopOnce sync.Once
	stop := func() {
		stopOnce.Do(func() {
			cancel()
			wg.Wait()
			for _, c := range conns {
				_ = c.Close()
			}
			for _, m := range nodes {
				_ = m.Close()
			}
		})
	}
	t.Cleanup(stop)
	return nodes, cfgs, conns, routes, stop
}

func TestMultiKeyAntiStarvationAndPriorityOrder(t *testing.T) {
	t.Run("A_3node_impossible_bundle_counterexample", func(t *testing.T) {
		// Exact 3-node anti-starvation counterexample over direct peer-to-peer UDP:
		// Node 0 requests impossible {Key0, Key1, Key2} (cluster Key2 stock == 0),
		// while Node 1 [1,0,0] and Node 2 [0,1,0] can complete {Key0, Key1}.
		// A static j < ID drain hierarchy would let Node 0 drain Key0 + Key1 and
		// strand both units; causal feasibility + rank coalescence completes {Key0, Key1}
		// with zero units drained by Node 0.
		nodes, cfgs, _, _, stop := runDirectMKCluster(t, [][]int64{
			{0, 0, 0},
			{1, 0, 0},
			{0, 1, 0},
		})
		defer stop()

		_, err := nodes[0].SubmitGroups([]GroupOrder{{1, []Leg{{0, 1}, {1, 1}, {2, 1}}}})
		check(t, err)
		_, err = nodes[1].SubmitGroups([]GroupOrder{{2, []Leg{{0, 1}, {1, 1}}}})
		check(t, err)
		_, err = nodes[2].SubmitGroups([]GroupOrder{{3, []Leg{{0, 1}, {1, 1}}}})
		check(t, err)

		deadline := time.Now().Add(10 * time.Second)
		var snaps []MKState
		for {
			snaps = make([]MKState, 3)
			for i, m := range nodes {
				s, err := m.Snapshot()
				check(t, err)
				snaps[i] = s
			}
			if len(snaps[1].Orders)+len(snaps[2].Orders) == 1 && inflight(snaps) == 0 {
				break
			}
			if time.Now().After(deadline) {
				t.Fatalf("3-node coalescence timed out: s0=%+v s1=%+v s2=%+v", snaps[0], snaps[1], snaps[2])
			}
			time.Sleep(5 * time.Millisecond)
		}
		if len(snaps[0].Orders) != 0 || snaps[0].Backlog != 1 || snaps[0].Stats.CreditedUnits != 0 {
			t.Fatalf("impossible bundle on Node 0 drained stock: %+v", snaps[0])
		}
		if len(snaps[1].Orders) != 1 || len(snaps[2].Orders) != 0 {
			t.Fatalf("expected Node 1 (rank=1, id=1) to beat Node 2 (rank=1, id=2): s1=%d s2=%d", len(snaps[1].Orders), len(snaps[2].Orders))
		}
		checkMass(t, snaps, cfgs)
		t.Logf("3-node counterexample A1 (Node 0 [0,0,0] impossible {0,1,2}): Node 0 credited=%d, Node 1 completed {0,1} (orders=%d), stranded=0",
			snaps[0].Stats.CreditedUnits, len(snaps[1].Orders))

		// Counterexample A2: Node 0 itself starts holding Key0 [1,0,0] with an
		// impossible {Key0, Key1, Key2} bundle at the head of its queue, while
		// Node 2 [0,1,0] requests {Key0, Key1}. Node 0 must not hold Key0 once
		// cluster Key2 is known to be 0; it releases Key0 to Node 2 so {Key0, Key1} fills.
		nodes2, cfgs2, _, _, stop2 := runDirectMKCluster(t, [][]int64{
			{1, 0, 0},
			{0, 0, 0},
			{0, 1, 0},
		})
		defer stop2()

		_, err = nodes2[0].SubmitGroups([]GroupOrder{{10, []Leg{{0, 1}, {1, 1}, {2, 1}}}})
		check(t, err)
		_, err = nodes2[2].SubmitGroups([]GroupOrder{{20, []Leg{{0, 1}, {1, 1}}}})
		check(t, err)

		for {
			snaps = make([]MKState, 3)
			for i, m := range nodes2 {
				s, err := m.Snapshot()
				check(t, err)
				snaps[i] = s
			}
			if len(snaps[2].Orders) == 1 && inflight(snaps) == 0 {
				break
			}
			if time.Now().After(deadline) {
				t.Fatalf("Node 0 held Key0 on impossible bundle and starved Node 2: s0=%+v s2=%+v", snaps[0], snaps[2])
			}
			time.Sleep(5 * time.Millisecond)
		}
		if snaps[0].Sent[2][0] != 1 || snaps[0].Avail[0] != 0 {
			t.Fatalf("expected Node 0 to grant Key0 to Node 2: %+v", snaps[0])
		}
		checkMass(t, snaps, cfgs2)
		t.Logf("3-node counterexample A2 (Node 0 [1,0,0] holding Key0 on impossible {0,1,2}): Node 0 granted Key0->Node 2, Node 2 completed {0,1}, stranded=0")
	})

	t.Run("B_multi_peer_rank_priority_order", func(t *testing.T) {
		// Node 0 holds 1 unit of Key0 and has no orders.
		// Peer 1 (lower peer ID=1) claims Key0 with Rank=2 (missing 2 units),
		// while Peer 2 (higher peer ID=2) claims Key0 with Rank=1 (missing 1 unit).
		// Node 0 must grant Key0 to Peer 2 (better rank) rather than iterating j=0..N-1.
		cfg := MKConfig{ID: 0, N: 3, Keys: 3, Initial: []int64{1, 0, 0}, Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true}
		n0, err := OpenMulti(cfg)
		check(t, err)
		defer n0.Close()

		rej, err := n0.ReceiveBatch([]MultiKeyFrame{
			{From: 1, To: 0, Epoch: 1, Q: 1, Echo: 1, Deltas: []KeyDelta{{KeyID: 0, Avail: 0, Dem: 1, Rank: 2}}},
			{From: 2, To: 0, Epoch: 1, Q: 1, Echo: 1, Deltas: []KeyDelta{{KeyID: 0, Avail: 0, Dem: 1, Rank: 1}}},
		})
		check(t, err)
		if rej != 0 {
			t.Fatalf("unexpected rejected frames: %d", rej)
		}
		_, err = n0.Tick()
		check(t, err)
		s0, err := n0.Snapshot()
		check(t, err)
		if s0.Sent[2][0] != 1 || s0.Sent[1][0] != 0 {
			t.Fatalf("expected grant to better-rank peer 2 (Rank=1) over peer 1 (Rank=2): sent=%v", s0.Sent)
		}
	})
}

func TestMultiKeyValidationCrashRebootAndSpoofedUDP(t *testing.T) {
	// 1. SubmitGroups full-batch pre-validation, idempotent retry, CancelGroup, and Initial SHA-256 binding.
	dir := scratch(t)
	c0 := MKConfig{ID: 0, N: 2, Keys: 2, Initial: []int64{2, 0}, Dir: dir, Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true}
	privs, pubs := testWireKeys(t, 2)
	c0.ClusterID, c0.WireKey, c0.WirePeers = mkTestCluster, privs[0], pubs

	m0, err := OpenMulti(c0)
	check(t, err)
	before, err := m0.Snapshot()
	check(t, err)

	// Invalid 3rd order in batch (zero Qty) must reject the entire batch with 0 WAL writes.
	if filled, err := m0.SubmitGroups([]GroupOrder{
		{101, []Leg{{0, 1}}},
		{102, []Leg{{0, 1}, {1, 1}}},
		{103, []Leg{{0, 0}}},
	}); !errors.Is(err, ErrOrder) || filled != 0 {
		t.Fatalf("expected full-batch rejection, got filled=%d err=%v", filled, err)
	}
	// Conflicting duplicate OrderID within the same batch must also reject atomically.
	if filled, err := m0.SubmitGroups([]GroupOrder{
		{101, []Leg{{0, 1}}},
		{101, []Leg{{0, 2}}},
	}); !errors.Is(err, ErrOrder) || filled != 0 {
		t.Fatalf("expected duplicate-conflict batch rejection, got filled=%d err=%v", filled, err)
	}
	afterReject, err := m0.Snapshot()
	check(t, err)
	if afterReject.Syncs != before.Syncs || len(afterReject.Orders) != 0 || afterReject.Backlog != 0 {
		t.Fatalf("rejected batch polluted state/WAL: before=%+v after=%+v", before, afterReject)
	}

	// Valid mixed batch: 101 fills immediately, 102 and 103 queue durably as mkRecIntent.
	filled, err := m0.SubmitGroups([]GroupOrder{
		{101, []Leg{{0, 1}}},
		{102, []Leg{{0, 1}, {1, 1}}},
		{103, []Leg{{1, 1}}},
	})
	check(t, err)
	if filled != 1 {
		t.Fatalf("expected 1 immediate fill, got %d", filled)
	}
	// Idempotent retry of both filled (101) and queued (102, 103) orders must be a no-op.
	if filled2, err := m0.SubmitGroups([]GroupOrder{
		{101, []Leg{{0, 1}}},
		{102, []Leg{{0, 1}, {1, 1}}},
		{103, []Leg{{1, 1}}},
	}); err != nil || filled2 != 0 {
		t.Fatalf("idempotent retry failed: filled=%d err=%v", filled2, err)
	}
	// Conflicting legs on an already queued order must return ErrOrder.
	if _, err := m0.SubmitGroups([]GroupOrder{{102, []Leg{{1, 1}}}}); !errors.Is(err, ErrOrder) {
		t.Fatalf("expected ErrOrder on conflicting queued order, got %v", err)
	}
	// CancelGroup persists mkRecCancel, is idempotent on retry, and blocks re-submission of that ID.
	check(t, m0.CancelGroup(103))
	check(t, m0.CancelGroup(103))
	if _, err := m0.SubmitGroups([]GroupOrder{{103, []Leg{{1, 1}}}}); !errors.Is(err, ErrOrder) {
		t.Fatalf("expected cancelled order ID to reject re-submission, got %v", err)
	}
	check(t, m0.Close())

	// Tampered Initial vector must fail AuditMultiWAL and OpenMulti via mkRecEpoch SHA-256 identity.
	tamperedCfg := c0
	tamperedCfg.Bootstrap = false
	tamperedCfg.Initial = []int64{999, 0}
	if _, err := AuditMultiWAL(tamperedCfg); err == nil {
		t.Fatal("AuditMultiWAL accepted tampered Initial vector")
	}
	if _, err := OpenMulti(tamperedCfg); err == nil {
		t.Fatal("OpenMulti accepted tampered Initial vector")
	}

	// 2. Crash-reboot with BOTH prior remote transfers and a non-empty queued backlog,
	// plus live spoofed UDP datagram rejection over direct peer-to-peer routes.
	c1 := MKConfig{ID: 1, N: 2, Keys: 2, Initial: []int64{0, 2}, Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true, ClusterID: mkTestCluster, WireKey: privs[1], WirePeers: pubs}
	m1, err := OpenMulti(c1)
	check(t, err)
	defer m1.Close()
	// Hold 1 of Node 1's 2 units of Key1 in a local refundable order 201; the remaining
	// 1 unit of Key1 will transfer to Node 0 to fill order 102, while order 104 queues!
	check(t, m1.ConsumeGroup(201, []Leg{{1, 1}}))

	reopenC0 := c0
	reopenC0.Bootstrap = false
	m0, err = OpenMulti(reopenC0)
	check(t, err)
	// Queue a second cross-node order 104 on Node 0 (needs another Key0+Key1; Refund of 101 will supply Key0, Refund of 201 will supply Key1).
	check(t, m0.ReleaseGroup(101))
	_, err = m0.SubmitGroups([]GroupOrder{{104, []Leg{{0, 1}, {1, 1}}}})
	check(t, err)

	conn0, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	defer conn0.Close()
	conn1, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	defer conn1.Close()
	routes := []*net.UDPAddr{conn0.LocalAddr().(*net.UDPAddr), conn1.LocalAddr().(*net.UDPAddr)}

	ctxA, cancelA := context.WithCancel(context.Background())
	var wgA sync.WaitGroup
	wgA.Go(func() { _ = m0.RunUDP(ctxA, conn0, routes, 3*time.Millisecond) })
	wgA.Go(func() { _ = m1.RunUDP(ctxA, conn1, routes, 3*time.Millisecond) })

	// Wait for order 102 to fill via Node 1's 1 free Key1 unit, while order 104 remains queued in backlog.
	deadline := time.Now().Add(10 * time.Second)
	for {
		s0, err := m0.Snapshot()
		check(t, err)
		if s0.Orders[102] != nil && s0.Backlog == 1 {
			break
		}
		if time.Now().After(deadline) {
			s0, _ := m0.Snapshot()
			s1, _ := m1.Snapshot()
			t.Fatalf("pre-crash fill 102 timed out: s0=%+v s1=%+v", s0, s1)
		}
		time.Sleep(5 * time.Millisecond)
	}
	cancelA()
	wgA.Wait()
	check(t, m0.Close())

	// Reopen Node 0 (Epoch 3) with non-empty backlog (order 104) AND volatile recv reset to 0!
	m0, err = OpenMulti(reopenC0)
	check(t, err)
	defer m0.Close()
	rebootSnap, err := m0.Snapshot()
	check(t, err)
	if rebootSnap.Epoch != 3 || rebootSnap.Backlog != 1 || !rebootSnap.Healing[1] || rebootSnap.Recv[1][1] != 0 || rebootSnap.Avail[1] != -1 {
		t.Fatalf("unexpected post-reboot healing state: %+v", rebootSnap)
	}

	// Start Node 0's RunUDP first and fire 4 forged UDP datagrams (Epoch=999999, Sent=1000000) at conn0.
	ctx0, cancel0 := context.WithCancel(context.Background())
	var wg0 sync.WaitGroup
	wg0.Go(func() {
		if err := m0.RunUDP(ctx0, conn0, routes, 3*time.Millisecond); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("m0 RunUDP: %v", err)
		}
	})
	defer func() {
		cancel0()
		wg0.Wait()
	}()

	spoofFrame := MultiKeyFrame{
		From:  1,
		To:    0,
		Epoch: 999_999,
		Q:     1,
		Echo:  uint64(rebootSnap.Epoch),
		Cover: 1,
		Deltas: []KeyDelta{
			{KeyID: 1, Sent: 1_000_000, Avail: 1_000_000},
		},
	}
	spoofPayload, err := spoofFrame.MarshalBinary()
	check(t, err)

	zeroTag := append(slices.Clone(spoofPayload), make([]byte, WireTagSize)...)
	rogueSeed0 := sha256.Sum256([]byte("mk-rogue-0"))
	rogueSeed1 := sha256.Sum256([]byte("mk-rogue-1"))
	rk0, _ := ecdh.X25519().NewPrivateKey(rogueSeed0[:])
	rk1, _ := ecdh.X25519().NewPrivateKey(rogueSeed1[:])
	rogueAuth, err := newWireAuth(mkTestCluster, 1, rk1, []*ecdh.PublicKey{rk0.PublicKey(), rk1.PublicKey()})
	check(t, err)
	wrongClusterAuth, err := newWireAuth("mk-wrong-cluster", 1, privs[1], pubs)
	check(t, err)
	realPeer1Auth, err := newWireAuth(mkTestCluster, 1, privs[1], pubs)
	check(t, err)
	tampered := realPeer1Auth.seal(0, spoofPayload)
	tampered[mkHeaderSize+6] ^= 0x40

	attacker, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	defer attacker.Close()
	for _, pkt := range [][]byte{zeroTag, rogueAuth.seal(0, spoofPayload), wrongClusterAuth.seal(0, spoofPayload), tampered} {
		_, err := attacker.WriteToUDP(pkt, routes[0])
		check(t, err)
	}
	for m0.Wire.AuthRejected.Load() < 4 {
		if time.Now().After(deadline) {
			t.Fatalf("expected >=4 multi-key auth rejections, got %d", m0.Wire.AuthRejected.Load())
		}
		time.Sleep(5 * time.Millisecond)
	}
	afterSpoof, err := m0.Snapshot()
	check(t, err)
	if afterSpoof.Recv[1][1] != 0 || afterSpoof.Orders[104] != nil || afterSpoof.Backlog != 1 {
		t.Fatalf("spoofed multi-key UDP frame corrupted state: %+v", afterSpoof)
	}

	// Now start real Node 1 RunUDP: Node 0 must heal Recv[1][1] -> 1, and when Node 1
	// refunds order 201, Node 1 transfers the 2nd Key1 unit so persisted backlog order 104 fills!
	ctx1, cancel1 := context.WithCancel(context.Background())
	var wg1 sync.WaitGroup
	wg1.Go(func() {
		if err := m1.RunUDP(ctx1, conn1, routes, 3*time.Millisecond); err != nil && !errors.Is(err, net.ErrClosed) {
			t.Errorf("m1 RunUDP: %v", err)
		}
	})
	defer func() {
		cancel1()
		wg1.Wait()
	}()

	for {
		s0, err := m0.Snapshot()
		check(t, err)
		if !s0.Healing[1] && s0.Recv[1][1] == 1 {
			break
		}
		if time.Now().After(deadline) {
			s0, _ := m0.Snapshot()
			t.Fatalf("Node 0 failed to heal volatile recv after spoof attempt: %+v", s0)
		}
		time.Sleep(5 * time.Millisecond)
	}
	check(t, m1.ReleaseGroup(201))
	for {
		s0, err := m0.Snapshot()
		check(t, err)
		s1, err := m1.Snapshot()
		check(t, err)
		if s0.Orders[104] != nil && s0.Backlog == 0 && inflight([]MKState{s0, s1}) == 0 {
			checkMass(t, []MKState{s0, s1}, []MKConfig{c0, c1})
			t.Logf("multi-key crash-reboot + spoofed UDP: auth_rejected=%d healed_recv=%v filled_persisted_intent=104 epoch=%d",
				m0.Wire.AuthRejected.Load(), s0.Recv[1], s0.Epoch)
			break
		}
		if time.Now().After(deadline) {
			s0, _ := m0.Snapshot()
			s1, _ := m1.Snapshot()
			t.Fatalf("persisted backlog order 104 did not fill after reboot: s0=%+v s1=%+v", s0, s1)
		}
		time.Sleep(5 * time.Millisecond)
	}
}

func TestMultiKeyPerPeerHealingWithDeadPeer(t *testing.T) {
	// 3-node setup (A=0, B=1, C=2), 3 keys:
	//   Key 0: A starts with 5 (A will donate to B after A reboots while C is dead)
	//   Key 1: C starts with 3 (C donates 2 to A before dying permanently -> A has deficit -2 after reboot)
	//   Key 2: B starts with 5 (B donates 1 to A pre-crash, then 3 more post-reboot once A heals with B)
	cfgs := []MKConfig{
		{ID: 0, N: 3, Keys: 3, Initial: []int64{5, 0, 0}, Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true},
		{ID: 1, N: 3, Keys: 3, Initial: []int64{0, 0, 5}, Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true},
		{ID: 2, N: 3, Keys: 3, Initial: []int64{0, 3, 0}, Dir: scratch(t), Mode: ModeGroupCommit, Barrier: SyncFullFsync, Bootstrap: true},
	}
	keyMK(t, cfgs)
	proxy := newMKProxy(t, 3, 3, 42)
	routes := []*net.UDPAddr{proxy.conn.LocalAddr().(*net.UDPAddr)}

	conns := make([]*net.UDPConn, 3)
	nodes := make([]*MultiNode, 3)
	cancels := make([]context.CancelFunc, 3)
	wgs := make([]sync.WaitGroup, 3)
	startNode := func(i int) {
		ctx, cancel := context.WithCancel(context.Background())
		cancels[i] = cancel
		n := nodes[i]
		conn := conns[i]
		wgs[i].Go(func() {
			if err := n.RunUDP(ctx, conn, routes, 3*time.Millisecond); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("node %d RunUDP: %v", i, err)
			}
		})
	}
	stopNode := func(i int) {
		if cancels[i] != nil {
			cancels[i]()
			wgs[i].Wait()
			cancels[i] = nil
		}
	}

	for i := range 3 {
		conn, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		check(t, conn.SetReadBuffer(4<<20))
		check(t, conn.SetWriteBuffer(4<<20))
		conns[i] = conn
		proxy.mu.Lock()
		proxy.addrs[i] = conn.LocalAddr().(*net.UDPAddr)
		proxy.mu.Unlock()
		n, err := OpenMulti(cfgs[i])
		check(t, err)
		nodes[i] = n
	}
	t.Cleanup(func() {
		for i := range 3 {
			stopNode(i)
			if conns[i] != nil {
				_ = conns[i].Close()
			}
			if nodes[i] != nil {
				_ = nodes[i].Close()
			}
		}
	})
	for i := range 3 {
		startNode(i)
	}

	// Phase 1: A consumes 2 of Key 1 (from C) and 1 of Key 2 (from B).
	_, err := nodes[0].SubmitGroups([]GroupOrder{
		{101, []Leg{{1, 2}}},
		{102, []Leg{{2, 1}}},
	})
	check(t, err)
	deadline := time.Now().Add(10 * time.Second)
	for {
		s0, err := nodes[0].Snapshot()
		check(t, err)
		s1, err := nodes[1].Snapshot()
		check(t, err)
		s2, err := nodes[2].Snapshot()
		check(t, err)
		if s0.Orders[101] != nil && s0.Orders[102] != nil && s0.Backlog == 0 && inflight([]MKState{s0, s1, s2}) == 0 {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("phase 1 timeout: s0=%+v s1=%+v s2=%+v", s0, s1, s2)
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Phase 2: C dies permanently; A crashes and reboots (Epoch 2).
	stopNode(2)
	snapC, err := nodes[2].Snapshot()
	check(t, err)
	check(t, nodes[2].Close())
	nodes[2] = nil
	check(t, conns[2].Close())
	conns[2] = nil

	stopNode(0)
	check(t, nodes[0].Close())
	reopenA := cfgs[0]
	reopenA.Bootstrap = false
	nodes[0], err = OpenMulti(reopenA)
	check(t, err)

	rebootA, err := nodes[0].Snapshot()
	check(t, err)
	if rebootA.Epoch != 2 || !rebootA.Healing[1] || !rebootA.Healing[2] ||
		rebootA.Avail[0] != 5 || rebootA.Avail[1] != -2 || rebootA.Avail[2] != -1 {
		t.Fatalf("unexpected post-reboot state on A: %+v", rebootA)
	}

	// Queue a deficit-key order (Key 1, Avail=-2) ahead of a healthy-key order (Key 2) on A,
	// and a healthy-key order (Key 0) on B that requires A to donate while C stays dead.
	_, err = nodes[0].SubmitGroups([]GroupOrder{
		{103, []Leg{{1, 1}}},
		{104, []Leg{{2, 3}}},
	})
	check(t, err)
	_, err = nodes[1].SubmitGroups([]GroupOrder{
		{201, []Leg{{0, 3}}},
	})
	check(t, err)

	// Phase 3: Resume A while C remains permanently dead.
	startNode(0)
	deadline = time.Now().Add(10 * time.Second)
	for {
		sA, err := nodes[0].Snapshot()
		check(t, err)
		sB, err := nodes[1].Snapshot()
		check(t, err)
		abSettled := true
		for k := range 3 {
			if sA.Sent[1][k] != sB.Recv[0][k] || sB.Sent[0][k] != sA.Recv[1][k] {
				abSettled = false
				break
			}
		}
		if !sA.Healing[1] && sA.Healing[2] && sA.Orders[104] != nil && sB.Orders[201] != nil && abSettled {
			if sA.Orders[103] != nil || sA.Backlog != 1 || sA.Avail[1] != -2 {
				t.Fatalf("deficit key 1 unexpectedly filled or modified: sA=%+v", sA)
			}
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("A failed to heal with B and exchange healthy keys while C is dead: sA=%+v sB=%+v", sA, sB)
		}
		time.Sleep(5 * time.Millisecond)
	}

	// Phase 4: Drain remaining healthy stock on A & B and verify 0 oversell, exact conservation, and Zero-Time Wire.
	check(t, nodes[0].ConsumeGroup(105, []Leg{{0, 2}}))
	check(t, nodes[1].ConsumeGroup(202, []Leg{{2, 1}}))
	for _, probe := range []struct {
		n   *MultiNode
		id  int64
		key uint32
	}{
		{nodes[0], 106, 0}, {nodes[0], 107, 1}, {nodes[0], 108, 2},
		{nodes[1], 203, 0}, {nodes[1], 204, 1}, {nodes[1], 205, 2},
	} {
		if err := probe.n.ConsumeGroup(probe.id, []Leg{{probe.key, 1}}); !errors.Is(err, ErrQuota) {
			t.Fatalf("oversell probe order %d key %d: got %v, want ErrQuota", probe.id, probe.key, err)
		}
	}

	stopNode(0)
	stopNode(1)
	sA, err := nodes[0].Snapshot()
	check(t, err)
	sB, err := nodes[1].Snapshot()
	check(t, err)
	if nodes[0].Wire.Rejected.Load() != 0 || nodes[0].Wire.AuthRejected.Load() != 0 ||
		nodes[1].Wire.Rejected.Load() != 0 || nodes[1].Wire.AuthRejected.Load() != 0 {
		t.Fatalf("unexpected wire rejections: A=(%d,%d) B=(%d,%d)",
			nodes[0].Wire.Rejected.Load(), nodes[0].Wire.AuthRejected.Load(),
			nodes[1].Wire.Rejected.Load(), nodes[1].Wire.AuthRejected.Load())
	}
	check(t, nodes[0].Close())
	nodes[0] = nil
	check(t, nodes[1].Close())
	nodes[1] = nil

	all := []MKState{sA, sB, snapC}
	for i, c := range cfgs {
		l, err := AuditMultiWAL(c)
		check(t, err)
		if !slices.Equal(l.Consumed, all[i].Consumed) || !slices.Equal(l.Returned, all[i].Returned) {
			t.Fatalf("node %d WAL mismatch: disk=%+v mem=%+v", i, l, all[i])
		}
		for j := range 3 {
			if !slices.Equal(l.Sent[j], all[i].Sent[j]) {
				t.Fatalf("node %d edge %d Sent WAL mismatch", i, j)
			}
		}
	}
	for k := range 3 {
		var initial, held, net, flight int64
		for i := range 3 {
			initial += cfgs[i].Initial[k]
			held += all[i].Avail[k]
			net += all[i].Consumed[k] - all[i].Returned[k]
			trueAvail := all[i].Avail[k]
			for j := range 3 {
				if i != j {
					d := all[j].Sent[i][k] - all[i].Recv[j][k]
					if d < 0 {
						t.Fatalf("key %d negative inflight %d->%d: %d", k, j, i, d)
					}
					flight += d
					trueAvail += d
				}
			}
			if trueAvail < 0 {
				t.Fatalf("key %d node %d negative true availability: %d", k, i, trueAvail)
			}
		}
		if held+net+flight != initial || net > initial {
			t.Fatalf("key %d conservation failed: initial=%d held=%d net=%d flight=%d", k, initial, held, net, flight)
		}
		if (k == 0 || k == 2) && (flight != 0 || net != initial) {
			t.Fatalf("healthy key %d did not drain cleanly: net=%d/%d flight=%d", k, net, initial, flight)
		}
	}
	ps := proxy.snapshot()
	if ps.Captured == 0 || ps.Bad != 0 || ps.ZeroTimeOK != ps.Captured {
		t.Fatalf("Zero-Time Wire check failed: %+v", ps)
	}
	t.Logf("per-peer healing with dead C: A.Epoch=%d A.Healing=%v A.Avail=%v A.Sent[B]=%v B.Sent[A]=%v ZeroTimeOK=%d/%d oversell=0 leak=0",
		sA.Epoch, sA.Healing, sA.Avail, sA.Sent[1], sB.Sent[0], ps.ZeroTimeOK, ps.Captured)
}

func TestMultiKeyPeerRebootClearsAvailAndKnown(t *testing.T) {
	c := MKConfig{ID: 0, N: 2, Keys: 2, Initial: []int64{1, 0}}
	e := newMKEngine(c, newMKLedger(c), 0)

	// Peer 1 (epoch 1) advertises Avail=5 on key 1.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 1,
		Deltas: []KeyDelta{{KeyID: 1, Avail: 5}},
	}))
	if e.peers[1].avail[1] != 5 || !e.peers[1].known[1] {
		t.Fatalf("expected peer 1 avail[1]=5 known=true, got avail=%d known=%t", e.peers[1].avail[1], e.peers[1].known[1])
	}

	// Peer 1 reboots into epoch 2 and sends a keepalive without key 1.
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 2, Q: 1}))
	if e.peers[1].avail[1] != 0 || e.peers[1].known[1] {
		t.Fatalf("stale avail/known survived peer reboot: avail=%d known=%t", e.peers[1].avail[1], e.peers[1].known[1])
	}
}

func TestMultiKeyOutOfOrderCoverDoesNotEndHealing(t *testing.T) {
	c := MKConfig{ID: 0, N: 2, Keys: 3, Initial: []int64{0, 0, 0}}
	l := newMKLedger(c)
	l.Epoch = 2
	e := newMKEngine(c, l, 0)
	if !e.peers[1].healing {
		t.Fatal("expected peer 1 to start healing on epoch 2")
	}

	// Newer frame arrives first: peer 1 has sent 2 keys (Cover=2), delivering key 0.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 10, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 0, Sent: 4}},
	}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 2 {
		t.Fatalf("healing should continue after 1 of 2 keys: healing=%t coverMax=%d", e.peers[1].healing, e.peers[1].healCoverMax)
	}

	// Older reordered frame arrives with Cover=1: must NOT prematurely end healing.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 5, Echo: 2, Cover: 1,
		Deltas: []KeyDelta{{KeyID: 0, Sent: 4}},
	}))
	if !e.peers[1].healing {
		t.Fatal("out-of-order smaller Cover frame prematurely ended healing")
	}

	// Second key arrives: now len(healed)==2 >= healCoverMax==2, healing completes.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 11, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 1, Sent: 3}},
	}))
	if e.peers[1].healing {
		t.Fatal("healing did not finish once all Cover keys arrived")
	}
}

func TestMultiKeySilentPeerHoldNeedNoDeadlock(t *testing.T) {
	for _, tc := range []struct {
		name           string
		peer2Keepalive bool
	}{
		{"partitioned_peer2", false},
		{"alive_peer2_never_reports_key2", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			// 3 nodes, 3 keys: node 0 has key 0=1, node 1 has key 1=1, key 2=0 everywhere.
			// Node 0 queues infeasible {0:1, 2:1}; node 1 queues feasible {0:1, 1:1}.
			cfgs := []MKConfig{
				{ID: 0, N: 3, Keys: 3, Initial: []int64{1, 0, 0}},
				{ID: 1, N: 3, Keys: 3, Initial: []int64{0, 1, 0}},
				{ID: 2, N: 3, Keys: 3, Initial: []int64{0, 0, 0}},
			}
			engs := make([]*mkEngine, 3)
			for i, c := range cfgs {
				l := newMKLedger(c)
				l.Epoch = 1
				engs[i] = newMKEngine(c, l, 0)
			}
			// Initial contact so node 0 sees peer 2 epoch=1 without peer 2 reporting key 2.
			for _, f := range engs[2].tick() {
				if int(f.To) != 2 {
					check(t, engs[f.To].receive(f))
				}
			}
			// Node 0 gets infeasible bundle {0:1, 2:1}; node 1 gets feasible {0:1, 1:1}.
			engs[0].backlog = append(engs[0].backlog, GroupOrder{1, []Leg{{0, 1}, {2, 1}}})
			engs[0].need[0], engs[0].need[2] = 1, 1
			engs[1].backlog = append(engs[1].backlog, GroupOrder{2, []Leg{{0, 1}, {1, 1}}})
			engs[1].need[0], engs[1].need[1] = 1, 1

			filled := false
			for range 120 {
				var frames []MultiKeyFrame
				frames = append(frames, engs[0].tick()...)
				frames = append(frames, engs[1].tick()...)
				if tc.peer2Keepalive {
					// Peer 2 stays alive answering probes, never reporting key 2.
					for _, f := range engs[2].tick() {
						f.Deltas = nil
						frames = append(frames, f)
					}
				}
				for _, f := range frames {
					if int(f.To) == 2 && !tc.peer2Keepalive {
						continue
					}
					if int(f.To) == 2 && tc.peer2Keepalive {
						// Deliver only keepalive/probe header so peer 2 doesn't learn demand for key 2.
						f.Deltas = nil
					}
					check(t, engs[f.To].receive(f))
				}
				if engs[1].Orders[2] != nil {
					filled = true
					break
				}
			}
			if !filled {
				t.Fatalf("node 1 feasible bundle deadlocked on node 0 holdNeed (holdNeed=%v, holdSince=%v, p2.missed=%d)",
					engs[0].holdNeed, engs[0].holdSince, engs[0].peers[2].missedProbes)
			}
		})
	}
}

// Regression test for RT6: neither replayed stale frames nor half-duplex frames
// (without echoing node 0's probe) may reset missedProbes and balloon holdTTL()
// toward mkBackoffMax (2048 ticks).
func TestMultiKeyRT6StaleAndHalfDuplexDoNotBalloonHoldTTL(t *testing.T) {
	for _, tc := range []struct {
		name        string
		advancingQ  bool
	}{
		{"replayed_stale_frame", false},
		{"half_duplex_fresh_Q_no_probe_echo", true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			cfgs := []MKConfig{
				{ID: 0, N: 3, Keys: 3, Initial: []int64{1, 0, 0}},
				{ID: 1, N: 3, Keys: 3, Initial: []int64{0, 1, 0}},
				{ID: 2, N: 3, Keys: 3, Initial: []int64{0, 0, 0}},
			}
			engs := make([]*mkEngine, 3)
			for i, c := range cfgs {
				l := newMKLedger(c)
				l.Epoch = 1
				engs[i] = newMKEngine(c, l, 0)
			}
			// Initial contact from peer 2 (epoch 1) without reporting key 2.
			initialP2 := MultiKeyFrame{From: 2, To: 0, Epoch: 1, Q: 1, Echo: 1}
			check(t, engs[0].receive(initialP2))
			check(t, engs[1].receive(MultiKeyFrame{From: 2, To: 1, Epoch: 1, Q: 1, Echo: 1}))

			// Node 0 queues infeasible {0:1, 2:1}; node 1 queues feasible {0:1, 1:1}.
			engs[0].backlog = append(engs[0].backlog, GroupOrder{1, []Leg{{0, 1}, {2, 1}}})
			engs[0].need[0], engs[0].need[2] = 1, 1
			engs[1].backlog = append(engs[1].backlog, GroupOrder{2, []Leg{{0, 1}, {1, 1}}})
			engs[1].need[0], engs[1].need[1] = 1, 1

			var maxTTL int64
			filled := false
			q := uint64(1)
			for range 100 {
				var frames []MultiKeyFrame
				frames = append(frames, engs[0].tick()...)
				frames = append(frames, engs[1].tick()...)
				for _, f := range frames {
					if int(f.To) == 2 {
						continue // peer 2 never receives probes (half-duplex / stale replay)
					}
					check(t, engs[f.To].receive(f))
				}
				if tc.advancingQ {
					q++
				}
				// Flood node 0 with stale or half-duplex frames carrying AQ=0.
				check(t, engs[0].receive(MultiKeyFrame{From: 2, To: 0, Epoch: 1, Q: q, Echo: 1, AQ: 0}))
				if ttl := engs[0].holdTTL(); ttl > maxTTL {
					maxTTL = ttl
				}
				if engs[1].Orders[2] != nil {
					filled = true
					break
				}
			}
			if !filled {
				t.Fatalf("RT6 deadlock: node 1 feasible bundle did not fill (missed=%d silent=%v holdTTL=%d backoff=%d)",
					engs[0].peers[2].missedProbes, engs[0].peerSilent(&engs[0].peers[2]), engs[0].holdTTL(), engs[0].peers[2].backoff)
			}
			if !engs[0].peerSilent(&engs[0].peers[2]) {
				t.Fatalf("RT6: peer 2 not marked silent despite zero probe echoes (missed=%d)", engs[0].peers[2].missedProbes)
			}
			if maxTTL > 4*mkBackoffMin {
				t.Fatalf("RT6: holdTTL ballooned to %d (want <= %d)", maxTTL, 4*mkBackoffMin)
			}
		})
	}
}

// Regression test for RT7: echoP must be monotonically non-decreasing within an
// epoch (ignoring reordered older probes) and must reset when the peer reboots
// into a higher epoch so low probe serials in the new epoch are echoed.
func TestMultiKeyRT7MonotonicEchoPAndRebootReset(t *testing.T) {
	c := MKConfig{ID: 0, N: 2, Keys: 2, Initial: []int64{1, 1}}
	l := newMKLedger(c)
	l.Epoch = 1
	e := newMKEngine(c, l, 0)

	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 1, Q: 20, Echo: 1, P: 20}))
	if e.peers[1].echoP != 20 || !e.peers[1].needEcho {
		t.Fatalf("expected echoP=20 needEcho=true, got %d %v", e.peers[1].echoP, e.peers[1].needEcho)
	}
	// Reordered older probe must not roll back echoP.
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 1, Q: 10, Echo: 1, P: 10}))
	if e.peers[1].echoP != 20 {
		t.Fatalf("RT7: out-of-order older probe rolled back echoP to %d", e.peers[1].echoP)
	}
	frames := e.tick()
	if len(frames) == 0 || frames[0].AQ != 20 {
		t.Fatalf("expected emitted AQ=20, got %+v", frames)
	}
	// Duplicate / older probe after echo must not re-arm needEcho or regress echoP.
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 1, Q: 15, Echo: 1, P: 15}))
	if e.peers[1].echoP != 20 || e.peers[1].needEcho {
		t.Fatalf("RT7: stale probe re-armed echo: echoP=%d needEcho=%v", e.peers[1].echoP, e.peers[1].needEcho)
	}
	// Peer 1 reboots into Epoch 2 with fresh serial P=1: echoP must reset and echo 1.
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 2, Q: 1, Echo: 1, P: 1}))
	if e.peers[1].echoP != 1 || !e.peers[1].needEcho {
		t.Fatalf("RT7: reboot did not reset echoP: echoP=%d needEcho=%v", e.peers[1].echoP, e.peers[1].needEcho)
	}
	frames = e.tick()
	if len(frames) == 0 || frames[0].AQ != 1 {
		t.Fatalf("expected emitted AQ=1 after peer reboot, got %+v", frames)
	}
}

// Regression test for RT8: delayed frames from an older peer epoch must never
// pollute healed/healCoverMax or prematurely terminate healing, and repeated
// peer crash/reboots must cleanly reset healing progress for the new epoch.
func TestMultiKeyRT8DelayedOldEpochAndDoubleRebootHealing(t *testing.T) {
	c := MKConfig{ID: 0, N: 2, Keys: 3, Initial: []int64{0, 0, 0}}
	l := newMKLedger(c)
	l.Epoch = 2
	e := newMKEngine(c, l, 0)
	if !e.peers[1].healing {
		t.Fatal("expected peer 1 to start healing on epoch 2")
	}

	// Peer 1 (epoch 1) delivers 1 of 2 keys.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 1, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 0, Sent: 3}},
	}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 2 || len(e.peers[1].healed) != 1 {
		t.Fatalf("unexpected initial healing state: healing=%v coverMax=%d healed=%d", e.peers[1].healing, e.peers[1].healCoverMax, len(e.peers[1].healed))
	}

	// Peer 1 crashes and reboots into epoch 2 (Echo=0, hasn't heard node 0 yet).
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 2, Q: 1, Echo: 0}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 0 || len(e.peers[1].healed) != 0 {
		t.Fatalf("RT8: peer reboot did not reset heal state: healing=%v coverMax=%d healed=%d", e.peers[1].healing, e.peers[1].healCoverMax, len(e.peers[1].healed))
	}

	// Delayed frames from older epoch 1 (both with Cover=1 and Cover=0) must NOT
	// pollute healed or prematurely end healing.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 1, Q: 2, Echo: 2, Cover: 1,
		Deltas: []KeyDelta{{KeyID: 1, Sent: 2}},
	}))
	check(t, e.receive(MultiKeyFrame{From: 1, To: 0, Epoch: 1, Q: 3, Echo: 2, Cover: 0}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 0 || len(e.peers[1].healed) != 0 {
		t.Fatalf("RT8: delayed old-epoch frame polluted/ended healing: healing=%v coverMax=%d healed=%d", e.peers[1].healing, e.peers[1].healCoverMax, len(e.peers[1].healed))
	}

	// Peer 1 (epoch 2) sends key 1 of Cover=2: key 0 from epoch 1 was cleared, so healing continues.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 2, Q: 2, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 1, Sent: 2}},
	}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 2 || len(e.peers[1].healed) != 1 {
		t.Fatalf("RT8: healing ended prematurely on partial epoch-2 replay: healing=%v coverMax=%d healed=%d", e.peers[1].healing, e.peers[1].healCoverMax, len(e.peers[1].healed))
	}

	// Second peer reboot into epoch 3: resets healed again and requires full epoch-3 cover.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 3, Q: 1, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 0, Sent: 5}},
	}))
	if !e.peers[1].healing || e.peers[1].healCoverMax != 2 || len(e.peers[1].healed) != 1 {
		t.Fatalf("RT8: double reboot did not reset heal state cleanly: healing=%v coverMax=%d healed=%d", e.peers[1].healing, e.peers[1].healCoverMax, len(e.peers[1].healed))
	}

	// Completing epoch-3 cover finishes healing with updated cumulative Sent.
	check(t, e.receive(MultiKeyFrame{
		From: 1, To: 0, Epoch: 3, Q: 2, Echo: 2, Cover: 2,
		Deltas: []KeyDelta{{KeyID: 1, Sent: 2}},
	}))
	if e.peers[1].healing || e.recv[1][0] != 5 || e.recv[1][1] != 2 {
		t.Fatalf("RT8: epoch-3 cover did not finish healing cleanly: healing=%v recv=%v", e.peers[1].healing, e.recv[1])
	}
}
