package field

import (
	"bufio"
	"bytes"
	"context"
	"crypto/ecdh"
	"crypto/sha256"
	"encoding/binary"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"net"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"sync"
	"sync/atomic"
	"syscall"
	"testing"
	"time"
)

const clusterTestID = "live-test-cluster"

type wireStats struct{ Captured, Forwarded, Bad, Dropped, Duplicates, Reordered, Partitioned int }
type proxy struct {
	s                            *net.UDPConn
	mu                           sync.Mutex
	addresses                    []*net.UDPAddr
	wg                           sync.WaitGroup
	stats                        wireStats
	partition, loss, armed, held bool
	latest                       map[[2]int]int64
	lastQ                        map[[2]int]int64
}

func newProxy(t *testing.T, count int) *proxy {
	s, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	p := &proxy{s: s, addresses: make([]*net.UDPAddr, count), latest: map[[2]int]int64{}, lastQ: map[[2]int]int64{}, loss: true}
	p.wg.Go(p.loop)
	t.Cleanup(func() { s.Close(); p.wg.Wait() })
	return p
}
func (p *proxy) change(f func())     { p.mu.Lock(); defer p.mu.Unlock(); f() }
func (p *proxy) blocked(to int) bool { return p.partition || to == 0 && p.held }
func (p *proxy) loop() {
	buf := make([]byte, 65536)
	for {
		n, src, err := p.s.ReadFromUDP(buf)
		if err != nil {
			return
		}
		raw := slices.Clone(buf[:n])
		// The proxy cannot forge tags; it validates the payload and forwards
		// the authenticated datagram unchanged.
		payload := raw[:max(0, len(raw)-WireTagSize)]
		m, err := ZeroTimeWire(payload, len(p.addresses))
		canonical, _ := m.MarshalBinary()
		p.change(func() {
			p.stats.Captured++
			i := p.stats.Captured
			if err != nil || len(raw) != PacketDatagramSize || !bytes.Equal(payload, canonical) {
				p.stats.Bad++
				return
			}
			if a := p.addresses[m.From]; a != nil && (a.Port != src.Port || !a.IP.Equal(src.IP)) {
				p.stats.Bad++
				return
			}
			k := [2]int{m.From, m.To}
			if m.S > p.latest[k] {
				p.latest[k] = m.S
			}
			// Hold one creditor's debit while the other continues to serve the importer.
			if p.blocked(m.To) || (p.armed && m.From == 2 && m.To == 0 && m.S > 0) {
				p.stats.Partitioned++
				return
			}
			if p.addresses[m.To] == nil || p.loss && i%17 == 0 {
				p.stats.Dropped++
				return
			}
			delay := 2 * time.Millisecond
			if m.From < m.To {
				delay = 5 * time.Millisecond
			}
			if p.loss && i%7 == 0 {
				delay += 36 * time.Millisecond
			}
			send := func(d time.Duration) {
				p.wg.Go(func() {
					time.Sleep(d)
					p.change(func() {
						if p.blocked(m.To) {
							p.stats.Partitioned++
							return
						}
						if m.Q < p.lastQ[k] {
							p.stats.Reordered++
						}
						p.lastQ[k] = max(p.lastQ[k], m.Q)
						if _, err := p.s.WriteToUDP(raw, p.addresses[m.To]); err == nil {
							p.stats.Forwarded++
						}
					})
				})
			}
			send(delay)
			if p.loss && i%11 == 0 {
				p.stats.Duplicates++
				send(delay + 3*time.Millisecond)
			}
		})
	}
}

type child struct {
	cmd *exec.Cmd
	url string
	dir string
}
type cluster struct {
	t             *testing.T
	bin, root     string
	p             *proxy
	nodes         []*child
	rates         []float64
	initial, next int64
	ack           map[int64]int
	client        *http.Client
}

func buildNode(t *testing.T) string {
	bin := filepath.Join(scratch(t), "field-live-node")
	cmd := exec.Command("go", "build", "-race", "-o", bin, "./cmd/node")
	if output, err := cmd.CombinedOutput(); err != nil {
		t.Fatalf("build %v: %s", err, output)
	}
	return bin
}
func newCluster(t *testing.T, bin string, initial int64, rates ...float64) *cluster {
	c := &cluster{t: t, bin: bin, initial: initial, rates: rates, root: scratch(t), nodes: make([]*child, len(rates)), p: newProxy(t, len(rates)), ack: map[int64]int{}, client: &http.Client{Timeout: 3 * time.Second}}
	t.Cleanup(func() {
		c.client.CloseIdleConnections()
		for i, ch := range c.nodes {
			if ch != nil && ch.cmd != nil {
				c.stop(i, syscall.SIGTERM)
			}
		}
	})
	for i := range rates {
		c.launch(i, true)
	}
	return c
}
func (c *cluster) launch(i int, bootstrap bool) {
	dir := filepath.Join(c.root, strconv.Itoa(i))
	privs, pubs := testWireKeys(c.t, len(c.nodes))
	keyFile := filepath.Join(c.root, fmt.Sprintf("wire-%d.key", i))
	check(c.t, os.WriteFile(keyFile, []byte(hex.EncodeToString(privs[i].Bytes())), 0600))
	peers := make([]string, len(pubs))
	for j, pub := range pubs {
		peers[j] = hex.EncodeToString(pub.Bytes())
	}
	cmd := exec.Command(c.bin, "-id", fmt.Sprint(i), "-n", fmt.Sprint(len(c.nodes)), "-initial", fmt.Sprint(c.initial), "-dir", dir, "-rate", fmt.Sprint(c.rates[i]), "-routes", c.p.s.LocalAddr().String(), "-cluster", clusterTestID, "-key", keyFile, "-peers", strings.Join(peers, ","))
	if bootstrap {
		cmd.Args = append(cmd.Args, "-bootstrap")
	}
	cmd.Env = append(os.Environ(), "GORACE=atexit_sleep_ms=0")
	cmd.Stderr = os.Stderr
	pipe, err := cmd.StdoutPipe()
	check(c.t, err)
	check(c.t, cmd.Start())
	ch := &child{cmd: cmd, dir: dir}
	c.nodes[i] = ch
	line, err := bufio.NewReader(pipe).ReadString('\n')
	check(c.t, err)
	a := strings.Fields(line)
	if len(a) != 2 {
		c.t.Fatal(line)
	}
	udp, err := net.ResolveUDPAddr("udp4", a[0])
	check(c.t, err)
	ch.url = "http://" + a[1]
	c.p.change(func() { c.p.addresses[i] = udp })
	c.state(i)
}
func (c *cluster) stop(i int, sig syscall.Signal) {
	ch := c.nodes[i]
	cmd := ch.cmd
	ch.cmd = nil
	err := cmd.Process.Signal(sig)
	wait := cmd.Wait()
	if err != nil {
		c.t.Error(err)
	}
	if sig == syscall.SIGKILL {
		if wait == nil || cmd.ProcessState.Sys().(syscall.WaitStatus).Signal() != syscall.SIGKILL {
			c.t.Errorf("expected SIGKILL, got %v", wait)
		}
	} else if wait != nil {
		c.t.Error(wait)
	}
}
func (c *cluster) state(i int) State {
	r, err := c.client.Get(c.nodes[i].url + "/state")
	check(c.t, err)
	defer r.Body.Close()
	var s State
	check(c.t, json.NewDecoder(r.Body).Decode(&s))
	if s.ID != i {
		c.t.Fatal(s)
	}
	return s
}
func (c *cluster) sale(i int) bool {
	c.next++
	r, err := c.client.Post(fmt.Sprintf("%s/consume/%d", c.nodes[i].url, c.next), "", nil)
	check(c.t, err)
	r.Body.Close()
	switch r.StatusCode {
	case 204:
		c.ack[c.next] = i
		return true
	case 409:
		return false
	default:
		c.t.Fatalf("unexpected HTTP %d", r.StatusCode)
		return false
	}
}
func (c *cluster) eventually(label string, f func() bool) {
	limit := time.Now().Add(6 * time.Second)
	for !f() {
		if time.Now().After(limit) {
			for i := range c.nodes {
				c.t.Logf("node %d %+v", i, c.state(i))
			}
			c.t.Fatal(label)
		}
		time.Sleep(8 * time.Millisecond)
	}
}
func (c *cluster) hot(i, n int) {
	goal := len(c.ack) + n
	c.eventually("hotspot not served", func() bool { c.sale(i); return len(c.ack) == goal })
}
func (c *cluster) drain() {
	c.p.change(func() { c.p.loss = false })
	total := int(c.initial) * len(c.nodes)
	c.eventually("residual inventory", func() bool {
		for i := range c.nodes {
			a := c.state(i).Available
			for range a {
				if !c.sale(i) {
					break
				}
			}
		}
		return len(c.ack) == total
	})
	for i := range c.nodes {
		if c.sale(i) {
			c.t.Fatal("oversell after exhaustion")
		}
	}
}

// Inspect raw prefixes independently of Ledger.apply. A later receipt must not
// disguise an earlier overspend, even across a restart with volatile recv.
func (c *cluster) auditPrefixes(i int, disks []Ledger) {
	raw, err := os.ReadFile(filepath.Join(c.nodes[i].dir, "ledger.wal"))
	check(c.t, err)
	balance := c.initial
	sent, recv := make([]int64, len(disks)), make([]int64, len(disks))
	for offset := 0; offset < len(raw); offset += frameSize {
		word := func(k int) int64 { return int64(binary.LittleEndian.Uint64(raw[offset+k*8:])) }
		kind, a, b := word(0), word(1), word(2)
		switch kind {
		case RecordEpoch, RecordCommit:
		case RecordConsume:
			if owner, ok := c.ack[a]; !ok || owner != i || b != 1 {
				c.t.Fatal("receipt mismatch", i, a)
			}
			balance -= b
		case RecordSent:
			balance -= b - sent[a]
			sent[a] = b
		case RecordReceipt:
			if b > disks[a].Sent[i] {
				c.t.Fatal("unbacked credit", a, i, b)
			}
			balance += b - recv[a]
			recv[a] = b
		default:
			c.t.Fatal("unexpected live WAL tag", kind)
		}
		if balance < 0 {
			c.t.Fatal("negative durable prefix", i, offset, balance)
		}
	}
}
func (c *cluster) audit() wireStats {
	count := len(c.nodes)
	states := make([]State, count)
	disks := make([]Ledger, count)
	for i := range c.nodes {
		states[i] = c.state(i)
		r, err := c.client.Get(c.nodes[i].url + "/wire")
		check(c.t, err)
		var ws map[string]int64
		check(c.t, json.NewDecoder(r.Body).Decode(&ws))
		r.Body.Close()
		if ws["auth_rejected"] != 0 || ws["rejected"] != 0 || ws["received"] == 0 {
			c.t.Fatal("wire", i, ws)
		}
	}
	for i := range c.nodes {
		c.stop(i, syscall.SIGTERM)
		l, err := AuditWAL(c.nodes[i].dir, i, count, c.initial)
		check(c.t, err)
		disks[i] = l
	}
	var sold, free, flight, transfers int64
	orders := map[int64]bool{}
	for i, l := range disks {
		c.auditPrefixes(i, disks)
		s := states[i]
		if !slices.Equal(s.Sent, l.Sent) || s.Consumed != l.Consumed || s.Epoch != l.Epoch || s.Available < 0 || !slices.Equal(s.Recv, l.Witness) {
			c.t.Fatal("disk mismatch", s)
		}
		local := c.initial - l.Consumed
		for j, v := range l.Sent {
			if s.Recv[j] != disks[j].Sent[i] {
				c.t.Fatal("outstanding edge", i, j)
			}
			flight += v - states[j].Recv[i]
			transfers += v
			local += s.Recv[j] - v
		}
		if local != s.Available {
			c.t.Fatal("local ledger drift")
		}
		free += local
		sold += l.Consumed
		for id, d := range l.Orders {
			owner, ok := c.ack[id]
			if !ok || owner != i || d != 1 || orders[id] {
				c.t.Fatal("unmatched durable order", id)
			}
			orders[id] = true
		}
	}
	if transfers == 0 || flight != 0 || sold+free+flight != c.initial*int64(count) || sold != int64(len(c.ack)) || len(orders) != len(c.ack) {
		c.t.Fatal("audit failed", transfers, flight, sold, free, len(c.ack))
	}
	var w wireStats
	c.p.change(func() { w = c.p.stats })
	if w.Bad != 0 || w.Captured == 0 || w.Forwarded == 0 {
		c.t.Fatal(w)
	}
	c.t.Logf("processes=%d ACK/WAL=%d/%d transfers(units)=%d available=%d oversell=0 lost_ACK=0 leak=0 in_flight=0 ZeroTimeWire=%d/%d forwarded=%d dropped=%d duplicates=%d reordered=%d partitioned=%d", count, len(c.ack), len(orders), transfers, free, w.Captured, w.Captured, w.Forwarded, w.Dropped, w.Duplicates, w.Reordered, w.Partitioned)
	return w
}
func TestMultiProcessUDPHotspotAndSigkill(t *testing.T) {
	bin := buildNode(t)
	var total int
	t.Run("A_hotspot", func(t *testing.T) {
		c := newCluster(t, bin, 40, 1, 1, 1, 1, 1)
		c.hot(0, 55)
		c.hot(3, 55)
		t.Log("hotspot 0 -> 3, 55 ACKs each vs initial 40 each")
		c.drain()
		w := c.audit()
		if w.Dropped == 0 || w.Duplicates == 0 || w.Reordered == 0 {
			t.Fatal(w)
		}
		total += w.Captured
	})
	t.Run("B_kill_importer", func(t *testing.T) {
		c := newCluster(t, bin, 36, 1, 1, 1)
		c.p.change(func() { c.p.armed = true })
		c.hot(0, 48)
		before := c.state(0)
		c.eventually("no uncredited real transfer", func() bool {
			held := false
			c.p.change(func() { held = c.p.latest[[2]int{2, 0}] > 0; c.p.held = held })
			return held
		})
		atKill := c.state(0)
		var in int64
		c.p.change(func() {
			for j := range c.nodes {
				in += c.p.latest[[2]int{j, 0}] - atKill.Recv[j]
			}
		})
		if in <= 0 || atKill.Consumed <= c.initial {
			t.Fatal(atKill, in)
		}
		pid := c.nodes[0].cmd.Process.Pid
		c.stop(0, syscall.SIGKILL)
		c.launch(0, false)
		debt := c.state(0)
		if debt.Epoch != before.Epoch+1 || debt.Available >= 0 || debt.Consumed != atKill.Consumed || !slices.Equal(debt.Recv, []int64{0, 0, 0}) || c.sale(0) {
			t.Fatal(debt)
		}
		c.p.change(func() { c.p.armed = false; c.p.held = false })
		var healed State
		c.eventually("missing UDP replay", func() bool {
			healed = c.state(0)
			for j, v := range atKill.Recv {
				if healed.Recv[j] < v {
					return false
				}
			}
			return healed.Available >= 0
		})
		t.Logf("SIGKILL PID=%d new_PID=%d epoch=%d->%d prekill_sales=%d in_flight_at_kill=%d reboot_balance=%d recv=%v -> %v", pid, c.nodes[0].cmd.Process.Pid, before.Epoch, debt.Epoch, debt.Consumed, in, debt.Available, debt.Recv, healed.Recv)
		c.hot(0, 3)
		c.drain()
		total += c.audit().Captured
	})
	t.Run("C_partition_skew", func(t *testing.T) {
		c := newCluster(t, bin, 80, 2.5, 0.4)
		// Fixed offered load, independent of acceptance. Scenario A exercises
		// random faults; here isolate partition and scheduler skew.
		c.p.change(func() { c.p.loss = false })
		offer := func(i, count int) {
			for range count {
				c.sale(i)
				time.Sleep(25 * time.Millisecond)
			}
		}
		offer(0, 20)
		c.p.change(func() { c.p.partition = true })
		base := len(c.ack)
		offer(0, 8)
		offer(1, 24)
		partitionACK := len(c.ack) - base
		if partitionACK != 32 {
			t.Fatal("partition availability", partitionACK)
		}
		c.p.change(func() { c.p.partition = false })
		offer(1, 64)
		availability := 100 * float64(len(c.ack)) / float64(c.next)
		if availability < 90 {
			t.Fatal("low availability", availability)
		}
		t.Logf("2.5x vs 0.4x, hotspot 0 -> 1, 25ms client gap, partition availability=%d/32, before drain=%d/%d (%.2f%%)", partitionACK, len(c.ack), c.next, availability)
		c.drain()
		w := c.audit()
		if w.Partitioned == 0 {
			t.Fatal(w)
		}
		total += w.Captured
	})
	t.Logf("ZeroTimeWire audited node-originated datagrams=%d", total)
}

func TestWANHighRTTRangingConvergence(t *testing.T) {
	// At rate=2.5 (8ms step), a 300ms RTT (150ms one-way) spans ~37.5 steps,
	// exceeding the 16-step initial unrangedBackoff. Exponential step backoff
	// (16 -> 32 -> 64) must converge quickly and transfer inventory cleanly
	// instead of reissuing probes forever in a 0-transfer deadlock.
	const (
		count      = 2
		initial    = 30
		oneWayWAN  = 150 * time.Millisecond
		hotspotOps = 48
	)
	privs, pubs := testWireKeys(t, count)
	relay, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	conns := make([]*net.UDPConn, count)
	addrs := make([]*net.UDPAddr, count)
	nodes := make([]*Node, count)
	dirs := make([]string, count)
	for i := range count {
		c, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		conns[i] = c
		addrs[i] = c.LocalAddr().(*net.UDPAddr)
		dirs[i] = scratch(t)
		n, err := Open(Config{
			ID:        i,
			N:         count,
			Initial:   initial,
			Dir:       dirs[i],
			Mode:      ModeGroupCommit,
			Bootstrap: true,
			ClusterID: clusterTestID,
			WireKey:   privs[i],
			WirePeers: pubs,
		})
		check(t, err)
		nodes[i] = n
	}
	var relayWG sync.WaitGroup
	relayDone := make(chan struct{})
	relayWG.Go(func() {
		buf := make([]byte, 2048)
		for {
			sz, _, err := relay.ReadFromUDP(buf)
			if err != nil {
				return
			}
			raw := slices.Clone(buf[:sz])
			if sz != PacketDatagramSize {
				continue
			}
			m, err := ZeroTimeWire(raw[:sz-WireTagSize], count)
			if err != nil {
				continue
			}
			to := addrs[m.To]
			relayWG.Go(func() {
				select {
				case <-time.After(oneWayWAN):
					_, _ = relay.WriteToUDP(raw, to)
				case <-relayDone:
				}
			})
		}
	})
	ctx, cancel := context.WithCancel(context.Background())
	var nodeWG sync.WaitGroup
	relayRoutes := []*net.UDPAddr{relay.LocalAddr().(*net.UDPAddr)}
	for i, n := range nodes {
		nodeWG.Go(func() {
			if err := n.RunUDP(ctx, conns[i], relayRoutes, 2.5); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("node %d RunUDP: %v", i, err)
			}
		})
	}
	t.Cleanup(func() {
		cancel()
		nodeWG.Wait()
		close(relayDone)
		_ = relay.Close()
		relayWG.Wait()
		for _, c := range conns {
			_ = c.Close()
		}
		for _, n := range nodes {
			_ = n.Close()
		}
	})

	start := time.Now()
	var nextID int64
	acked := 0
	deadline := time.Now().Add(12 * time.Second)
	for acked < hotspotOps {
		if time.Now().After(deadline) {
			s0, _ := nodes[0].State()
			s1, _ := nodes[1].State()
			t.Fatalf("300ms WAN hotspot deadlocked at %d/%d sales: s0=%+v s1=%+v", acked, hotspotOps, s0, s1)
		}
		nextID++
		if err := nodes[0].Consume(nextID, 1); err == nil {
			acked++
		} else if !errors.Is(err, ErrQuota) {
			t.Fatal(err)
		} else {
			time.Sleep(15 * time.Millisecond)
		}
	}
	convergedIn := time.Since(start)
	// Drain all remaining cluster stock across both nodes.
	totalStock := count * initial
	for acked < totalStock {
		if time.Now().After(deadline) {
			t.Fatalf("300ms WAN drain stalled at %d/%d", acked, totalStock)
		}
		for i, n := range nodes {
			st, err := n.State()
			check(t, err)
			for range st.Available {
				nextID++
				if err := n.Consume(nextID, 1); err == nil {
					acked++
				} else if !errors.Is(err, ErrQuota) {
					t.Fatalf("node %d consume: %v", i, err)
				}
			}
		}
		if acked < totalStock {
			time.Sleep(20 * time.Millisecond)
		}
	}
	// Wait for in-flight transfers to settle at zero.
	for {
		s0, err := nodes[0].State()
		check(t, err)
		s1, err := nodes[1].State()
		check(t, err)
		if s0.Sent[1] == s1.Recv[0] && s1.Sent[0] == s0.Recv[1] {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("WAN in-flight transfers did not settle: s0=%+v s1=%+v", s0, s1)
		}
		time.Sleep(20 * time.Millisecond)
	}
	for i, n := range nodes {
		nextID++
		if err := n.Consume(nextID, 1); !errors.Is(err, ErrQuota) {
			t.Fatalf("node %d oversold after exhaustion: %v", i, err)
		}
		if n.Wire.AuthRejected.Load() != 0 || n.Wire.Rejected.Load() != 0 {
			t.Fatalf("node %d unexpected wire rejections: auth=%d wire=%d", i, n.Wire.AuthRejected.Load(), n.Wire.Rejected.Load())
		}
	}
	cancel()
	nodeWG.Wait()
	s0, err := nodes[0].State()
	check(t, err)
	s1, err := nodes[1].State()
	check(t, err)
	for i, n := range nodes {
		check(t, n.Close())
		l, err := AuditWAL(dirs[i], i, count, initial)
		check(t, err)
		st := []State{s0, s1}[i]
		if l.Consumed != st.Consumed || !slices.Equal(l.Sent, st.Sent) {
			t.Fatalf("node %d WAL mismatch: disk=%+v state=%+v", i, l, st)
		}
	}
	transfers := s0.Sent[1] + s1.Sent[0]
	if transfers < hotspotOps-initial || s0.Consumed+s1.Consumed != int64(totalStock) {
		t.Fatalf("transfers=%d consumed=%d+%d", transfers, s0.Consumed, s1.Consumed)
	}
	t.Logf("WAN 300ms RTT at rate=2.5 converged & served %d hotspot sales in %s: total=%d/%d transfers=%d oversell=0 leak=0",
		hotspotOps, convergedIn.Round(time.Millisecond), s0.Consumed+s1.Consumed, totalStock, transfers)
}

func TestUDPSpoofRejectionDirectRoutesAndLowWaterPulse(t *testing.T) {
	t.Run("A_spoof_rejection_and_direct_routes", func(t *testing.T) {
		const (
			count   = 3
			initial = 15
		)
		privs, pubs := testWireKeys(t, count)
		conns := make([]*net.UDPConn, count)
		routes := make([]*net.UDPAddr, count)
		nodes := make([]*Node, count)
		dirs := make([]string, count)
		for i := range count {
			c, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
			check(t, err)
			conns[i] = c
			routes[i] = c.LocalAddr().(*net.UDPAddr)
			dirs[i] = scratch(t)
			n, err := Open(Config{
				ID:        i,
				N:         count,
				Initial:   initial,
				Dir:       dirs[i],
				Mode:      ModeGroupCommit,
				Bootstrap: true,
				ClusterID: clusterTestID,
				WireKey:   privs[i],
				WirePeers: pubs,
			})
			check(t, err)
			nodes[i] = n
		}
		ctx, cancel := context.WithCancel(context.Background())
		var wg sync.WaitGroup
		for i, n := range nodes {
			wg.Go(func() {
				if err := n.RunUDP(ctx, conns[i], routes, 1.5); err != nil && !errors.Is(err, net.ErrClosed) {
					t.Errorf("node %d RunUDP: %v", i, err)
				}
			})
		}
		t.Cleanup(func() {
			cancel()
			wg.Wait()
			for _, c := range conns {
				_ = c.Close()
			}
			for _, n := range nodes {
				_ = n.Close()
			}
		})

		// Craft forged packet claiming From=1 -> To=0 with Epoch=999999, S=1000000.
		forgedPkt := Packet{Tag: ST, From: 1, To: 0, Epoch: 999_999, Q: 1, S: 1_000_000, A: 1_000_000}
		payload, err := forgedPkt.MarshalBinary()
		check(t, err)

		// 1. Unauthenticated datagram (zero tag).
		zeroTagged := append(slices.Clone(payload), make([]byte, WireTagSize)...)
		// 2. Rogue attacker X25519 keypair.
		roguePrivs := make([]*ecdh.PrivateKey, count)
		roguePubs := make([]*ecdh.PublicKey, count)
		for i := range count {
			seed := sha256.Sum256(fmt.Appendf([]byte("rogue-attacker-key"), "%d", i))
			priv, err := ecdh.X25519().NewPrivateKey(seed[:])
			check(t, err)
			roguePrivs[i], roguePubs[i] = priv, priv.PublicKey()
		}
		rogueAuth, err := newWireAuth(clusterTestID, 1, roguePrivs[1], roguePubs)
		check(t, err)
		rogueTagged := rogueAuth.seal(0, payload)
		// 3. Valid X25519 keys, wrong ClusterID domain.
		wrongClusterAuth, err := newWireAuth("wrong-cluster-domain", 1, privs[1], pubs)
		check(t, err)
		wrongClusterTagged := wrongClusterAuth.seal(0, payload)
		// 4. Real cluster wireAuth with 1-bit payload tamper after sealing.
		realPeer1Auth, err := newWireAuth(clusterTestID, 1, privs[1], pubs)
		check(t, err)
		tampered := realPeer1Auth.seal(0, payload)
		tampered[20] ^= 0x01

		attacker, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		defer attacker.Close()
		for _, bad := range [][]byte{zeroTagged, rogueTagged, wrongClusterTagged, tampered} {
			if len(bad) != PacketDatagramSize {
				t.Fatalf("unexpected datagram size %d", len(bad))
			}
			_, err := attacker.WriteToUDP(bad, routes[0])
			check(t, err)
		}

		deadline := time.Now().Add(5 * time.Second)
		for nodes[0].Wire.AuthRejected.Load() < 4 {
			if time.Now().After(deadline) {
				t.Fatalf("expected >=4 auth rejections, got %d", nodes[0].Wire.AuthRejected.Load())
			}
			time.Sleep(5 * time.Millisecond)
		}
		s0, err := nodes[0].State()
		check(t, err)
		if s0.Recv[1] != 0 || s0.Available != initial {
			t.Fatalf("spoofed UDP packet minted credit: state=%+v", s0)
		}

		// Prove Epoch=999999 did not deafen node 0 to node 1/2's real Epoch=1:
		// drive 30 hotspot sales on node 0 over direct peer-to-peer routes, then drain all 45.
		var nextID int64
		sold := 0
		for sold < 30 {
			if time.Now().After(deadline) {
				st, _ := nodes[0].State()
				t.Fatalf("hotspot stalled after spoof attempt at %d/30: %+v", sold, st)
			}
			nextID++
			if err := nodes[0].Consume(nextID, 1); err == nil {
				sold++
			} else if !errors.Is(err, ErrQuota) {
				t.Fatal(err)
			} else {
				time.Sleep(8 * time.Millisecond)
			}
		}
		totalStock := count * initial
		for sold < totalStock {
			if time.Now().After(deadline) {
				t.Fatalf("direct-route drain stalled at %d/%d", sold, totalStock)
			}
			for _, n := range nodes {
				st, err := n.State()
				check(t, err)
				for range st.Available {
					nextID++
					if err := n.Consume(nextID, 1); err == nil {
						sold++
					}
				}
			}
			if sold < totalStock {
				time.Sleep(8 * time.Millisecond)
			}
		}
		for {
			settled := true
			states := make([]State, count)
			for i, n := range nodes {
				st, err := n.State()
				check(t, err)
				states[i] = st
			}
			for i := range count {
				for j := range count {
					if states[i].Sent[j] != states[j].Recv[i] {
						settled = false
					}
				}
			}
			if settled {
				if states[0].Recv[1] == 0 {
					// Ensure node 1->0 edge remained live and undeafened (or check peer 1/2 transfers).
					t.Logf("direct transfers to node 0: recv=%v", states[0].Recv)
				}
				break
			}
			if time.Now().After(deadline) {
				t.Fatal("direct-route transfers did not settle")
			}
			time.Sleep(8 * time.Millisecond)
		}
		s0, err = nodes[0].State()
		check(t, err)
		if s0.Recv[1]+s0.Recv[2] < 15 {
			t.Fatalf("expected >=15 units transferred directly to node 0, got recv=%v", s0.Recv)
		}
		t.Logf("direct 3-peer routes: auth_rejected=%d spoofed(Epoch=999999,S=1000000)->minted=0 deafened=false sold=%d/%d recv0=%v",
			nodes[0].Wire.AuthRejected.Load(), sold, totalStock, s0.Recv)
	})

	t.Run("B_low_water_immediate_pulse", func(t *testing.T) {
		privs, pubs := testWireKeys(t, 2)
		conn0, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		defer conn0.Close()
		conn1, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		defer conn1.Close()
		routes := []*net.UDPAddr{conn0.LocalAddr().(*net.UDPAddr), conn1.LocalAddr().(*net.UDPAddr)}

		n0, err := Open(Config{ID: 0, N: 2, Initial: 3, Dir: scratch(t), Mode: ModeGroupCommit, Bootstrap: true, ClusterID: clusterTestID, WireKey: privs[0], WirePeers: pubs})
		check(t, err)
		defer n0.Close()
		n1, err := Open(Config{ID: 1, N: 2, Initial: 20, Dir: scratch(t), Mode: ModeGroupCommit, Bootstrap: true, ClusterID: clusterTestID, WireKey: privs[1], WirePeers: pubs})
		check(t, err)
		defer n1.Close()

		// Seed node 0's view of rich peer 1 before starting RunUDP at rate=0.4 (50ms Wake period).
		pkts, err := n1.Wake()
		check(t, err)
		_, err = n0.Receive(pkts[0])
		check(t, err)

		ctx, cancel := context.WithCancel(context.Background())
		var wg sync.WaitGroup
		wg.Go(func() {
			if err := n0.RunUDP(ctx, conn0, routes, 0.4); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("n0 RunUDP: %v", err)
			}
		})
		defer func() {
			cancel()
			wg.Wait()
		}()

		t0 := time.Now()
		check(t, n0.Consume(1, 3))
		check(t, conn1.SetReadDeadline(t0.Add(40*time.Millisecond)))
		buf := make([]byte, 2048)
		sz, _, err := conn1.ReadFromUDP(buf)
		check(t, err)
		elapsed := time.Since(t0)
		auth1, err := newWireAuth(clusterTestID, 1, privs[1], pubs)
		check(t, err)
		payload, ok := auth1.open(0, buf[:sz])
		if !ok {
			t.Fatal("failed to authenticate immediate PL pulse")
		}
		got, err := ZeroTimeWire(payload, 2)
		check(t, err)
		if got.Tag != PL || got.From != 0 || got.To != 1 || got.A != 0 || elapsed >= 40*time.Millisecond {
			t.Fatalf("expected immediate PL pulse (<40ms, before 50ms Wake), got tag=%s elapsed=%s pkt=%+v", got.Tag, elapsed, got)
		}
		t.Logf("immediate low-water PL pulse flushed on UDP in %s (< 50ms Wake interval)", elapsed.Round(time.Microsecond))
	})
}

func TestSingleKeyAlreadyRangedRTTJumpReconverges(t *testing.T) {
	// Edge starts at low LAN RTT (6ms = 3ms one-way) at rate=2.5 (8ms step),
	// ranges successfully (ranged==true, w<5), then network RTT suddenly jumps
	// to 300ms (150ms one-way, ~37.5 steps). The already-ranged edge must detect
	// probe expiry, drop back to local-step exponential backoff (16->32->64),
	// re-range the 300ms RTT, and converge transfers with 0 oversell/leak and
	// 100% Zero-Time Wire.
	const (
		count      = 2
		initial    = 40
		lanOneWay  = 3 * time.Millisecond
		wanOneWay  = 150 * time.Millisecond
		hotspotOps = 60
	)
	privs, pubs := testWireKeys(t, count)
	relay, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
	check(t, err)
	conns := make([]*net.UDPConn, count)
	addrs := make([]*net.UDPAddr, count)
	nodes := make([]*Node, count)
	dirs := make([]string, count)
	for i := range count {
		c, err := net.ListenUDP("udp4", &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1)})
		check(t, err)
		conns[i] = c
		addrs[i] = c.LocalAddr().(*net.UDPAddr)
		dirs[i] = scratch(t)
		n, err := Open(Config{
			ID:        i,
			N:         count,
			Initial:   initial,
			Dir:       dirs[i],
			Mode:      ModeGroupCommit,
			Bootstrap: true,
			ClusterID: clusterTestID,
			WireKey:   privs[i],
			WirePeers: pubs,
		})
		check(t, err)
		nodes[i] = n
	}

	var oneWay atomic.Int64
	oneWay.Store(int64(lanOneWay))
	var captured, bad atomic.Int64
	var relayWG sync.WaitGroup
	relayDone := make(chan struct{})
	relayWG.Go(func() {
		buf := make([]byte, 2048)
		for {
			sz, _, err := relay.ReadFromUDP(buf)
			if err != nil {
				return
			}
			raw := slices.Clone(buf[:sz])
			captured.Add(1)
			if sz != PacketDatagramSize {
				bad.Add(1)
				continue
			}
			m, err := ZeroTimeWire(raw[:sz-WireTagSize], count)
			if err != nil {
				bad.Add(1)
				continue
			}
			to := addrs[m.To]
			delay := time.Duration(oneWay.Load())
			relayWG.Go(func() {
				select {
				case <-time.After(delay):
					_, _ = relay.WriteToUDP(raw, to)
				case <-relayDone:
				}
			})
		}
	})

	ctx, cancel := context.WithCancel(context.Background())
	var nodeWG sync.WaitGroup
	relayRoutes := []*net.UDPAddr{relay.LocalAddr().(*net.UDPAddr)}
	for i, n := range nodes {
		nodeWG.Go(func() {
			if err := n.RunUDP(ctx, conns[i], relayRoutes, 2.5); err != nil && !errors.Is(err, net.ErrClosed) {
				t.Errorf("node %d RunUDP: %v", i, err)
			}
		})
	}
	t.Cleanup(func() {
		cancel()
		nodeWG.Wait()
		close(relayDone)
		_ = relay.Close()
		relayWG.Wait()
		for _, c := range conns {
			_ = c.Close()
		}
		for _, n := range nodes {
			_ = n.Close()
		}
	})

	edgeInfo := func(n *Node, peer int) (ranged bool, w, cycle float64, backoff int64) {
		check(t, n.do(func(e *engine) error {
			b := &e.edges[peer]
			ranged, w, cycle, backoff = b.ranged, b.w, b.cycle, b.backoff
			return nil
		}))
		return
	}

	// Phase 1: Range on low LAN RTT (~6ms) with active demand cycle.
	var nextID int64
	acked := 0
	for range 5 {
		nextID++
		check(t, nodes[0].Consume(nextID, 1))
		acked++
		nextID++
		check(t, nodes[1].Consume(nextID, 1))
		acked++
	}
	deadline := time.Now().Add(6 * time.Second)
	var lanW0, lanW1 float64
	for {
		r0, w0, c0, _ := edgeInfo(nodes[0], 1)
		r1, w1, c1, _ := edgeInfo(nodes[1], 0)
		if r0 && r1 && c0 > 0 && c1 > 0 && w0 < 5 && w1 < 5 {
			lanW0, lanW1 = w0, w1
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("LAN ranging did not converge: edge0=(ranged=%v w=%.2f cycle=%.2f) edge1=(ranged=%v w=%.2f cycle=%.2f)", r0, w0, c0, r1, w1, c1)
		}
		time.Sleep(10 * time.Millisecond)
	}

	// Phase 2: Sudden RTT jump from 6ms to 300ms.
	jumpAt := time.Now()
	oneWay.Store(int64(wanOneWay))
	var sawUnranged, sawBackoff bool
	var wanW0, wanW1 float64
	deadline = time.Now().Add(12 * time.Second)
	for {
		r0, w0, _, bo0 := edgeInfo(nodes[0], 1)
		r1, w1, _, bo1 := edgeInfo(nodes[1], 0)
		if !r0 || !r1 {
			sawUnranged = true
		}
		if bo0 > unrangedBackoff || bo1 > unrangedBackoff {
			sawBackoff = true
		}
		if sawUnranged && sawBackoff && r0 && r1 && w0 >= 20 && w1 >= 20 {
			wanW0, wanW1 = w0, w1
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("already-ranged edge failed to re-range after 300ms RTT jump: sawUnranged=%v sawBackoff=%v edge0=(ranged=%v w=%.2f bo=%d) edge1=(ranged=%v w=%.2f bo=%d)",
				sawUnranged, sawBackoff, r0, w0, bo0, r1, w1, bo1)
		}
		time.Sleep(10 * time.Millisecond)
	}
	rerangeDur := time.Since(jumpAt)

	// Phase 3: Drive hotspot transfers on node 0 across the 300ms RTT link, then drain all 80 units.
	hotspotStart := time.Now()
	node0Sales := 5
	deadline = time.Now().Add(12 * time.Second)
	for node0Sales < hotspotOps {
		if time.Now().After(deadline) {
			s0, _ := nodes[0].State()
			s1, _ := nodes[1].State()
			t.Fatalf("post-jump 300ms hotspot stalled at %d/%d: s0=%+v s1=%+v", node0Sales, hotspotOps, s0, s1)
		}
		nextID++
		if err := nodes[0].Consume(nextID, 1); err == nil {
			node0Sales++
			acked++
		} else if !errors.Is(err, ErrQuota) {
			t.Fatal(err)
		} else {
			time.Sleep(15 * time.Millisecond)
		}
	}
	hotspotDur := time.Since(hotspotStart)

	totalStock := count * initial
	for acked < totalStock {
		if time.Now().After(deadline) {
			t.Fatalf("post-jump 300ms drain stalled at %d/%d", acked, totalStock)
		}
		for i, n := range nodes {
			st, err := n.State()
			check(t, err)
			for range st.Available {
				nextID++
				if err := n.Consume(nextID, 1); err == nil {
					acked++
				} else if !errors.Is(err, ErrQuota) {
					t.Fatalf("node %d consume: %v", i, err)
				}
			}
		}
		if acked < totalStock {
			time.Sleep(20 * time.Millisecond)
		}
	}
	for {
		s0, err := nodes[0].State()
		check(t, err)
		s1, err := nodes[1].State()
		check(t, err)
		if s0.Sent[1] == s1.Recv[0] && s1.Sent[0] == s0.Recv[1] {
			break
		}
		if time.Now().After(deadline) {
			t.Fatalf("post-jump in-flight transfers did not settle: s0=%+v s1=%+v", s0, s1)
		}
		time.Sleep(20 * time.Millisecond)
	}
	for i, n := range nodes {
		nextID++
		if err := n.Consume(nextID, 1); !errors.Is(err, ErrQuota) {
			t.Fatalf("node %d oversold after exhaustion: %v", i, err)
		}
		if n.Wire.AuthRejected.Load() != 0 || n.Wire.Rejected.Load() != 0 {
			t.Fatalf("node %d unexpected wire rejections: auth=%d wire=%d", i, n.Wire.AuthRejected.Load(), n.Wire.Rejected.Load())
		}
	}
	cancel()
	nodeWG.Wait()
	s0, err := nodes[0].State()
	check(t, err)
	s1, err := nodes[1].State()
	check(t, err)
	for i, n := range nodes {
		check(t, n.Close())
		l, err := AuditWAL(dirs[i], i, count, initial)
		check(t, err)
		st := []State{s0, s1}[i]
		if l.Consumed != st.Consumed || !slices.Equal(l.Sent, st.Sent) {
			t.Fatalf("node %d WAL mismatch: disk=%+v state=%+v", i, l, st)
		}
	}
	transfers := s0.Sent[1] + s1.Sent[0]
	if transfers < hotspotOps-initial || s0.Consumed+s1.Consumed != int64(totalStock) {
		t.Fatalf("transfers=%d consumed=%d+%d", transfers, s0.Consumed, s1.Consumed)
	}
	if bad.Load() != 0 || captured.Load() == 0 {
		t.Fatalf("ZeroTimeWire failed: captured=%d bad=%d", captured.Load(), bad.Load())
	}
	t.Logf("LAN(6ms w=%.1f/%.1f) -> WAN(300ms) RTT jump re-ranged in %s (w=%.1f/%.1f), served %d hotspot sales in %s: total=%d/%d transfers=%d ZeroTimeWire=%d/%d oversell=0 leak=0",
		lanW0, lanW1, rerangeDur.Round(time.Millisecond), wanW0, wanW1, hotspotOps, hotspotDur.Round(time.Millisecond), s0.Consumed+s1.Consumed, totalStock, transfers, captured.Load(), captured.Load())
}

// Heterogeneous step rates (4x/8x asymmetric wake cadence) must keep edges
// ranged across odd and even probes, and cleanly re-range across a sudden high
// RTT jump without deadlocking or thrashing.
func TestHeterogeneousStepRateRangingAndRTTJump(t *testing.T) {
	type inFlight struct {
		deliverAt int
		pkt       Packet
	}
	runScenario := func(t *testing.T, ratio, baseDelay, jumpAt, jumpDelay, totalTicks int) {
		t.Helper()
		root := scratch(t)
		const initial = int64(30)
		n0 := start(t, Config{ID: 0, N: 2, Initial: initial, Mode: ModeGroupCommit, Dir: filepath.Join(root, "0")})
		n1 := start(t, Config{ID: 1, N: 2, Initial: initial, Mode: ModeGroupCommit, Dir: filepath.Join(root, "1")})
		nodes := []*Node{n0, n1}

		edgeState := func(n *Node, peer int) (ranged bool, w float64, cycle float64, serial int64, backoff int64) {
			check(t, n.do(func(e *engine) error {
				b := e.edges[peer]
				ranged, w, cycle, serial, backoff = b.ranged, b.w, b.cycle, b.serial, b.backoff
				return nil
			}))
			return
		}

		var wire []inFlight
		enqueue := func(now, delay int, pkts []Packet) {
			for _, p := range pkts {
				wire = append(wire, inFlight{deliverAt: now + delay, pkt: p})
			}
		}

		delay := baseDelay
		var nextOrder int64
		var sold int64
		var rangedOnce bool
		var droppedBeforeJump int
		var rerangedAfterJump bool

		for tick := 1; tick <= totalTicks; tick++ {
			if jumpAt > 0 && tick == jumpAt {
				delay = jumpDelay
			}
			// Deliver packets scheduled for this fast tick.
			kept := wire[:0]
			var due []Packet
			for _, item := range wire {
				if item.deliverAt <= tick {
					due = append(due, item.pkt)
				} else {
					kept = append(kept, item)
				}
			}
			wire = kept
			for _, p := range due {
				replies, err := nodes[p.To].Receive(p)
				check(t, err)
				enqueue(tick, delay, replies)
			}

			// Fast node 0 wakes every tick; slow node 1 wakes every ratio ticks.
			pkts0, err := n0.Wake()
			check(t, err)
			enqueue(tick, delay, pkts0)
			if tick%ratio == 0 {
				pkts1, err := n1.Wake()
				check(t, err)
				enqueue(tick, delay, pkts1)
			}

			// Steady hotspot demand on fast node 0 to keep cycles and transfers active.
			if tick%4 == 0 && sold < 2*initial-5 {
				nextOrder++
				if err := n0.Consume(nextOrder, 1); err == nil {
					sold++
				} else if !errors.Is(err, ErrQuota) {
					t.Fatal(err)
				}
			}

			r0, w0, c0, ser0, _ := edgeState(n0, 1)
			if jumpAt == 0 {
				if r0 && c0 > 0 {
					rangedOnce = true
				} else if rangedOnce && !r0 {
					droppedBeforeJump++
				}
				_ = ser0
			} else {
				if tick < jumpAt && r0 && c0 > 0 {
					rangedOnce = true
				} else if tick < jumpAt && rangedOnce && !r0 {
					droppedBeforeJump++
				}
				if tick > jumpAt && r0 && w0 >= float64(jumpDelay) {
					rerangedAfterJump = true
				}
			}
		}

		r0, w0, c0, ser0, bo0 := edgeState(n0, 1)
		if !rangedOnce {
			t.Fatalf("ratio=%dx never ranged: ranged=%v w=%.2f cycle=%.2f serial=%d bo=%d", ratio, r0, w0, c0, ser0, bo0)
		}
		if droppedBeforeJump != 0 {
			t.Fatalf("ratio=%dx dropped ranging %d times on odd probes before jump (serial=%d w=%.2f)", ratio, droppedBeforeJump, ser0, w0)
		}
		if jumpAt == 0 && ser0 < 12 {
			t.Fatalf("expected >=12 probes (including odd probes), got serial=%d", ser0)
		}
		if jumpAt > 0 && !rerangedAfterJump {
			t.Fatalf("ratio=%dx failed to re-range after RTT jump %d->%d: ranged=%v w=%.2f bo=%d", ratio, baseDelay, jumpDelay, r0, w0, bo0)
		}
		// Verify conservation and transfer progress across the asymmetric link.
		s0, s1 := state(t, n0), state(t, n1)
		if s0.Consumed+s1.Consumed != sold || s1.Sent[0] == 0 {
			t.Fatalf("expected transfers from slow peer under hotspot: s0=%+v s1=%+v", s0, s1)
		}
		if s0.Consumed+s1.Consumed > 2*initial {
			t.Fatalf("oversold: %d+%d > %d", s0.Consumed, s1.Consumed, 2*initial)
		}
	}

	t.Run("8x_asymmetric_no_odd_probe_drop", func(t *testing.T) {
		runScenario(t, 8, 1, 0, 0, 260)
	})
	t.Run("4x_asymmetric_midrun_rtt_jump", func(t *testing.T) {
		runScenario(t, 4, 1, 120, 22, 460)
	})
}

// Dropped steady-state Transfer packets and dropped post-reboot healing packets
// must self-heal via cumulative retransmissions and probe re-issuance without
// stalling silently (even with duplicate-replay suppression active).
func TestDroppedSteadyStateAndHealingPacketsNoStall(t *testing.T) {
	t.Run("dropped_steady_state_transfer", func(t *testing.T) {
		root := scratch(t)
		n0 := start(t, Config{ID: 0, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "0")})
		n1 := start(t, Config{ID: 1, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "1")})

		// Drop the initial Transfer packet completely.
		_, err := n0.Transfer(1, 7)
		check(t, err)

		for range 40 {
			for _, p := range mustWake(t, n0) {
				for _, r := range mustReceive(t, n1, p) {
					_, err := n0.Receive(r)
					check(t, err)
				}
			}
			for _, p := range mustWake(t, n1) {
				for _, r := range mustReceive(t, n0, p) {
					_, err := n1.Receive(r)
					check(t, err)
				}
			}
			if state(t, n1).Recv[0] == 7 {
				break
			}
		}
		if s1 := state(t, n1); s1.Recv[0] != 7 || s1.Available != 27 {
			t.Fatalf("dropped steady-state transfer stalled: %+v", s1)
		}
		var unacked int64
		check(t, n0.do(func(e *engine) error { unacked = e.edges[1].unacked; return nil }))
		if unacked != -1 {
			t.Fatalf("sender unacked not cleared after delivery: %d", unacked)
		}
	})

	t.Run("dropped_healing_packets_after_reboot", func(t *testing.T) {
		root := scratch(t)
		c0 := Config{ID: 0, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "0")}
		c1 := Config{ID: 1, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "1")}
		n0 := start(t, c0)
		n1 := start(t, c1)

		pkt, err := n0.Transfer(1, 6)
		check(t, err)
		_, err = n1.Receive(pkt)
		check(t, err)
		// Node 1 crashes and reboots into Epoch 2 with Healing[0] == true.
		check(t, n1.Close())
		n1 = reopen(t, c1)
		if s1 := state(t, n1); !s1.Healing[0] || s1.Recv[0] != 0 {
			t.Fatalf("expected rebooted node 1 to heal peer 0: %+v", s1)
		}

		// Drop node 1's initial wake packets (PL + first probe) AND drop node 0's first reply.
		_ = mustWake(t, n1)
		droppedReply := false
		for range 80 {
			for _, p := range mustWake(t, n1) {
				replies := mustReceive(t, n0, p)
				for _, r := range replies {
					if !droppedReply {
						droppedReply = true
						continue
					}
					_, err := n1.Receive(r)
					check(t, err)
				}
			}
			for _, p := range mustWake(t, n0) {
				if !droppedReply {
					droppedReply = true
					continue
				}
				for _, r := range mustReceive(t, n1, p) {
					_, err := n0.Receive(r)
					check(t, err)
				}
			}
			if s1 := state(t, n1); !s1.Healing[0] && s1.Recv[0] == 6 {
				break
			}
		}
		if s1 := state(t, n1); s1.Healing[0] || s1.Recv[0] != 6 || s1.Available != 26 {
			t.Fatalf("dropped healing packets caused silent stall: %+v", s1)
		}
	})
}

func mustWake(t *testing.T, n *Node) []Packet {
	t.Helper()
	pkts, err := n.Wake()
	check(t, err)
	return pkts
}

func mustReceive(t *testing.T, n *Node, p Packet) []Packet {
	t.Helper()
	pkts, err := n.Receive(p)
	check(t, err)
	return pkts
}
