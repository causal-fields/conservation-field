package field

import (
	"bufio"
	"bytes"
	"encoding/binary"
	"encoding/json"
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
	"syscall"
	"testing"
	"time"
)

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
		m, err := ZeroTimeWire(raw, len(p.addresses))
		canonical, _ := m.MarshalBinary()
		p.change(func() {
			p.stats.Captured++
			i := p.stats.Captured
			if err != nil || len(raw) != 110 || !bytes.Equal(raw, canonical) {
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
	cmd := exec.Command(c.bin, "-id", fmt.Sprint(i), "-n", fmt.Sprint(len(c.nodes)), "-initial", fmt.Sprint(c.initial), "-dir", dir, "-rate", fmt.Sprint(c.rates[i]), "-routes", c.p.s.LocalAddr().String())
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
		case RecordEpoch:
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
