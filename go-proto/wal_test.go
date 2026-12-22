package field

import (
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"runtime"
	"slices"
	"strings"
	"sync"
	"testing"
	"time"
)

func check(t *testing.T, err error) {
	t.Helper()
	if err != nil {
		t.Fatal(err)
	}
}
func scratch(t *testing.T) string {
	t.Helper()
	root, err := os.Getwd()
	check(t, err)
	dir, err := os.MkdirTemp(root, ".field-test-")
	check(t, err)
	t.Cleanup(func() {
		if err := os.RemoveAll(dir); err != nil {
			t.Error(err)
		}
	})
	return dir
}
func start(t *testing.T, c Config) *Node {
	c.Bootstrap = true
	return reopen(t, c)
}
func reopen(t *testing.T, c Config) *Node {
	t.Helper()
	n, err := Open(c)
	check(t, err)
	t.Cleanup(func() {
		if err := n.Close(); err != nil {
			t.Error(err)
		}
	})
	return n
}
func state(t *testing.T, n *Node) State { t.Helper(); s, err := n.State(); check(t, err); return s }
func TestWALGroupCommitAndConcurrency(t *testing.T) {
	const workers = 64
	const total = 4096
	t.Logf("%s %s/%s | %d goroutines, %d real file.Sync-backed sales per mode, excluding startup epoch", runtime.Version(), runtime.GOOS, runtime.GOARCH, workers, total)
	t.Log("mode             ops/s   fsync   ops/sync    p50 ms    p95 ms    p99 ms     recovered    oversell")
	for mode, name := range []string{"PerOpSync", "GroupCommit"} {
		c := Config{ID: 0, N: 1, Initial: total, Dir: scratch(t), Mode: SyncMode(mode)}
		n := start(t, c)
		base := state(t, n).Syncs
		lat := make([]time.Duration, total)
		acks := make([]error, total)
		var wg, ready sync.WaitGroup
		gate := make(chan struct{})
		ready.Add(workers)
		for i := range workers {
			wg.Go(func() {
				ready.Done()
				<-gate
				for k := i; k < total; k += workers {
					before := time.Now()
					acks[k] = n.Consume(int64(k+1), 1)
					lat[k] = time.Since(before)
				}
			})
		}
		ready.Wait()
		begin := time.Now()
		close(gate)
		wg.Wait()
		elapsed := time.Since(begin)
		for _, err := range acks {
			check(t, err)
		}
		s := state(t, n)
		syncs := s.Syncs - base
		if s.Available != 0 || s.Consumed != total || syncs <= 0 || mode == 0 && syncs != total || mode == 1 && syncs >= total {
			t.Fatal(s)
		}
		for i := range workers {
			wg.Go(func() {
				if err := n.Consume(int64(total+1+i), 1); !errors.Is(err, ErrQuota) {
					t.Errorf("oversell: %v", err)
				}
			})
		}
		wg.Wait()
		check(t, n.Close())
		reopened := reopen(t, c)
		for k := range total {
			check(t, reopened.Consume(int64(k+1), 1))
		}
		if state(t, reopened).Consumed != total {
			t.Fatal("duplicate replay")
		}
		check(t, reopened.Close())
		l, err := AuditWAL(c.Dir, 0, 1, total)
		check(t, err)
		if len(l.Orders) != total || l.Epoch != 2 {
			t.Fatal("recovery")
		}
		for k := range total {
			if l.Orders[int64(k+1)] != 1 {
				t.Fatalf("missing ACK %d", k+1)
			}
		}
		slices.Sort(lat)
		pct := func(p int) float64 { return float64(lat[(len(lat)*p+99)/100-1]) / 1e6 }
		t.Logf("%-13s %9.1f %6d %10.2f %9.3f %9.3f %9.3f %7d/%d      0", name, total/elapsed.Seconds(), syncs, float64(total)/float64(syncs), pct(50), pct(95), pct(99), len(l.Orders), total)
	}
}
func TestTornTailAndCRC(t *testing.T) {
	c := Config{ID: 0, N: 2, Initial: 10, Dir: scratch(t), Mode: ModeGroupCommit}
	n := start(t, c)
	check(t, n.Consume(12, 3))
	_, err := n.Transfer(1, 4)
	check(t, err)
	check(t, n.Close())
	path := filepath.Join(c.Dir, "ledger.wal")
	f, err := os.OpenFile(path, os.O_APPEND|os.O_WRONLY, 0)
	check(t, err)
	_, err = f.Write(make([]byte, frameSize-1))
	check(t, err)
	check(t, f.Close())
	n = reopen(t, c)
	s := state(t, n)
	if s.Available != 3 || s.Sent[1] != 4 || s.Epoch != 2 || n.Consume(12, 4) != ErrOrder {
		t.Fatal(s)
	}
	check(t, n.Close())
	b, err := os.ReadFile(path)
	check(t, err)
	if len(b) != 4*frameSize {
		t.Fatal("tail not truncated")
	}
	b[frameSize+9] ^= 1
	check(t, os.WriteFile(path, b, 0600))
	if bad, err := Open(c); err == nil {
		bad.Close()
		t.Fatal("corruption accepted")
	}
}
func TestWireAndCausalCuts(t *testing.T) {
	typ := reflect.TypeFor[Packet]()
	var names []string
	for f := range typ.Fields() {
		names = append(names, f.Name)
		if f.Name != "Tag" && f.Type.Kind() != reflect.Int && f.Type.Kind() != reflect.Int64 {
			t.Fatal(f)
		}
	}
	if strings.Join(names, ",") != "Tag,From,To,Epoch,Q,S,R,A,C,P,AQ,HintID,HintEpoch,HintQ,HintA,HintDemand" {
		t.Fatal(names)
	}
	p := Packet{Tag: ST, From: 1, To: 0, Epoch: 1, Q: 1, A: -3}
	data, err := p.MarshalBinary()
	check(t, err)
	for _, bad := range [][]byte{append(slices.Clone(data), 0), data[1:], append([]byte("ms"), data[2:]...)} {
		if _, err := ZeroTimeWire(bad, 2); err == nil {
			t.Fatal("accepted noncanonical packet")
		}
	}
	for _, stock := range []int64{-1, 0} {
		t.Run(fmt.Sprint(stock), func(t *testing.T) {
			n := start(t, Config{ID: 0, N: 2, Initial: 1, Dir: scratch(t), Mode: ModeGroupCommit})
			var q int64
			for k := range 20 {
				out, err := n.Wake()
				check(t, err)
				for _, v := range out {
					if v.P == 0 {
						continue
					}
					q++
					_, err = n.Receive(Packet{Tag: ST, From: 1, To: 0, Epoch: 1, Q: q, A: stock, C: int64(k + 1), AQ: v.P})
					check(t, err)
				}
			}
			s := state(t, n)
			if stock < 0 && s.Sent[1] != 0 || stock == 0 && (s.Sent[1] != 1 || s.Coalesced != 1) {
				t.Fatal(s)
			}
		})
	}
}

type walRun struct {
	opsPerSec, p50, p99 float64
	syncs               int64
	recovered           int
}

// runWALMode drives total concurrent single-unit sales through one node and
// then proves every ACK survives a reopen and an offline audit.
func runWALMode(t *testing.T, c Config, workers, total int) walRun {
	t.Helper()
	n := start(t, c)
	base := state(t, n).Syncs
	lat := make([]time.Duration, total)
	acks := make([]error, total)
	var wg, ready sync.WaitGroup
	gate := make(chan struct{})
	ready.Add(workers)
	for i := range workers {
		wg.Go(func() {
			ready.Done()
			<-gate
			for k := i; k < total; k += workers {
				before := time.Now()
				acks[k] = n.Consume(int64(k+1), 1)
				lat[k] = time.Since(before)
			}
		})
	}
	ready.Wait()
	begin := time.Now()
	close(gate)
	wg.Wait()
	elapsed := time.Since(begin)
	for _, err := range acks {
		check(t, err)
	}
	s := state(t, n)
	syncs := s.Syncs - base
	if s.Available != 0 || s.Consumed != int64(total) || syncs <= 0 || c.Mode == ModePerOpSync && syncs != int64(total) || c.Mode == ModeGroupCommit && syncs >= int64(total) {
		t.Fatal(s)
	}
	for i := range workers {
		wg.Go(func() {
			if err := n.Consume(int64(total+1+i), 1); !errors.Is(err, ErrQuota) {
				t.Errorf("oversell: %v", err)
			}
		})
	}
	wg.Wait()
	check(t, n.Close())
	reopened := reopen(t, c)
	if s := state(t, reopened); s.Consumed != int64(total) || s.Available != 0 || s.Epoch != 2 {
		t.Fatal("recovery", s)
	}
	check(t, reopened.Close())
	l, err := AuditWAL(c.Dir, 0, 1, int64(total))
	check(t, err)
	for k := range total {
		if l.Orders[int64(k+1)] != 1 {
			t.Fatalf("missing ACK %d", k+1)
		}
	}
	if len(l.Orders) != total || l.Consumed != int64(total) {
		t.Fatal("audit", len(l.Orders), l.Consumed)
	}
	slices.Sort(lat)
	pct := func(p int) float64 { return float64(lat[(len(lat)*p+99)/100-1]) / 1e6 }
	return walRun{float64(total) / elapsed.Seconds(), pct(50), pct(99), syncs, len(l.Orders)}
}

func TestWALGroupCommitFullFsync(t *testing.T) {
	const workers = 64
	const total = 2048
	t.Logf("%s %s/%s | %d goroutines, %d sales per mode, real APFS file in %s", runtime.Version(), runtime.GOOS, runtime.GOARCH, workers, total, filepath.Base(scratch(t)))

	// Raw flush latency of each primitive: append one 76-byte frame, then flush.
	f, err := os.CreateTemp(scratch(t), "barrier-")
	check(t, err)
	defer f.Close()
	frame := make([]byte, frameSize)
	type primitive struct {
		name  string
		flush func(*os.File) error
	}
	t.Log("primitive              p50 ms   p99 ms  mean ms   (200 x append 76 B + flush)")
	for _, p := range []primitive{{"fsync(2)", plainFsync}, {"os.File.Sync", (*os.File).Sync}, {fullFsyncName, fullFsync}} {
		lat := make([]time.Duration, 200)
		var sum time.Duration
		for i := range lat {
			_, err := f.Write(frame)
			check(t, err)
			before := time.Now()
			check(t, p.flush(f))
			lat[i] = time.Since(before)
			sum += lat[i]
		}
		slices.Sort(lat)
		t.Logf("%-20s %8.3f %8.3f %8.3f", p.name, float64(lat[99])/1e6, float64(lat[197])/1e6, float64(sum)/200/1e6)
	}

	modes := []struct {
		name    string
		mode    SyncMode
		barrier BarrierMode
	}{
		{"PerOp fsync(2)", ModePerOpSync, SyncFsync},
		{"PerOp F_FULLFSYNC", ModePerOpSync, SyncFullFsync},
		{"Group F_FULLFSYNC", ModeGroupCommit, SyncFullFsync},
	}
	t.Log("mode                    ops/s   flushes  ops/flush    p50 ms    p99 ms   recovered  oversell")
	runs := make([]walRun, len(modes))
	for i, m := range modes {
		r := runWALMode(t, Config{ID: 0, N: 1, Initial: total, Dir: scratch(t), Mode: m.mode, Barrier: m.barrier}, workers, total)
		runs[i] = r
		t.Logf("%-20s %9.1f %9d %10.2f %9.3f %9.3f %6d/%d        0", m.name, r.opsPerSec, r.syncs, float64(total)/float64(r.syncs), r.p50, r.p99, r.recovered, total)
	}
	full, group := runs[1], runs[2]
	t.Logf("Group F_FULLFSYNC vs PerOp F_FULLFSYNC: %.1fx ops/s, physical flushes %d -> %d (%.1fx fewer), p99 %.3f -> %.3f ms", group.opsPerSec/full.opsPerSec, full.syncs, group.syncs, float64(full.syncs)/float64(group.syncs), full.p99, group.p99)
	t.Logf("PerOp fsync(2) vs PerOp F_FULLFSYNC: %.1fx ops/s (fsync(2) does not flush the drive cache on macOS)", runs[0].opsPerSec/full.opsPerSec)
	if group.opsPerSec <= full.opsPerSec || group.syncs >= full.syncs {
		t.Fatal("group commit did not reduce physical flushes")
	}
}
