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
	// Three committed batches of (record, trailer) before the reopen, one after.
	if len(b) != 8*frameSize {
		t.Fatal("tail not truncated")
	}
	// A CRC error in the consume record, followed by its valid trailer, lies
	// inside an acknowledged batch: corruption, never a silent truncation.
	b[2*frameSize+9] ^= 1
	check(t, os.WriteFile(path, b, 0600))
	if bad, err := Open(c); err == nil {
		bad.Close()
		t.Fatal("corruption accepted")
	}
	if _, err := AuditWAL(c.Dir, 0, 2, 10); !errors.Is(err, errCorrupt) {
		t.Fatal("audit accepted committed CRC error", err)
	}
}

// A tail made of whole frames is still uncommitted without its trailer: a
// fully written but unacknowledged record, or sectors zeroed by the drive.
func TestWALAlignedUncommittedTail(t *testing.T) {
	tails := map[string][]byte{
		"record+zero": append(record{Kind: RecordConsume, A: 99, B: 5, C: 7}.appendTo(nil), make([]byte, frameSize)...),
		"zero x2":     make([]byte, 2*frameSize),
	}
	for name, tail := range tails {
		t.Run(name, func(t *testing.T) {
			c := Config{ID: 0, N: 2, Initial: 10, Dir: scratch(t), Mode: ModeGroupCommit}
			n := start(t, c)
			check(t, n.Consume(1, 2))
			check(t, n.Close())
			path := filepath.Join(c.Dir, "ledger.wal")
			f, err := os.OpenFile(path, os.O_APPEND|os.O_WRONLY, 0)
			check(t, err)
			_, err = f.Write(tail)
			check(t, err)
			check(t, f.Close())
			info, err := os.Stat(path)
			check(t, err)
			if info.Size()%frameSize != 0 {
				t.Fatal("tail not frame aligned")
			}
			l, err := AuditWAL(c.Dir, 0, 2, 10)
			check(t, err)
			if l.Orders[99] != 0 || l.Consumed != 2 {
				t.Fatal("uncommitted frame applied", l.Consumed)
			}
			n = reopen(t, c)
			info, err = os.Stat(path)
			check(t, err)
			// 4 committed frames, then the reopen's own epoch batch.
			if info.Size() != 6*frameSize {
				t.Fatal("aligned tail not truncated", info.Size())
			}
			if s := state(t, n); s.Consumed != 2 || s.Available != 8 {
				t.Fatal(s)
			}
			check(t, n.Consume(99, 1))
		})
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
	if strings.Join(names, ",") != "Tag,From,To,Epoch,Q,S,R,A,C,P,AQ,H,HintID,HintEpoch,HintQ,HintA,HintDemand" {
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
	// Each primitive gets a fresh file, so none inherits another's dirty state.
	dir := scratch(t)
	frame := make([]byte, frameSize)
	type primitive struct {
		name  string
		flush func(*os.File) error
	}
	t.Log("primitive              p50 ms   p99 ms  mean ms   (200 x append 76 B + flush)")
	for _, p := range []primitive{{"fsync(2)", plainFsync}, {"os.File.Sync", (*os.File).Sync}, {fullFsyncName, fullFsync}} {
		f, err := os.CreateTemp(dir, "barrier-")
		check(t, err)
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
		check(t, f.Close())
		slices.Sort(lat)
		t.Logf("%-20s %8.3f %8.3f %8.3f", p.name, float64(lat[99])/1e6, float64(lat[197])/1e6, float64(sum)/200/1e6)
	}

	modes := []struct {
		name    string
		mode    SyncMode
		barrier BarrierMode
		workers int
	}{
		{"PerOp fsync(2)", ModePerOpSync, SyncFsync, workers},
		{"Group fsync(2)", ModeGroupCommit, SyncFsync, workers},
		{"PerOp F_FULLFSYNC", ModePerOpSync, SyncFullFsync, workers},
		{"Group F_FULLFSYNC", ModeGroupCommit, SyncFullFsync, workers},
		{"Group F_FULLFSYNC", ModeGroupCommit, SyncFullFsync, 256},
	}
	t.Log("mode                 workers     ops/s   flushes  ops/flush    p50 ms    p99 ms   recovered  oversell")
	runs := make([]walRun, len(modes))
	for i, m := range modes {
		r := runWALMode(t, Config{ID: 0, N: 1, Initial: total, Dir: scratch(t), Mode: m.mode, Barrier: m.barrier}, m.workers, total)
		runs[i] = r
		t.Logf("%-20s %7d %9.1f %9d %10.2f %9.3f %9.3f %6d/%d        0", m.name, m.workers, r.opsPerSec, r.syncs, float64(total)/float64(r.syncs), r.p50, r.p99, r.recovered, total)
	}
	plain, plainGroup, full, group, wide := runs[0], runs[1], runs[2], runs[3], runs[4]
	t.Logf("Group F_FULLFSYNC vs PerOp F_FULLFSYNC: %.1fx ops/s, physical flushes %d -> %d (%.1fx fewer), p99 %.3f -> %.3f ms", group.opsPerSec/full.opsPerSec, full.syncs, group.syncs, float64(full.syncs)/float64(group.syncs), full.p99, group.p99)
	t.Logf("Group fsync(2) vs PerOp fsync(2): %.1fx ops/s, flushes %d -> %d", plainGroup.opsPerSec/plain.opsPerSec, plain.syncs, plainGroup.syncs)
	t.Logf("Group F_FULLFSYNC workers %d -> 256: %.1f -> %.1f ops/s, ops/flush %.2f -> %.2f", workers, group.opsPerSec, wide.opsPerSec, float64(total)/float64(group.syncs), float64(total)/float64(wide.syncs))
	if runtime.GOOS == "darwin" {
		t.Logf("darwin: PerOp fsync(2) vs PerOp F_FULLFSYNC %.1fx ops/s; fsync(2) only hands data to the drive, F_FULLFSYNC also flushes its volatile cache", plain.opsPerSec/full.opsPerSec)
	}
	for _, pair := range [][2]walRun{{full, group}, {plain, plainGroup}} {
		if pair[1].syncs >= pair[0].syncs {
			t.Fatal("group commit did not reduce physical flushes")
		}
	}
	if group.opsPerSec <= full.opsPerSec {
		t.Fatal("group commit did not raise throughput under F_FULLFSYNC")
	}
}

// Replaying an old packet with H=1 or A<0 and R<Sent must not emit replies
// after its first delivery; only a fresh (Epoch, Q) or new probe triggers replay.
func TestUDPReplayNoAmplification(t *testing.T) {
	root := scratch(t)
	n0 := start(t, Config{ID: 0, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "0")})
	n1 := start(t, Config{ID: 1, N: 2, Initial: 20, Mode: ModeGroupCommit, Dir: filepath.Join(root, "1")})

	_, err := n0.Transfer(1, 5)
	check(t, err)
	old := Packet{Tag: ST, From: 1, To: 0, Epoch: 1, Q: 1, P: 1, R: 0, A: -5, H: 1}
	first, err := n0.Receive(old)
	check(t, err)
	if len(first) != 1 {
		t.Fatalf("first delivery should trigger one reply, got %d", len(first))
	}
	for i := range 10 {
		out, err := n0.Receive(old)
		check(t, err)
		if len(out) != 0 {
			t.Fatalf("duplicate replay %d amplified into %d packets", i, len(out))
		}
	}
	// A fresh reboot packet (Epoch 2) still triggers replay and heals node 1.
	rebooted := Packet{Tag: ST, From: 1, To: 0, Epoch: 2, Q: 1, P: 2, R: 0, A: -5, H: 1}
	healed, err := n0.Receive(rebooted)
	check(t, err)
	if len(healed) != 1 || healed[0].S != 5 {
		t.Fatalf("fresh reboot packet failed to trigger healing replay: %+v", healed)
	}
	_, err = n1.Receive(healed[0])
	check(t, err)
	if s1 := state(t, n1); s1.Recv[0] != 5 {
		t.Fatalf("peer did not heal from replay: %+v", s1)
	}
}
