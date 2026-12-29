package field

import (
	"errors"
	"fmt"
	"net/http"
	"os"
	"path/filepath"
	"slices"
	"syscall"
	"testing"
	"time"
)

const woCluster = "writeoff-cluster"

func woConfig(id, n int, root string) Config {
	return Config{
		ID:        id,
		N:         n,
		Initial:   20,
		Mode:      ModeGroupCommit,
		ClusterID: woCluster,
		Dir:       filepath.Join(root, fmt.Sprint(id)),
	}
}

func TestFinalReissueSurvivorComplement(t *testing.T) {
	for _, tc := range []struct {
		name   string
		proofs int
		want   int64
	}{
		{"missing_receipt", 3, 81},
		{"full_complement", 4, 100},
	} {
		t.Run(tc.name, func(t *testing.T) {
			root := scratch(t)
			var nodes [5]*Node
			for i := range nodes {
				nodes[i] = start(t, woConfig(i, 5, root))
			}
			p, err := nodes[4].Transfer(3, 1)
			check(t, err)
			_, err = nodes[3].Receive(p)
			check(t, err)
			check(t, nodes[3].Consume(103, 21))
			z, err := nodes[4].Seal(7)
			check(t, err)
			if len(z.Sales) != 0 {
				t.Fatal("expected zero checkpoint")
			}
			check(t, nodes[4].Close())
			var proofs []FreezeProof
			for i := range 4 {
				fp, err := nodes[i].FreezeDeadPeer(4)
				check(t, err)
				proofs = append(proofs, fp)
			}
			plan := WriteOffPlan{
				ClusterID: woCluster, N: 5, Dead: 4, Recipient: 0, Generation: 7, Initial: 20,
				Checkpoint: 0, Amount: 20, Proofs: proofs[:tc.proofs], Final: true,
			}
			if _, err := PlanWriteOff(plan); !errors.Is(err, ErrContract) {
				t.Fatalf("reissue of 20 with %d proofs: %v", tc.proofs, err)
			}
			plan.Amount = 19
			if tc.proofs == 3 {
				if _, err := PlanWriteOff(plan); !errors.Is(err, ErrContract) {
					t.Fatalf("unproven reissue of 19: %v", err)
				}
				plan.Amount = 0
			}
			cut, err := PlanWriteOff(plan)
			check(t, err)
			if tc.proofs == 3 {
				bad := cut
				bad.Amount = 20
				if _, err := nodes[0].ApplyFencedWriteOff(bad); !errors.Is(err, ErrContract) {
					t.Fatalf("incomplete cut applied directly: %v", err)
				}
				bad.PriorFencedDead = []int{3}
				if _, err := nodes[0].ApplyFencedWriteOff(bad); !errors.Is(err, ErrContract) {
					t.Fatalf("live peer counted as previously written off: %v", err)
				}
			}
			for _, i := range cut.Survivors {
				book, err := nodes[i].ApplyFencedWriteOff(cut)
				check(t, err)
				if i == 0 && (book.Reissued != plan.Amount || book.ProvablyUnspent != plan.Amount) {
					t.Fatal("incorrect proven credit", book)
				}
			}
			for i := range 3 {
				check(t, nodes[i].Consume(100+int64(i), state(t, nodes[i]).Available))
			}
			var total int64
			for i, node := range nodes {
				check(t, node.Close())
				ledger, err := AuditWAL(woConfig(i, 5, root).Dir, i, 5, 20)
				check(t, err)
				total += ledger.Consumed
			}
			t.Logf("proofs=%d reissued=%d consumed=%d/100", tc.proofs, plan.Amount, total)
			if total != tc.want {
				t.Fatalf("consumed %d, want %d", total, tc.want)
			}
		})
	}
}

func TestFinalReissuePriorFencedPeer(t *testing.T) {
	root := scratch(t)
	var nodes [5]*Node
	for i := range nodes {
		nodes[i] = start(t, woConfig(i, 5, root))
	}
	p, err := nodes[3].Transfer(4, 1)
	check(t, err)
	_, err = nodes[4].Receive(p)
	check(t, err)
	for _, dead := range []int{4, 3} {
		plan := WriteOffPlan{
			ClusterID: woCluster, N: 5, Dead: dead, Recipient: 0, Generation: int64(5 - dead),
			Initial: 20, Final: true, Amount: 21,
		}
		_, err := nodes[dead].Seal(plan.Generation)
		check(t, err)
		check(t, nodes[dead].Close())
		for i := range dead {
			fp, err := nodes[i].FreezeDeadPeer(dead)
			check(t, err)
			plan.Proofs = append(plan.Proofs, fp)
		}
		if dead == 3 {
			plan.Amount = 20
			plan.PriorFencedDead = []int{4}
			if _, err := PlanWriteOff(plan); !errors.Is(err, ErrContract) {
				t.Fatalf("missing prior receipt accepted: %v", err)
			}
			plan.PriorFromDead = []int64{0, 0, 0, 0, 1}
			if _, err := PlanWriteOff(plan); !errors.Is(err, ErrContract) {
				t.Fatalf("prior receipt ignored: %v", err)
			}
			plan.Amount = 19
			check(t, nodes[0].Close())
			nodes[0] = reopen(t, woConfig(0, 5, root))
		}
		cut, err := PlanWriteOff(plan)
		check(t, err)
		for _, i := range cut.Survivors {
			_, err := nodes[i].ApplyFencedWriteOff(cut)
			check(t, err)
		}
	}
	if got := state(t, nodes[0]).Available; got != 60 {
		t.Fatalf("available after both cuts = %d, want 60", got)
	}
}

func TestPermanentDiskBurnContracts(t *testing.T) {
	bin := buildNode(t)
	for _, terminal := range []bool{false, true} {
		t.Run(fmt.Sprintf("A_fenced_final_%t", terminal), func(t *testing.T) {
			root := scratch(t)
			var cfg [3]Config
			var nodes [3]*Node
			for i := range nodes {
				cfg[i] = woConfig(i, 3, root)
				nodes[i] = start(t, cfg[i])
			}
			in, err := nodes[0].Transfer(2, 5)
			check(t, err)
			_, err = nodes[2].Receive(in)
			check(t, err)
			out, err := nodes[2].Transfer(1, 3)
			check(t, err)
			_, err = nodes[1].Receive(out)
			check(t, err)
			check(t, nodes[2].Consume(2001, 4))
			check(t, nodes[2].Consume(2002, 3))
			checkpoint := int64(4)
			amount := int64(0)
			if terminal {
				z, err := nodes[2].Seal(7)
				check(t, err)
				checkpoint = 0
				for _, s := range z.Sales {
					checkpoint += s.Delta
				}
				amount = 10
			}
			check(t, nodes[2].Close())
			p := newProxy(t, 3)
			p.change(func() { p.partition = true })
			c := cluster{t: t, bin: bin, root: root, initial: 20, p: p, nodes: make([]*child, 3), rates: []float64{1, 1, 1}, client: &http.Client{Timeout: 3 * time.Second}}
			t.Cleanup(func() {
				c.client.CloseIdleConnections()
				if c.nodes[2] != nil && c.nodes[2].cmd != nil {
					c.stop(2, syscall.SIGTERM)
				}
			})
			c.launch(2, false)
			if c.state(2).Consumed != 7 {
				t.Fatal("wrong disk")
			}
			c.stop(2, syscall.SIGKILL)
			check(t, os.RemoveAll(cfg[2].Dir))
			if _, err := os.Stat(cfg[2].Dir); !os.IsNotExist(err) {
				t.Fatal("burn failed")
			}
			if fresh, err := Open(cfg[2]); err == nil {
				fresh.Close()
				t.Fatal("missing disk recreated quota on restart")
			}
			// Phase 1: survivors must freeze the dead peer locally before any cut.
			premature := FenceTombstone{
				ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 7, Initial: 20,
				Checkpoint: checkpoint, Amount: amount, Survivors: []int{0, 1},
				ToDead: []int64{5, 0, 0}, FromDead: []int64{0, 3, 0}, Final: terminal,
			}
			if _, err := nodes[0].ApplyFencedWriteOff(premature); !errors.Is(err, ErrContract) {
				t.Fatal("cut accepted before local FreezeDeadPeer")
			}
			var proofs []FreezeProof
			for i := range 2 {
				fp, err := nodes[i].FreezeDeadPeer(2)
				check(t, err)
				l, err := AuditWAL(cfg[i].Dir, i, 3, 20)
				check(t, err)
				if !l.Frozen[2] || fp.Survivor != i || fp.ToDead != l.Sent[2] || fp.FromDead != l.Witness[2] {
					t.Fatal("freeze proof mismatch", fp, l.Frozen)
				}
				proofs = append(proofs, fp)
			}
			cut, err := PlanWriteOff(WriteOffPlan{
				ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 7, Initial: 20,
				Checkpoint: checkpoint, Amount: amount, Proofs: proofs, Final: terminal,
			})
			check(t, err)
			// One survivor is below strict majority (2*1 <= 3); duplicate survivor does not count twice.
			for _, badSurvivors := range [][]int{{0}, {0, 0}} {
				few := cut
				few.Survivors = badSurvivors
				if _, err := nodes[0].ApplyFencedWriteOff(few); !errors.Is(err, ErrContract) {
					t.Fatalf("sub-majority cut accepted: %v", badSurvivors)
				}
			}
			foreign := cut
			foreign.ClusterID = "other-cluster"
			if _, err := nodes[0].ApplyFencedWriteOff(foreign); !errors.Is(err, ErrContract) {
				t.Fatal("cross-cluster cut accepted")
			}
			if !terminal {
				bad := cut
				bad.Amount = 1
				if _, err := nodes[0].ApplyFencedWriteOff(bad); !errors.Is(err, ErrContract) {
					t.Fatal("unproven mint")
				}
			}
			var book Contract
			for _, i := range []int{1, 0} {
				a, err := nodes[i].ApplyFencedWriteOff(cut)
				check(t, err)
				if i == 0 {
					book = a
				} else if a.WrittenOff != 0 || a.Reissued != 0 || a.Checkpoint != 0 {
					t.Fatal("duplicate mass on non-recipient", a)
				}
				check(t, nodes[i].Close())
				nodes[i] = reopen(t, cfg[i])
				if _, err := nodes[i].ApplyFencedWriteOff(cut); err != ErrContract {
					t.Fatal("double issuance")
				}
				out.To = i
				out.Epoch = 99
				out.S = 19
				if _, err := nodes[i].Receive(out); err != ErrFenced || nodes[i].Admit(2) != ErrFenced {
					t.Fatal("zombie admitted")
				}
				if _, err := nodes[i].Transfer(2, 1); err != ErrFenced {
					t.Fatal("transfer to fenced ID")
				}
			}
			sold := int64(0)
			for i := range 2 {
				d := state(t, nodes[i]).Available
				check(t, nodes[i].Consume(500+int64(i), d))
				sold += d
				if nodes[i].Consume(600+int64(i), 1) != ErrQuota {
					t.Fatal("oversold")
				}
			}
			if book.MaxRemainingAtDead != 22 || book.Reissued != cut.Amount || book.Checkpoint+book.WrittenOff+sold != 60 || sold+7 > 60 || terminal && book.ProvablyUnspent != 15 || !terminal && book.UnobservedWindow != 18 {
				t.Fatal(book, sold)
			}
			t.Logf("SIGKILL + WAL removed, upper=%d checkpoint=%d proven=%d unknown=%d written_off=%d reissued=%d survivor_sales=%d mass=%d/60 oversell=0 rejected_zombie=true", book.MaxRemainingAtDead, book.Checkpoint, book.ProvablyUnspent, book.UnobservedWindow, book.WrittenOff, book.Reissued, sold, sold+book.Checkpoint+book.WrittenOff)
		})
	}
	t.Run("B_snapshot_zombie", func(t *testing.T) {
		root := scratch(t)
		var cfg [3]Config
		var nodes [3]*Node
		for i := range nodes {
			cfg[i] = woConfig(i, 3, root)
			nodes[i] = start(t, cfg[i])
		}
		out, err := nodes[2].Transfer(1, 3)
		check(t, err)
		_, err = nodes[1].Receive(out)
		check(t, err)
		check(t, nodes[2].Consume(201, 4))
		check(t, nodes[2].Close())
		snapshot, err := os.ReadFile(filepath.Join(cfg[2].Dir, "ledger.wal"))
		check(t, err)
		check(t, os.RemoveAll(cfg[2].Dir))
		var proofs []FreezeProof
		for _, i := range []int{1, 0} {
			fp, err := nodes[i].FreezeDeadPeer(2)
			check(t, err)
			proofs = append(proofs, fp)
		}
		cut, err := PlanWriteOff(WriteOffPlan{
			ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 9, Initial: 20,
			Checkpoint: 4, Amount: 8, Proofs: proofs, Compensable: true,
		})
		check(t, err)
		for _, i := range []int{1, 0} {
			_, err = nodes[i].ApplyCompensableReissue(cut)
			check(t, err)
		}
		if state(t, nodes[0]).Available != 20 {
			t.Fatal("contingent units entered ordinary pool")
		}
		check(t, nodes[0].ConsumeContingent(2, 301, 7))
		// A client retry after a lost reply must not book the sale twice.
		check(t, nodes[0].ConsumeContingent(2, 301, 7))
		if nodes[0].ConsumeContingent(2, 301, 1) != ErrOrder {
			t.Fatal("order reused with another quantity")
		}
		if nodes[0].ConsumeContingent(2, 302, 2) != ErrQuota {
			t.Fatal("exposure exceeded")
		}
		check(t, os.Mkdir(cfg[2].Dir, 0700))
		check(t, os.WriteFile(filepath.Join(cfg[2].Dir, "ledger.wal"), snapshot, 0600))
		zombie := reopen(t, cfg[2])
		check(t, zombie.Consume(202, 8))
		check(t, zombie.Consume(203, 3))
		z, err := zombie.Seal(9)
		check(t, err)
		if zombie.Consume(204, 1) != ErrFenced {
			t.Fatal("unsealed zombie")
		}
		check(t, nodes[0].Close())
		nodes[0] = reopen(t, cfg[0])
		badGen := z
		badGen.Generation++
		if _, err := nodes[0].ReconcileZombie(badGen); err != ErrContract {
			t.Fatal("wrong generation accepted")
		}
		book, err := nodes[0].ReconcileZombie(z)
		check(t, err)
		want := []CompensationContract{{202, 2}, {203, 3}}
		if book.ExposureBound != 8 || book.ZombieOverlap != 5 || book.ZombieOverlap > book.ExposureBound || !slices.Equal(book.Compensation, want) || book.FinalConsumed+book.Used-book.ZombieOverlap+book.WrittenOff != 17 {
			t.Fatal(book)
		}
		check(t, nodes[0].Close())
		// Tear the settlement batch (claims, settlement, commit trailer) mid-record:
		// the batch never committed, so replay drops all of it, never a prefix.
		path := filepath.Join(cfg[0].Dir, "ledger.wal")
		info, err := os.Stat(path)
		check(t, err)
		check(t, os.Truncate(path, info.Size()-2*frameSize+9))
		torn, err := AuditWAL(cfg[0].Dir, 0, 3, 20)
		check(t, err)
		if c := torn.Contracts[2]; c.Settled || len(c.Compensation) != 0 || c.Used != 7 {
			t.Fatal("torn settlement batch partially applied", c)
		}
		nodes[0] = reopen(t, cfg[0])
		check(t, nodes[0].ConsumeContingent(2, 301, 7))
		resumed, err := nodes[0].ReconcileZombie(z)
		check(t, err)
		if !slices.Equal(resumed.Compensation, want) {
			t.Fatal("torn claim replay", resumed)
		}
		check(t, nodes[0].Close())
		nodes[0] = reopen(t, cfg[0])
		if _, err := nodes[0].ReconcileZombie(z); err != ErrContract {
			t.Fatal("double compensation")
		}
		l, err := AuditWAL(cfg[0].Dir, 0, 3, 20)
		check(t, err)
		if !l.Contracts[2].Settled || !slices.Equal(l.Contracts[2].Compensation, want) || l.Orders[301] != -7 {
			t.Fatal(l)
		}
		t.Logf("upper=17 contingent=%d used=%d zombie_sales=%d overlap=%d <= exposure=%d CompensationContract(order,units)=%v net_mass=60/60 silent_corruption=0", book.Contingent, book.Used, book.FinalConsumed, book.ZombieOverlap, book.ExposureBound, book.Compensation)
	})
}

// In a 5-node cluster, node 4 dies and its provably unspent capacity is
// reissued to node 0 (4/5 majority). Then node 0 dies after selling those
// reissued units. The second cut (3/5 majority) carries PriorReissued and
// node 4's prior frozen edge without deadlocking on already-written-off node 4.
func TestCascadingWriteOffContingentRetry(t *testing.T) {
	const n = 5
	root := scratch(t)
	var cfg [n]Config
	var nodes [n]*Node
	for i := range nodes {
		cfg[i] = woConfig(i, n, root)
		nodes[i] = start(t, cfg[i])
	}
	in, err := nodes[0].Transfer(4, 5)
	check(t, err)
	_, err = nodes[4].Receive(in)
	check(t, err)
	check(t, nodes[4].Consume(2001, 4))
	z, err := nodes[4].Seal(1)
	check(t, err)
	check(t, nodes[4].Close())

	var proofs1 []FreezeProof
	for _, i := range []int{0, 1, 2, 3} {
		fp, err := nodes[i].FreezeDeadPeer(4)
		check(t, err)
		proofs1 = append(proofs1, fp)
	}
	cut1, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: n, Dead: 4, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: z.Sales[0].Delta, Amount: 10, Proofs: proofs1, Final: true,
	})
	check(t, err)
	for _, i := range []int{3, 2, 1, 0} {
		_, err := nodes[i].ApplyFencedWriteOff(cut1)
		check(t, err)
	}
	if a := state(t, nodes[0]).Available; a != 25 {
		t.Fatal("reissue not credited", a)
	}
	check(t, nodes[0].Consume(101, 20))
	check(t, nodes[0].Close())

	var proofs2 []FreezeProof
	for _, i := range []int{1, 2, 3} {
		fp, err := nodes[i].FreezeDeadPeer(0)
		check(t, err)
		proofs2 = append(proofs2, fp)
	}
	// Node 4 was already written off; its frozen edge witnessed 5 units from node 0.
	priorFrom := make([]int64, n)
	priorFrom[4] = 5
	if _, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: n, Dead: 0, Recipient: 1, Generation: 2, Initial: 20,
		Checkpoint: 20, Amount: 4, Proofs: proofs2, PriorFromDead: priorFrom, Compensable: true,
	}); !errors.Is(err, ErrContract) {
		t.Fatal("cut without PriorReissued accepted a checkpoint above the dead node's credit")
	}
	cut2, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: n, Dead: 0, Recipient: 1, Generation: 2, Initial: 20,
		PriorReissued: cut1.Amount, Checkpoint: 20, Amount: 4, Proofs: proofs2, PriorFromDead: priorFrom, Compensable: true,
	})
	check(t, err)
	var book Contract
	for _, i := range []int{3, 2, 1} {
		c, err := nodes[i].ApplyCompensableReissue(cut2)
		check(t, err)
		if i == 1 {
			book = c
		}
	}
	if book.MaxRemainingAtDead != 25 || book.Checkpoint != 20 || book.UnobservedWindow != 5 || book.Contingent != 4 {
		t.Fatal(book)
	}
	if _, err := nodes[1].ApplyCompensableReissue(cut2); !errors.Is(err, ErrContract) {
		t.Fatal("double issuance")
	}
	check(t, nodes[1].ConsumeContingent(0, 401, 3))
	check(t, nodes[1].ConsumeContingent(0, 401, 3))
	if !errors.Is(nodes[1].ConsumeContingent(4, 401, 3), ErrOrder) {
		t.Fatal("contingent retry accepted under wrong dead-node contract")
	}
	if !errors.Is(nodes[1].ConsumeContingent(99, 401, 3), ErrFenced) {
		t.Fatal("out-of-range dead index accepted")
	}
	check(t, nodes[1].Close())
	nodes[1] = reopen(t, cfg[1])
	check(t, nodes[1].ConsumeContingent(0, 401, 3))
	if nodes[1].ConsumeContingent(0, 402, 2) != ErrQuota {
		t.Fatal("contingent exposure exceeded")
	}
	check(t, nodes[1].ConsumeContingent(0, 402, 1))
	check(t, nodes[1].Close())
	l, err := AuditWAL(cfg[1].Dir, 1, n, 20)
	check(t, err)
	c := l.Contracts[0]
	if c.Used != 4 || l.Orders[401] != -3 || l.Orders[402] != -1 || len(l.Sales) != 0 || !slices.Equal(l.ContingentSales[0], []Sale{{401, 3}, {402, 1}}) || l.Contracts[4] == nil {
		t.Fatal("contingent retries booked twice or polluted Sales", c, l.Sales, l.ContingentSales)
	}
	t.Logf("cascade(N=5): dead4(4/5) upper=25 reissued=10 -> node0 sold=20; dead0(3/5) PriorReissued=10 upper=25 checkpoint=20 contingent=4 used=%d retries_booked_once=true", c.Used)
}

// Phase-1 FreezeDeadPeer must permanently block late in-flight UDP packets from
// the dead node (including across survivor restarts) so the cut's Witness never
// drifts after the survivor reports its frozen counter.
func TestFreezePreventsInFlightOversell(t *testing.T) {
	root := scratch(t)
	var cfg [3]Config
	var nodes [3]*Node
	for i := range nodes {
		cfg[i] = woConfig(i, 3, root)
		nodes[i] = start(t, cfg[i])
	}
	// Node 2 sends 5 units in flight to node 0, then disappears before delivery.
	inflight, err := nodes[2].Transfer(0, 5)
	check(t, err)
	check(t, nodes[2].Close())

	// Phase-2 cut must be rejected before local Phase-1 freeze.
	premature := FenceTombstone{
		ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 10, Survivors: []int{0, 1},
		ToDead: []int64{0, 0, 0}, FromDead: []int64{0, 0, 0}, Compensable: true,
	}
	if _, err := nodes[0].ApplyCompensableReissue(premature); !errors.Is(err, ErrContract) {
		t.Fatal("compensable cut accepted before FreezeDeadPeer")
	}

	// Survivors freeze node 2 before the late packet arrives.
	var proofs []FreezeProof
	for i := range 2 {
		fp, err := nodes[i].FreezeDeadPeer(2)
		check(t, err)
		if fp.ToDead != 0 || fp.FromDead != 0 {
			t.Fatalf("unexpected frozen edge on %d: %+v", i, fp)
		}
		proofs = append(proofs, fp)
	}
	cut, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 10, Proofs: proofs, Compensable: true,
	})
	check(t, err)
	// Late in-flight packet arrives after freeze: must be dropped and must not credit Witness/Available.
	if _, err := nodes[0].Receive(inflight); !errors.Is(err, ErrFenced) {
		t.Fatalf("late in-flight packet accepted after freeze: %v", err)
	}
	if s := state(t, nodes[0]); s.Witness[2] != 0 || s.Available != 20 || !s.Frozen[2] {
		t.Fatalf("freeze did not protect survivor state: %+v", s)
	}
	// Freeze must survive restart before Phase-2 cut is applied.
	check(t, nodes[0].Close())
	nodes[0] = reopen(t, cfg[0])
	if _, err := nodes[0].Receive(inflight); !errors.Is(err, ErrFenced) {
		t.Fatalf("late in-flight packet accepted after freeze+restart: %v", err)
	}
	if err := nodes[0].Admit(2); !errors.Is(err, ErrFenced) {
		t.Fatalf("frozen peer admitted after restart: %v", err)
	}
	if _, err := nodes[0].Transfer(2, 1); !errors.Is(err, ErrFenced) {
		t.Fatalf("transfer to frozen peer succeeded after restart: %v", err)
	}
	for i := range 2 {
		_, err := nodes[i].ApplyCompensableReissue(cut)
		check(t, err)
	}
}

// Contingent sales booked under another dead node's contract must never enter
// Ledger.Sales, so if the recipient later fails and is sealed, its ZombieReport
// reconciles cleanly against its own MaxRemainingAtDead.
func TestContingentSalesIsolatedOnCascadingFailure(t *testing.T) {
	const n = 5
	root := scratch(t)
	var cfg [n]Config
	var nodes [n]*Node
	for i := range nodes {
		cfg[i] = woConfig(i, n, root)
		nodes[i] = start(t, cfg[i])
	}
	check(t, nodes[4].Close())

	// Dead node 4 (4/5 majority): node 0 gets 8 contingent units.
	var proofs1 []FreezeProof
	for i := range 4 {
		fp, err := nodes[i].FreezeDeadPeer(4)
		check(t, err)
		proofs1 = append(proofs1, fp)
	}
	cut1, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: n, Dead: 4, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 8, Proofs: proofs1, Compensable: true,
	})
	check(t, err)
	for _, i := range []int{3, 2, 1, 0} {
		_, err := nodes[i].ApplyCompensableReissue(cut1)
		check(t, err)
	}
	// Node 0 sells 18 ordinary units AND 6 contingent units on behalf of dead node 4.
	check(t, nodes[0].Consume(501, 18))
	check(t, nodes[0].ConsumeContingent(4, 601, 6))
	z0, err := nodes[0].Seal(2)
	check(t, err)
	check(t, nodes[0].Close())

	if !slices.Equal(z0.Sales, []Sale{{501, 18}}) {
		t.Fatalf("Seal leaked contingent sales into ZombieReport.Sales: %+v", z0.Sales)
	}
	l0, err := AuditWAL(cfg[0].Dir, 0, n, 20)
	check(t, err)
	if !slices.Equal(l0.Sales, []Sale{{501, 18}}) || !slices.Equal(l0.ContingentSales[4], []Sale{{601, 6}}) {
		t.Fatalf("WAL sales isolation mismatch: Sales=%v ContingentSales=%v", l0.Sales, l0.ContingentSales)
	}

	// Now survivors {1, 2, 3} (3/5 majority) write off node 0 (MaxRemainingAtDead=20) and reconcile z0.
	var proofs2 []FreezeProof
	for _, i := range []int{1, 2, 3} {
		fp, err := nodes[i].FreezeDeadPeer(0)
		check(t, err)
		proofs2 = append(proofs2, fp)
	}
	cut2, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: n, Dead: 0, Recipient: 1, Generation: 2, Initial: 20,
		Checkpoint: 10, Amount: 4, Proofs: proofs2, Compensable: true,
	})
	check(t, err)
	for _, i := range []int{3, 2, 1} {
		_, err = nodes[i].ApplyCompensableReissue(cut2)
		check(t, err)
	}
	check(t, nodes[1].ConsumeContingent(0, 701, 3))
	book, err := nodes[1].ReconcileZombie(z0)
	check(t, err)
	if book.FinalConsumed != 18 || book.ZombieOverlap != 1 || !slices.Equal(book.Compensation, []CompensationContract{{501, 1}}) {
		t.Fatalf("unexpected cascading reconciliation: %+v", book)
	}
}

// Regression test for RT10: when a rebooted survivor (Epoch > 1, Healing[dead]==true)
// calls FreezeDeadPeer(dead), Healing[dead] must clear immediately rather than
// staying stuck true forever on the retired edge.
func TestFreezeClearsHealingOnRebootedSurvivor(t *testing.T) {
	root := scratch(t)
	var cfg [3]Config
	var nodes [3]*Node
	for i := range nodes {
		cfg[i] = woConfig(i, 3, root)
		nodes[i] = start(t, cfg[i])
	}
	in, err := nodes[2].Transfer(0, 4)
	check(t, err)
	_, err = nodes[0].Receive(in)
	check(t, err)
	// Node 0 reboots into epoch 2 while node 2 is permanently dead.
	check(t, nodes[2].Close())
	check(t, nodes[0].Close())
	nodes[0] = reopen(t, cfg[0])

	sBefore := state(t, nodes[0])
	if !sBefore.Healing[1] || !sBefore.Healing[2] {
		t.Fatalf("expected rebooted survivor to start healing peers 1 and 2, got %v", sBefore.Healing)
	}

	fp0, err := nodes[0].FreezeDeadPeer(2)
	check(t, err)
	fp1, err := nodes[1].FreezeDeadPeer(2)
	check(t, err)

	sAfter := state(t, nodes[0])
	if sAfter.Healing[2] {
		t.Fatalf("RT10: FreezeDeadPeer left Healing[2] stuck true: %+v", sAfter)
	}
	if !sAfter.Frozen[2] || !sAfter.Healing[1] {
		t.Fatalf("unexpected post-freeze state: frozen=%v healing=%v", sAfter.Frozen, sAfter.Healing)
	}

	// Reboot node 0 again before applying the cut: Healing[2] stays false.
	check(t, nodes[0].Close())
	nodes[0] = reopen(t, cfg[0])
	if sRe := state(t, nodes[0]); sRe.Healing[2] || !sRe.Frozen[2] {
		t.Fatalf("post-restart freeze state mismatch: frozen=%v healing=%v", sRe.Frozen, sRe.Healing)
	}

	cut, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 0, Proofs: []FreezeProof{fp0, fp1},
	})
	check(t, err)
	for _, i := range []int{0, 1} {
		_, err := nodes[i].ApplyFencedWriteOff(cut)
		check(t, err)
	}
	if sFinal := state(t, nodes[0]); sFinal.Healing[2] {
		t.Fatalf("Healing[2] became true after write-off: %+v", sFinal)
	}
}

// Strict majority quorum (2 * len(Survivors) > N) rejects minority write-offs
// and rejects padding Survivors with already-retired peers after cascading loss.
func TestMajorityWriteOffRejectsMinorityAndRetiredPadding(t *testing.T) {
	root := scratch(t)
	var cfg [3]Config
	var nodes [3]*Node
	for i := range nodes {
		cfg[i] = woConfig(i, 3, root)
		nodes[i] = start(t, cfg[i])
	}
	check(t, nodes[2].Close())

	fp0, err := nodes[0].FreezeDeadPeer(2)
	check(t, err)
	fp1, err := nodes[1].FreezeDeadPeer(2)
	check(t, err)

	// Minority plan (1/3) must be rejected by PlanWriteOff.
	if _, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 0, Proofs: []FreezeProof{fp0},
	}); !errors.Is(err, ErrContract) {
		t.Fatal("PlanWriteOff accepted minority 1/3 quorum")
	}

	// Recipient outside Survivors must be rejected.
	badRecip := FenceTombstone{
		ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Survivors: []int{1, 1}, ToDead: make([]int64, 3), FromDead: make([]int64, 3),
	}
	if _, err := nodes[1].ApplyFencedWriteOff(badRecip); !errors.Is(err, ErrContract) {
		t.Fatal("duplicate / non-member recipient cut accepted")
	}

	// Complete first majority cut (2/3) for node 2.
	cut1, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: 3, Dead: 2, Recipient: 0, Generation: 1, Initial: 20,
		Checkpoint: 0, Amount: 0, Proofs: []FreezeProof{fp0, fp1},
	})
	check(t, err)
	for _, i := range []int{0, 1} {
		_, err := nodes[i].ApplyFencedWriteOff(cut1)
		check(t, err)
	}

	// Now node 0 also dies: only node 1 survives (1/3 = minority).
	check(t, nodes[0].Close())
	fp1Dead0, err := nodes[1].FreezeDeadPeer(0)
	check(t, err)
	if _, err := PlanWriteOff(WriteOffPlan{
		ClusterID: woCluster, N: 3, Dead: 0, Recipient: 1, Generation: 2, Initial: 20,
		Checkpoint: 0, Amount: 0, Proofs: []FreezeProof{fp1Dead0},
	}); !errors.Is(err, ErrContract) {
		t.Fatal("cascading minority 1/3 cut accepted by PlanWriteOff")
	}
	// Attempting to pad Survivors with already-retired node 2 must be rejected on node 1.
	padded := FenceTombstone{
		ClusterID: woCluster, Dead: 0, Recipient: 1, Generation: 2, Initial: 20,
		Survivors: []int{1, 2}, ToDead: make([]int64, 3), FromDead: make([]int64, 3),
	}
	if _, err := nodes[1].ApplyFencedWriteOff(padded); !errors.Is(err, ErrContract) {
		t.Fatal("minority survivor padded quorum with already-retired node 2")
	}
}
