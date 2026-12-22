package field

import (
	"crypto/ed25519"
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

// woWitnesses is a 2-of-3 strict-majority witness set for offline artifacts.
type woWitnesses struct {
	pubs  []ed25519.PublicKey
	privs []ed25519.PrivateKey
}

func newWitnesses(t *testing.T) woWitnesses {
	var w woWitnesses
	for range 3 {
		pub, priv, err := ed25519.GenerateKey(nil)
		check(t, err)
		w.pubs, w.privs = append(w.pubs, pub), append(w.privs, priv)
	}
	return w
}
func (w woWitnesses) sign(msg []byte, signers ...int) []QuorumSig {
	if len(signers) == 0 {
		signers = []int{0, 2}
	}
	var out []QuorumSig
	for _, s := range signers {
		out = append(out, QuorumSig{uint32(s), ed25519.Sign(w.privs[s], msg)})
	}
	return out
}
func (w woWitnesses) config(id int, root string) Config {
	return Config{ID: id, N: 3, Initial: 20, Mode: ModeGroupCommit, ClusterID: woCluster, Witnesses: w.pubs, WitnessQuorum: Quorum{M: 2}, Dir: filepath.Join(root, fmt.Sprint(id))}
}

func TestPermanentDiskBurnContracts(t *testing.T) {
	w := newWitnesses(t)
	bin := buildNode(t)
	for _, terminal := range []bool{false, true} {
		t.Run(fmt.Sprintf("A_fenced_final_%t", terminal), func(t *testing.T) {
			root := scratch(t)
			var cfg [3]Config
			var nodes [3]*Node
			for i := range nodes {
				cfg[i] = w.config(i, root)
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
			cut := FenceTombstone{ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 7, Initial: 20, Checkpoint: 4, ToDead: make([]int64, 3), FromDead: make([]int64, 3), Final: terminal}
			if terminal {
				z, err := nodes[2].Seal(cut.Generation)
				check(t, err)
				cut.Checkpoint = 0
				for _, s := range z.Sales {
					cut.Checkpoint += s.Delta
				}
				cut.Amount = 10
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
			for i := range 2 {
				l, err := AuditWAL(cfg[i].Dir, i, 3, 20)
				check(t, err)
				cut.ToDead[i] = l.Sent[2]
				cut.FromDead[i] = l.Witness[2]
			}
			sig := w.sign(cut.SigningBytes())
			bad := cut
			bad.Amount++
			if _, err := nodes[0].ApplyFencedWriteOff(bad, sig); !errors.Is(err, ErrContract) {
				t.Fatal("tampered cut")
			}
			// One witness is below the 2-of-3 policy; a duplicate signer does not count twice.
			for _, few := range [][]QuorumSig{sig[:1], {sig[0], sig[0]}} {
				if _, err := nodes[0].ApplyFencedWriteOff(cut, few); !errors.Is(err, ErrContract) {
					t.Fatal("sub-quorum cut accepted")
				}
			}
			foreign := cut
			foreign.ClusterID = "other-cluster"
			if _, err := nodes[0].ApplyFencedWriteOff(foreign, w.sign(foreign.SigningBytes())); !errors.Is(err, ErrContract) {
				t.Fatal("cross-cluster cut accepted")
			}
			if !terminal {
				if _, err := nodes[0].ApplyFencedWriteOff(bad, w.sign(bad.SigningBytes())); !errors.Is(err, ErrContract) {
					t.Fatal("unproven mint")
				}
			}
			var book Contract
			for _, i := range []int{1, 0} {
				a, err := nodes[i].ApplyFencedWriteOff(cut, sig)
				check(t, err)
				if i == 0 {
					book = a
				} else if a.WrittenOff != 0 || a.Reissued != 0 || a.Checkpoint != 0 {
					t.Fatal("duplicate mass on non-recipient", a)
				}
				check(t, nodes[i].Close())
				nodes[i] = reopen(t, cfg[i])
				if _, err := nodes[i].ApplyFencedWriteOff(cut, sig); err != ErrContract {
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
			cfg[i] = w.config(i, root)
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
		cut := FenceTombstone{ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 9, Initial: 20, Checkpoint: 4, Amount: 8, ToDead: []int64{0, 0, 0}, FromDead: []int64{0, 3, 0}, Compensable: true}
		sig := w.sign(cut.SigningBytes())
		for _, i := range []int{1, 0} {
			_, err = nodes[i].ApplyCompensableReissue(cut, sig)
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
		signed := w.sign(z.SigningBytes(), 1, 2)
		if _, err := nodes[0].ReconcileZombie(z, sig); err != ErrContract {
			t.Fatal("unverified sales")
		}
		book, err := nodes[0].ReconcileZombie(z, signed)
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
		resumed, err := nodes[0].ReconcileZombie(z, signed)
		check(t, err)
		if !slices.Equal(resumed.Compensation, want) {
			t.Fatal("torn claim replay", resumed)
		}
		check(t, nodes[0].Close())
		nodes[0] = reopen(t, cfg[0])
		if _, err := nodes[0].ReconcileZombie(z, signed); err != ErrContract {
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

// Node 2 dies and its provably unspent capacity is reissued to node 0. Then
// node 0 dies after selling those reissued units. The second cut must carry
// PriorReissued, or the honest checkpoint exceeds the dead node's credit.
func TestCascadingWriteOffContingentRetry(t *testing.T) {
	w := newWitnesses(t)
	root := scratch(t)
	var cfg [3]Config
	var nodes [3]*Node
	for i := range nodes {
		cfg[i] = w.config(i, root)
		nodes[i] = start(t, cfg[i])
	}
	in, err := nodes[0].Transfer(2, 5)
	check(t, err)
	_, err = nodes[2].Receive(in)
	check(t, err)
	check(t, nodes[2].Consume(2001, 4))
	z, err := nodes[2].Seal(1)
	check(t, err)
	check(t, nodes[2].Close())
	edges := func(dead int, survivors ...int) (to, from []int64) {
		to, from = make([]int64, 3), make([]int64, 3)
		for _, i := range survivors {
			s := state(t, nodes[i])
			to[i], from[i] = s.Sent[dead], s.Witness[dead]
		}
		return
	}
	to, from := edges(2, 0, 1)
	cut1 := FenceTombstone{ClusterID: woCluster, Dead: 2, Recipient: 0, Generation: 1, Initial: 20, Checkpoint: z.Sales[0].Delta, Amount: 10, ToDead: to, FromDead: from, Final: true}
	for _, i := range []int{1, 0} {
		_, err := nodes[i].ApplyFencedWriteOff(cut1, w.sign(cut1.SigningBytes()))
		check(t, err)
	}
	if a := state(t, nodes[0]).Available; a != 25 {
		t.Fatal("reissue not credited", a)
	}
	check(t, nodes[0].Consume(101, 20))
	check(t, nodes[0].Close())

	to, from = edges(0, 1)
	// Node 2's frozen edge is gateway data: it witnessed node 0's 5 units.
	from[2] = 5
	cut2 := FenceTombstone{ClusterID: woCluster, Dead: 0, Recipient: 1, Generation: 2, Initial: 20, Checkpoint: 20, Amount: 4, ToDead: to, FromDead: from, Compensable: true}
	if _, err := nodes[1].ApplyCompensableReissue(cut2, w.sign(cut2.SigningBytes())); !errors.Is(err, ErrContract) {
		t.Fatal("cut without PriorReissued accepted a checkpoint above the dead node's credit")
	}
	cut2.PriorReissued = cut1.Amount
	book, err := nodes[1].ApplyCompensableReissue(cut2, w.sign(cut2.SigningBytes()))
	check(t, err)
	if book.MaxRemainingAtDead != 25 || book.Checkpoint != 20 || book.UnobservedWindow != 5 || book.Contingent != 4 {
		t.Fatal(book)
	}
	if _, err := nodes[1].ApplyCompensableReissue(cut2, w.sign(cut2.SigningBytes())); !errors.Is(err, ErrContract) {
		t.Fatal("double issuance")
	}
	check(t, nodes[1].ConsumeContingent(0, 401, 3))
	check(t, nodes[1].ConsumeContingent(0, 401, 3))
	if !errors.Is(nodes[1].ConsumeContingent(2, 401, 3), ErrOrder) {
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
	l, err := AuditWAL(cfg[1].Dir, 1, 3, 20)
	check(t, err)
	c := l.Contracts[0]
	if c.Used != 4 || l.Orders[401] != -3 || l.Orders[402] != -1 || !slices.Equal(l.Sales, []Sale{{401, 3}, {402, 1}}) || l.Contracts[2] == nil {
		t.Fatal("contingent retries booked twice", c, l.Sales)
	}
	t.Logf("cascade: dead2 upper=25 reissued=10 -> node0 sold=20 > Initial-out=15; cut(dead0) PriorReissued=0 rejected, PriorReissued=10 upper=25 checkpoint=20 contingent=4 used=%d retries_booked_once=true", c.Used)
}

// Every committed consume appends an Ed25519 receipt; after a restart the new
// epoch's genesis commits to the previous tip and totals, so a verifier that
// forgets the prior epoch (amnesia) rejects the chain.
func TestRuntimeReceiptChainAcrossRestart(t *testing.T) {
	kr, err := NewNodeKeyring("receipt-cluster", 2, 1)
	check(t, err)
	pub := kr.Public()
	c := Config{ID: 0, N: 2, Initial: 10, Mode: ModeGroupCommit, Dir: filepath.Join(scratch(t), "0"), ClusterID: kr.ClusterID, SignKey: kr.NodePrivateKey(0)}
	n := start(t, c)
	check(t, n.Consume(1, 3))
	check(t, n.Consume(2, 2))
	check(t, n.Consume(2, 2))
	chain1, carry1, err := n.Receipts()
	check(t, err)
	consumed, _, tip1, err := VerifyReceiptChainCarry(pub, 0, 1, carry1, chain1.Receipts)
	check(t, err)
	if carry1 != (EpochCarry{}) || len(chain1.Receipts) != 2 || consumed[0] != 5 || tip1 != chain1.Tip {
		t.Fatal("epoch 1 chain", len(chain1.Receipts), consumed)
	}
	check(t, n.Close())
	n = reopen(t, c)
	check(t, n.Consume(3, 1))
	chain2, carry2, err := n.Receipts()
	check(t, err)
	if carry2 != (EpochCarry{PrevTip: tip1, Consumed: 5}) || chain2.Epoch != 2 {
		t.Fatal("carry not bound to previous epoch", carry2)
	}
	consumed, _, _, err = VerifyReceiptChainCarry(pub, 0, 2, carry2, chain2.Receipts)
	check(t, err)
	if consumed[0] != 1 {
		t.Fatal(consumed)
	}
	mustReject(t, "amnesia", func() error {
		_, _, _, err := VerifyReceiptChainCarry(pub, 0, 2, EpochCarry{}, chain2.Receipts)
		return err
	}(), ErrChain)
	other := *pub
	other.ClusterID = "other-cluster"
	mustReject(t, "cross-cluster", func() error {
		_, _, _, err := VerifyReceiptChainCarry(&other, 0, 2, carry2, chain2.Receipts)
		return err
	}(), ErrCluster)
	t.Logf("runtime receipts: epoch1=%d epoch2=%d carry_consumed=%d amnesia=ErrChain cross_cluster=ErrCluster", len(chain1.Receipts), len(chain2.Receipts), carry2.Consumed)
}
