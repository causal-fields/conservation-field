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

func TestPermanentDiskBurnContracts(t *testing.T) {
	pub, priv, err := ed25519.GenerateKey(nil)
	check(t, err)
	bin := buildNode(t)
	for _, terminal := range []bool{false, true} {
		t.Run(fmt.Sprintf("A_fenced_final_%t", terminal), func(t *testing.T) {
			root := scratch(t)
			var cfg [3]Config
			var nodes [3]*Node
			for i := range nodes {
				cfg[i] = Config{ID: i, N: 3, Initial: 20, Mode: ModeGroupCommit, Authority: pub, Dir: filepath.Join(root, fmt.Sprint(i))}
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
			cut := FenceTombstone{Dead: 2, Recipient: 0, Generation: 7, Initial: 20, Checkpoint: 4, ToDead: make([]int64, 3), FromDead: make([]int64, 3), Final: terminal}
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
			sig := ed25519.Sign(priv, cut.SigningBytes())
			bad := cut
			bad.Amount++
			if _, err := nodes[0].ApplyFencedWriteOff(bad, sig); !errors.Is(err, ErrContract) {
				t.Fatal("tampered cut")
			}
			if !terminal {
				if _, err := nodes[0].ApplyFencedWriteOff(bad, ed25519.Sign(priv, bad.SigningBytes())); !errors.Is(err, ErrContract) {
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
			cfg[i] = Config{ID: i, N: 3, Initial: 20, Mode: ModeGroupCommit, Authority: pub, Dir: filepath.Join(root, fmt.Sprint(i))}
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
		cut := FenceTombstone{Dead: 2, Recipient: 0, Generation: 9, Initial: 20, Checkpoint: 4, Amount: 8, ToDead: []int64{0, 0, 0}, FromDead: []int64{0, 3, 0}, Compensable: true}
		sig := ed25519.Sign(priv, cut.SigningBytes())
		for _, i := range []int{1, 0} {
			_, err = nodes[i].ApplyCompensableReissue(cut, sig)
			check(t, err)
		}
		if state(t, nodes[0]).Available != 20 {
			t.Fatal("contingent units entered ordinary pool")
		}
		check(t, nodes[0].ConsumeContingent(2, 301, 7))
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
		signed := ed25519.Sign(priv, z.SigningBytes())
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
		// Simulate a cut after one claim and a partial second claim, before settlement.
		path := filepath.Join(cfg[0].Dir, "ledger.wal")
		info, err := os.Stat(path)
		check(t, err)
		check(t, os.Truncate(path, info.Size()-2*frameSize+9))
		nodes[0] = reopen(t, cfg[0])
		if nodes[0].ConsumeContingent(2, 302, 1) != ErrFenced {
			t.Fatal("changed exposure mid-settlement")
		}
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
