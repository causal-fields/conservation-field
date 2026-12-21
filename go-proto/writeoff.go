package field

import (
	"crypto/ed25519"
	"encoding/json"
	"errors"
	"math"
	"slices"
)

// A single inventory issuance is bound to one authority key. Its signed cut
// attests the frozen survivor edges (including gateways), the unique recipient,
// and the checkpoint. Final requires proof that sales stopped at Checkpoint.
// A mere signature on an earlier sales count never proves unspent capacity.
type FenceTombstone struct {
	Dead, Recipient                         int
	Generation, Initial, Checkpoint, Amount int64
	ToDead, FromDead                        []int64
	Final, Compensable                      bool
}
type Contract struct {
	Dead                                                                                int
	Generation, MaxRemainingAtDead, Checkpoint, ProvablyUnspent, UnobservedWindow       int64
	WrittenOff, Reissued, Contingent, Used, ExposureBound, ZombieOverlap, FinalConsumed int64
	Settled                                                                             bool
	Compensation                                                                        []CompensationContract
}
type CompensationContract struct{ OrderID, Units int64 }

var ErrContract = errors.New("invalid or already applied offline contract")

func (t FenceTombstone) SigningBytes() []byte {
	b, _ := json.Marshal(t)
	return append([]byte("inventory-cut-v1\x00"), b...)
}
func (t FenceTombstone) upper(n int) (int64, error) {
	if t.Generation < 1 || t.Dead < 0 || t.Dead >= n || t.Recipient < 0 || t.Recipient >= n || t.Recipient == t.Dead || t.Initial < 0 || len(t.ToDead) != n || len(t.FromDead) != n || t.ToDead[t.Dead] != 0 || t.FromDead[t.Dead] != 0 {
		return 0, ErrContract
	}
	upper := t.Initial
	for _, v := range t.ToDead {
		if v < 0 || v > math.MaxInt64-upper {
			return 0, ErrContract
		}
		upper += v
	}
	for _, v := range t.FromDead {
		if v < 0 || v > upper {
			return 0, ErrContract
		}
		upper -= v
	}
	if t.Checkpoint < 0 || t.Checkpoint > upper || t.Amount < 0 || t.Amount > upper-t.Checkpoint || t.Compensable && (t.Final || t.Amount == 0) || !t.Compensable && !t.Final && t.Amount != 0 {
		return 0, ErrContract
	}
	return upper, nil
}
func (l *Ledger) applyContract(r record) error {
	j := int(r.A)
	if j < 0 || j >= l.N || j == l.ID {
		return errCorrupt
	}
	c := l.Contracts[j]
	switch r.Kind {
	case RecordWriteOff:
		if c != nil || r.C != l.Witness[j] || r.B < 1 || r.D < r.E || r.E < 0 {
			return errCorrupt
		}
		c = &Contract{Dead: j, Generation: r.B, MaxRemainingAtDead: r.D, Checkpoint: r.E, Reissued: r.F, Contingent: r.G, ExposureBound: r.G}
		window := r.D - r.E
		if r.H == 1 {
			c.ProvablyUnspent = window
		} else {
			c.UnobservedWindow = window
		}
		if r.F < 0 || r.F > c.ProvablyUnspent || r.G < 0 || r.G > c.UnobservedWindow {
			return errCorrupt
		}
		c.WrittenOff = window - r.F
		l.Contracts[j] = c
	case RecordContingent:
		if c == nil || c.Settled || r.B <= 0 || l.Orders[r.B] != 0 || r.C <= 0 || r.C > c.Contingent-c.Used {
			return errCorrupt
		}
		c.Used += r.C
		l.Orders[r.B] = -r.C
	case RecordCompensate:
		if c == nil || c.Settled || r.C <= 0 {
			return errCorrupt
		}
		c.Compensation = append(c.Compensation, CompensationContract{r.B, r.C})
	case RecordSettlement:
		if c == nil || c.Settled || r.B < c.Checkpoint || r.B > c.MaxRemainingAtDead || r.C != max(0, c.Used-(c.MaxRemainingAtDead-r.B)) || r.C > c.ExposureBound {
			return errCorrupt
		}
		c.Settled = true
		c.FinalConsumed = r.B
		c.ZombieOverlap = r.C
		c.WrittenOff = c.MaxRemainingAtDead - r.B - c.Used + r.C
	default:
		return errCorrupt
	}
	return nil
}
func (n *Node) applyCut(t FenceTombstone, sig []byte, comp bool) (c Contract, err error) {
	err = n.do(func(e *engine) error {
		if len(e.authority) != ed25519.PublicKeySize || !ed25519.Verify(e.authority, t.SigningBytes(), sig) || comp != t.Compensable {
			return ErrContract
		}
		upper, err := t.upper(e.N)
		if err != nil {
			return err
		}
		j := t.Dead
		if e.ID == j || e.Sealed || e.Contracts[j] != nil || t.ToDead[e.ID] != e.Sent[j] || t.FromDead[e.ID] != e.Witness[j] {
			return ErrContract
		}
		// Every survivor retires the edge. Only the named recipient books the
		// checkpoint and the write-off, so summing all survivor ledgers is exact.
		r := record{Kind: RecordWriteOff, A: int64(j), B: t.Generation, C: e.Witness[j]}
		if e.ID == t.Recipient {
			r.D, r.E = upper, t.Checkpoint
			if t.Final {
				r.H = 1
			}
			if comp {
				r.G = t.Amount
			} else {
				r.F = t.Amount
			}
		}
		e.log(r)
		e.recv[j] = e.Witness[j]
		e.out = slices.DeleteFunc(e.out, func(p Packet) bool { return p.To == j })
		c = *e.Contracts[j]
		return nil
	})
	return
}
func (n *Node) ApplyFencedWriteOff(t FenceTombstone, sig []byte) (Contract, error) {
	return n.applyCut(t, sig, false)
}
func (n *Node) ApplyCompensableReissue(t FenceTombstone, sig []byte) (Contract, error) {
	return n.applyCut(t, sig, true)
}

// Gateways consult their durable local cut. Retirement is permanent even for a higher epoch.
func (n *Node) Admit(id int) error {
	return n.do(func(e *engine) error {
		if id < 0 || id >= e.N || e.Contracts[id] != nil || e.Sealed {
			return ErrFenced
		}
		return nil
	})
}
func (n *Node) ConsumeContingent(dead int, id, units int64) error {
	return n.do(func(e *engine) error {
		c := e.Contracts[dead]
		if c == nil || e.Sealed || c.Settled || len(c.Compensation) > 0 {
			return ErrFenced
		}
		if id <= 0 || units <= 0 || e.Orders[id] != 0 {
			return ErrOrder
		}
		if units > c.Contingent-c.Used {
			return ErrQuota
		}
		e.log(record{Kind: RecordContingent, A: int64(dead), B: id, C: units})
		return nil
	})
}

// The offline verifier authenticates a complete sealed sales prefix. The signer
// must include any independent receipts missing from a rolled-back snapshot.
type ZombieReport struct {
	Dead       int
	Generation int64
	Sales      []Sale
}

func (z ZombieReport) SigningBytes() []byte {
	b, _ := json.Marshal(z)
	return append([]byte("closed-sales-v1\x00"), b...)
}
func (n *Node) Seal(generation int64) (z ZombieReport, err error) {
	err = n.do(func(e *engine) error {
		if !e.Sealed {
			e.log(record{Kind: RecordSeal})
		}
		z = ZombieReport{e.ID, generation, slices.Clone(e.Sales)}
		return nil
	})
	return
}

// Assign original sales from the bottom, contingent sales from the top.
// Their intersection is max(0, sold - (upper - used)) <= used <= bound.
func (n *Node) ReconcileZombie(z ZombieReport, sig []byte) (result Contract, err error) {
	err = n.do(func(e *engine) error {
		c := e.Contracts[z.Dead]
		if c == nil || c.Contingent == 0 || z.Generation != c.Generation || len(e.authority) != ed25519.PublicKeySize || !ed25519.Verify(e.authority, z.SigningBytes(), sig) {
			return ErrContract
		}
		if c.Settled {
			return ErrContract
		}
		var sold int64
		seen := map[int64]bool{}
		var claims []CompensationContract
		for _, s := range z.Sales {
			if s.OrderID <= 0 || seen[s.OrderID] || s.Delta <= 0 || s.Delta > c.MaxRemainingAtDead-sold {
				return ErrContract
			}
			seen[s.OrderID] = true
			sold += s.Delta
			if d := min(s.Delta, sold-(c.MaxRemainingAtDead-c.Used)); d > 0 {
				claims = append(claims, CompensationContract{s.OrderID, d})
			}
		}
		overlap := max(0, sold-(c.MaxRemainingAtDead-c.Used))
		if sold < c.Checkpoint || overlap > c.ExposureBound {
			return ErrContract
		}
		// Torn batches can leave a verified prefix of claims. Resume that prefix once.
		if len(c.Compensation) > len(claims) || !slices.Equal(c.Compensation, claims[:len(c.Compensation)]) {
			return ErrContract
		}
		for _, p := range claims[len(c.Compensation):] {
			e.log(record{Kind: RecordCompensate, A: int64(z.Dead), B: p.OrderID, C: p.Units})
		}
		e.log(record{Kind: RecordSettlement, A: int64(z.Dead), B: sold, C: overlap})
		result = *c
		result.Compensation = slices.Clone(c.Compensation)
		return nil
	})
	return
}
