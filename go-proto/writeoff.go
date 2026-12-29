package field

import (
	"errors"
	"math"
	"slices"
)

// FenceTombstone is the Phase-2 write-off cut built from Phase-1 FreezeProofs
// collected from a strict majority of cluster members (2 * len(Survivors) > N).
// Each participant retires its edge to Dead. Only Recipient books the cut.
// Callers must supply one externally linearized decision for the same loss.
// Freeze proofs alone do not bind the recipient or amount.
//
// Final requires external confirmation that Dead stopped consuming at
// Checkpoint. Ordinary reissue also requires every surviving peer's proof.
// Compensable credit stays separate until reconciliation with a ZombieReport.
type FenceTombstone struct {
	ClusterID                                              string
	Dead, Recipient                                        int
	Generation, Initial, PriorReissued, Checkpoint, Amount int64
	Survivors, PriorFencedDead                             []int
	ToDead, FromDead                                       []int64
	Final, Compensable                                     bool
}

// FreezeProof is a survivor's durable Phase-1 freeze attestation for a dead
// peer: once recorded in WAL, the survivor rejects all further transfers to
// and packets from Dead so ToDead and FromDead cannot drift.
type FreezeProof struct {
	Survivor int
	Dead     int
	ToDead   int64
	FromDead int64
}

// WriteOffPlan gathers live proofs and prior frozen counters. For ordinary
// reissue, list previously written-off peers in PriorFencedDead and supply
// their attested PriorFromDead totals, including zeros. Omitted PriorToDead
// contributes no credit. The caller must verify historical counters.
type WriteOffPlan struct {
	ClusterID                                              string
	N, Dead, Recipient                                     int
	Generation, Initial, PriorReissued, Checkpoint, Amount int64
	Proofs                                                 []FreezeProof
	PriorFencedDead                                        []int
	PriorToDead, PriorFromDead                             []int64
	Final, Compensable                                     bool
}

type Contract struct {
	Dead                                                                                int
	Generation, MaxRemainingAtDead, Checkpoint, ProvablyUnspent, UnobservedWindow       int64
	WrittenOff, Reissued, Contingent, Used, ExposureBound, ZombieOverlap, FinalConsumed int64
	Settled                                                                             bool
	Compensation                                                                        []CompensationContract
	orders                                                                              map[int64]int64
}
type CompensationContract struct{ OrderID, Units int64 }

var ErrContract = errors.New("invalid or already applied offline contract")

// PlanWriteOff validates Phase-1 FreezeProofs from a strict majority of live
// cluster members and returns the corresponding Phase-2 FenceTombstone.
func PlanWriteOff(p WriteOffPlan) (FenceTombstone, error) {
	if p.N <= 0 || p.Dead < 0 || p.Dead >= p.N || p.Recipient < 0 || p.Recipient >= p.N || p.Recipient == p.Dead {
		return FenceTombstone{}, ErrContract
	}
	toDead := make([]int64, p.N)
	fromDead := make([]int64, p.N)
	if len(p.PriorToDead) > 0 {
		if len(p.PriorToDead) != p.N {
			return FenceTombstone{}, ErrContract
		}
		copy(toDead, p.PriorToDead)
	}
	if len(p.PriorFromDead) > 0 || len(p.PriorFencedDead) > 0 {
		if len(p.PriorFromDead) != p.N {
			return FenceTombstone{}, ErrContract
		}
		copy(fromDead, p.PriorFromDead)
	}
	seen := make([]bool, p.N)
	survivors := make([]int, 0, len(p.Proofs))
	for _, fp := range p.Proofs {
		if fp.Dead != p.Dead || fp.Survivor < 0 || fp.Survivor >= p.N || fp.Survivor == p.Dead || seen[fp.Survivor] || fp.ToDead < 0 || fp.FromDead < 0 {
			return FenceTombstone{}, ErrContract
		}
		seen[fp.Survivor] = true
		survivors = append(survivors, fp.Survivor)
		toDead[fp.Survivor] = fp.ToDead
		fromDead[fp.Survivor] = fp.FromDead
	}
	slices.Sort(survivors)
	t := FenceTombstone{
		ClusterID:       p.ClusterID,
		Dead:            p.Dead,
		Recipient:       p.Recipient,
		Generation:      p.Generation,
		Initial:         p.Initial,
		PriorReissued:   p.PriorReissued,
		Checkpoint:      p.Checkpoint,
		Amount:          p.Amount,
		Survivors:       survivors,
		PriorFencedDead: slices.Clone(p.PriorFencedDead),
		ToDead:          toDead,
		FromDead:        fromDead,
		Final:           p.Final,
		Compensable:     p.Compensable,
	}
	if _, err := t.upper(p.N); err != nil {
		return FenceTombstone{}, err
	}
	return t, nil
}

func (t FenceTombstone) complete(n int) bool {
	return len(t.Survivors)+len(t.PriorFencedDead) == n-1
}

func (t FenceTombstone) upper(n int) (int64, error) {
	if n <= 0 || t.Generation < 1 || t.Dead < 0 || t.Dead >= n || t.Recipient < 0 || t.Recipient >= n || t.Recipient == t.Dead || t.Initial < 0 || t.PriorReissued < 0 || t.PriorReissued > math.MaxInt64-t.Initial || len(t.ToDead) != n || len(t.FromDead) != n || t.ToDead[t.Dead] != 0 || t.FromDead[t.Dead] != 0 {
		return 0, ErrContract
	}
	seen := make([]bool, n)
	seen[t.Dead] = true
	for _, s := range t.Survivors {
		if s < 0 || s >= n || seen[s] {
			return 0, ErrContract
		}
		seen[s] = true
	}
	if 2*len(t.Survivors) <= n || !seen[t.Recipient] {
		return 0, ErrContract
	}
	for _, d := range t.PriorFencedDead {
		if d < 0 || d >= n || seen[d] {
			return 0, ErrContract
		}
		seen[d] = true
	}
	// A missing peer may already have consumed a transfer from Dead.
	if t.Amount > 0 && !t.Compensable && !t.complete(n) {
		return 0, ErrContract
	}
	// The dead node's credit also includes units earlier cuts reissued to it.
	upper := t.Initial + t.PriorReissued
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
		if !l.Frozen[j] || c != nil || r.C != l.Witness[j] || r.B < 1 || r.D < r.E || r.E < 0 {
			return errCorrupt
		}
		c = &Contract{Dead: j, Generation: r.B, MaxRemainingAtDead: r.D, Checkpoint: r.E, Reissued: r.F, Contingent: r.G, ExposureBound: r.G, orders: map[int64]int64{}}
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
		c.orders[r.B] = r.C
		l.Orders[r.B] = -r.C
		l.ContingentSales[j] = append(l.ContingentSales[j], Sale{r.B, r.C})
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

// FreezeDeadPeer performs Phase 1 of the two-phase write-off cut: durably
// records RecordFreezeDead in the local WAL so no further Transfer/Receive or
// late UDP packets for dead can mutate Sent/Witness, clears any pending
// healing flag on the dead edge, and returns this survivor's frozen counters.
func (n *Node) FreezeDeadPeer(dead int) (proof FreezeProof, err error) {
	err = n.do(func(e *engine) error {
		if dead < 0 || dead >= e.N || dead == e.ID || e.Sealed {
			return ErrContract
		}
		if !e.Frozen[dead] {
			e.log(record{Kind: RecordFreezeDead, A: int64(dead)})
			e.recv[dead] = e.Witness[dead]
			e.out = slices.DeleteFunc(e.out, func(p Packet) bool { return p.To == dead })
		}
		e.edges[dead].healing = false
		proof = FreezeProof{
			Survivor: e.ID,
			Dead:     dead,
			ToDead:   e.Sent[dead],
			FromDead: e.Witness[dead],
		}
		return nil
	})
	return
}

func (n *Node) applyCut(t FenceTombstone, comp bool) (c Contract, err error) {
	err = n.do(func(e *engine) error {
		if comp != t.Compensable || t.ClusterID != e.cluster {
			return ErrContract
		}
		upper, err := t.upper(e.N)
		if err != nil {
			return err
		}
		j := t.Dead
		if e.ID == j || e.Sealed || !e.Frozen[j] || e.Contracts[j] != nil || t.ToDead[e.ID] != e.Sent[j] || t.FromDead[e.ID] != e.Witness[j] {
			return ErrContract
		}
		if !slices.Contains(t.Survivors, e.ID) {
			return ErrContract
		}
		for _, s := range t.Survivors {
			if e.retired(s) {
				return ErrContract
			}
		}
		// A local freeze alone does not establish a previous write-off.
		for _, d := range t.PriorFencedDead {
			if e.Contracts[d] == nil {
				return ErrContract
			}
		}
		r := record{Kind: RecordWriteOff, A: int64(j), B: t.Generation, C: e.Witness[j]}
		if e.ID == t.Recipient {
			r.D, r.E = upper, t.Checkpoint
			if t.Final && t.complete(e.N) {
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
		e.edges[j].healing = false
		e.out = slices.DeleteFunc(e.out, func(p Packet) bool { return p.To == j })
		c = *e.Contracts[j]
		return nil
	})
	return
}
func (n *Node) ApplyFencedWriteOff(t FenceTombstone) (Contract, error) {
	return n.applyCut(t, false)
}
func (n *Node) ApplyCompensableReissue(t FenceTombstone) (Contract, error) {
	return n.applyCut(t, true)
}

// Gateways consult their durable local cut. Retirement is permanent even for a higher epoch.
func (n *Node) Admit(id int) error {
	return n.do(func(e *engine) error {
		if id < 0 || id >= e.N || e.Frozen[id] || e.Contracts[id] != nil || e.Sealed {
			return ErrFenced
		}
		return nil
	})
}
func (n *Node) ConsumeContingent(dead int, id, units int64) error {
	return n.do(func(e *engine) error {
		if dead < 0 || dead >= e.N {
			return ErrFenced
		}
		c := e.Contracts[dead]
		// A retry of a committed contingent sale on this dead-node contract
		// succeeds without booking it twice.
		if c != nil && id > 0 && units > 0 && c.orders[id] == units {
			return nil
		}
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

// ZombieReport captures a sealed node's ordinary sales prefix for reconciling
// a compensable cut after a previously fenced or snapshot-restored node returns.
type ZombieReport struct {
	ClusterID  string
	Dead       int
	Generation int64
	Sales      []Sale
}

func (n *Node) Seal(generation int64) (z ZombieReport, err error) {
	err = n.do(func(e *engine) error {
		if !e.Sealed {
			e.log(record{Kind: RecordSeal})
		}
		z = ZombieReport{e.cluster, e.ID, generation, slices.Clone(e.Sales)}
		return nil
	})
	return
}

// Assign original sales from the bottom, contingent sales from the top.
// Their intersection is max(0, sold - (upper - used)) <= used <= bound.
func (n *Node) ReconcileZombie(z ZombieReport) (result Contract, err error) {
	err = n.do(func(e *engine) error {
		c := e.Contracts[z.Dead]
		if c == nil || c.Contingent == 0 || z.ClusterID != e.cluster || z.Generation != c.Generation || c.Settled {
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
