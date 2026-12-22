package field

import (
	"crypto/ed25519"
	"errors"
	"fmt"
	"log"
	"slices"
	"sync"
)

var (
	ErrQuota  = errors.New("insufficient local credit")
	ErrOrder  = errors.New("invalid or conflicting order")
	ErrFenced = errors.New("identity retired or quarantined")
	ErrClosed = errors.New("node closed")
)

type Config struct {
	ID, N     int
	Initial   int64
	Dir       string
	Mode      SyncMode
	Barrier   BarrierMode // zero value: F_FULLFSYNC on darwin, os.File.Sync elsewhere
	Authority ed25519.PublicKey
	Bootstrap bool // Explicit first issuance only. Restart fails closed on disk loss.
}
type State struct {
	ID                                                    int
	Initial, Epoch, Available, Consumed, Syncs, Coalesced int64
	Sent, Recv, Witness                                   []int64
	Sealed                                                bool
}
type engine struct {
	Ledger
	authority                                              ed25519.PublicKey
	recv                                                   []int64
	pending                                                []record
	out                                                    []Packet
	edges                                                  []edge
	hints                                                  []hint
	step, seq, requests, lastControl, lastPulse, coalesced int64
	cursor                                                 int
	pool                                                   float64
	syncs                                                  int64
}
type operation struct {
	run  func(*engine) error
	done chan error
}
type Node struct {
	queue        chan operation
	stop, closed chan struct{}
	once         sync.Once
	closeErr     error
}

// OpenWithSyncMode opens a node whose WAL flushes with the given barrier.
func OpenWithSyncMode(c Config, barrier BarrierMode) (*Node, error) {
	c.Barrier = barrier
	return Open(c)
}
func Open(c Config) (*Node, error) {
	if c.ID < 0 || c.ID >= c.N || c.N > 65535 || c.Initial < 0 || c.Dir == "" || (c.Mode != ModeGroupCommit && c.Mode != ModePerOpSync) || !c.Barrier.valid() {
		return nil, errors.New("invalid node config")
	}
	w, l, err := openWAL(c, newLedger(c.ID, c.N, c.Initial))
	if err != nil {
		return nil, err
	}
	e := &engine{Ledger: l, authority: slices.Clone(c.Authority), recv: make([]int64, c.N), edges: make([]edge, c.N), hints: make([]hint, c.N), cursor: c.ID, lastPulse: -1, syncs: w.syncs}
	for j := range e.edges {
		e.edges[j] = edge{seen: -1, lastProbe: -1, pulse: -1, unacked: -1, w: 1}
		if l.Contracts[j] != nil {
			e.recv[j] = l.Witness[j]
		}
	}
	n := &Node{queue: make(chan operation, 1024), stop: make(chan struct{}), closed: make(chan struct{})}
	go n.serve(w, e)
	return n, nil
}

// The node's private owner serializes reservations. No result (including a packet
// or duplicate-order success) escapes the batch until its entire WAL is synced.
func (n *Node) serve(w *wal, e *engine) {
	defer close(n.closed)
	defer func() { n.closeErr = w.file.Close() }()
	var fatal error
	for {
		var first operation
		select {
		case <-n.stop:
			return
		case first = <-n.queue:
		}
		size := 1
		if w.mode == ModeGroupCommit {
			size += min(255, len(n.queue))
		}
		batch := make([]operation, size)
		batch[0] = first
		for i := 1; i < size; i++ {
			batch[i] = <-n.queue
		}
		results := make([]error, size)
		if fatal == nil {
			for i, op := range batch {
				results[i] = op.run(e)
			}
			if err := w.commit(e.pending); err != nil {
				log.Print("ERROR WAL commit failed, node stopped serving")
				fatal = fmt.Errorf("WAL failed: %w", err)
			}
			e.pending = e.pending[:0]
			e.syncs = w.syncs
		}
		for i, op := range batch {
			if fatal != nil {
				results[i] = fatal
			}
			op.done <- results[i]
		}
	}
}
func (n *Node) do(run func(*engine) error) error {
	op := operation{run, make(chan error, 1)}
	select {
	case n.queue <- op:
	case <-n.closed:
		return ErrClosed
	}
	select {
	case err := <-op.done:
		return err
	case <-n.closed:
		return ErrClosed
	}
}
func (n *Node) Close() error { n.once.Do(func() { close(n.stop) }); <-n.closed; return n.closeErr }
func (e *engine) log(r record) {
	if err := e.apply(r); err != nil {
		panic(err)
	}
	e.pending = append(e.pending, r)
}
func (e *engine) available() int64 {
	a := e.Initial - e.Consumed
	for j, s := range e.Sent {
		a += e.recv[j] - s
	}
	for _, c := range e.Contracts {
		a += c.Reissued
	}
	return a
}
func (n *Node) State() (s State, err error) {
	err = n.do(func(e *engine) error {
		s = State{e.ID, e.Initial, e.Epoch, e.available(), e.Consumed, e.syncs, e.coalesced, slices.Clone(e.Sent), slices.Clone(e.recv), slices.Clone(e.Witness), e.Sealed}
		return nil
	})
	return
}
func (n *Node) Consume(id, delta int64) error {
	return n.do(func(e *engine) error {
		if e.Sealed {
			return ErrFenced
		}
		if id <= 0 || delta <= 0 {
			return ErrOrder
		}
		if old := e.Orders[id]; old != 0 {
			if old != delta {
				return ErrOrder
			}
			return nil
		}
		e.requests++
		defer e.afterRequest()
		if e.available() < delta {
			return ErrQuota
		}
		e.log(record{Kind: RecordConsume, A: id, B: delta, C: e.Consumed + delta})
		return nil
	})
}
func (e *engine) transfer(j int, d int64) error {
	if j < 0 || j >= e.N || j == e.ID || d <= 0 || e.available() < d {
		return ErrQuota
	}
	if e.Sealed || e.Contracts[j] != nil {
		return ErrFenced
	}
	e.log(record{Kind: RecordSent, A: int64(j), B: e.Sent[j] + d})
	return nil
}
func (n *Node) Transfer(j int, d int64) (Packet, error) {
	var p Packet
	err := n.do(func(e *engine) error {
		if err := e.transfer(j, d); err != nil {
			return err
		}
		p = e.packet(j, ST, false)
		return nil
	})
	if err != nil {
		return Packet{}, err
	}
	return p, nil
}
func (n *Node) packets(f func(*engine) error) ([]Packet, error) {
	var out []Packet
	err := n.do(func(e *engine) error {
		if e.Sealed {
			return ErrFenced
		}
		if err := f(e); err != nil {
			return err
		}
		out = e.out
		e.out = nil
		return nil
	})
	if err != nil {
		return nil, err
	}
	return out, nil
}
func (n *Node) Wake() ([]Packet, error) {
	return n.packets(func(e *engine) error { e.wake(); return nil })
}
func (n *Node) Receive(p Packet) ([]Packet, error) {
	return n.packets(func(e *engine) error {
		if !p.valid(e.N) || p.To != e.ID || p.R > e.Sent[p.From] {
			return ErrWire
		}
		if e.Contracts[p.From] != nil {
			return ErrFenced
		}
		e.receive(p)
		return nil
	})
}
