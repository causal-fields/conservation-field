package field

import (
	"bufio"
	"bytes"
	"context"
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"log"
	"math"
	"net"
	"os"
	"path/filepath"
	"slices"
	"sync"
	"sync/atomic"
	"time"
)

// Multi-key fabric: many SKUs share one zero-time UDP control plane and one
// group-commit WAL. Every wire counter is a cumulative integer on a
// (From, To, KeyID) edge; frames carry no timestamps, clocks or rates.
const (
	MKMaxDatagram = 1200
	mkHeaderSize  = 2 + 1 + 2 + 2 + 8 + 8 + 2
	mkDeltaSize   = 4 * 6
	MKMaxDeltas   = (MKMaxDatagram - mkHeaderSize) / mkDeltaSize
	mkVersion     = 1
	mkRefresh     = 8  // ticks between anti-entropy retransmissions
	mkKeepalive   = 40 // idle ticks before a control plane emits a liveness frame
)

var ErrMKWire = errors.New("invalid multi-key zero-time frame")

// KeyDelta is the causal cut of one key on one directed edge.
// Sent: cumulative units From has sent To. Recv: cumulative units From has
// received from To. Ack: From's view of To's Recv (lets To stop echoing).
// Avail and Dem are From's current available stock and unmet demand.
type KeyDelta struct {
	KeyID           uint32
	Sent, Recv, Ack uint32
	Avail           int32
	Dem             uint32
}

type MultiKeyFrame struct {
	From, To uint16
	Epoch, Q uint64 // logical incarnation and frame sequence, not time
	Deltas   []KeyDelta
}

func (f MultiKeyFrame) MarshalBinary() ([]byte, error) {
	if len(f.Deltas) > MKMaxDeltas || f.From == f.To || f.Epoch == 0 || f.Q == 0 {
		return nil, ErrMKWire
	}
	b := make([]byte, 0, mkHeaderSize+len(f.Deltas)*mkDeltaSize)
	b = append(b, 'M', 'K', mkVersion)
	b = binary.BigEndian.AppendUint16(b, f.From)
	b = binary.BigEndian.AppendUint16(b, f.To)
	b = binary.BigEndian.AppendUint64(b, f.Epoch)
	b = binary.BigEndian.AppendUint64(b, f.Q)
	b = binary.BigEndian.AppendUint16(b, uint16(len(f.Deltas)))
	for i, d := range f.Deltas {
		if i > 0 && d.KeyID <= f.Deltas[i-1].KeyID || d.Avail < 0 {
			return nil, ErrMKWire
		}
		for _, v := range [...]uint32{d.KeyID, d.Sent, d.Recv, d.Ack, uint32(d.Avail), d.Dem} {
			b = binary.BigEndian.AppendUint32(b, v)
		}
	}
	return b, nil
}

// ValidateMultiKeyZeroTimeFrame accepts only the exact canonical encoding:
// fixed header, integer tuples, strictly ascending keys, no trailing bytes,
// at most MKMaxDatagram bytes. There is no field that could carry a clock.
func ValidateMultiKeyZeroTimeFrame(b []byte, n, keys int) (MultiKeyFrame, error) {
	if len(b) < mkHeaderSize || len(b) > MKMaxDatagram || b[0] != 'M' || b[1] != 'K' || b[2] != mkVersion {
		return MultiKeyFrame{}, ErrMKWire
	}
	f := MultiKeyFrame{From: binary.BigEndian.Uint16(b[3:]), To: binary.BigEndian.Uint16(b[5:]), Epoch: binary.BigEndian.Uint64(b[7:]), Q: binary.BigEndian.Uint64(b[15:])}
	count := int(binary.BigEndian.Uint16(b[23:]))
	if len(b) != mkHeaderSize+count*mkDeltaSize || int(f.From) >= n || int(f.To) >= n {
		return MultiKeyFrame{}, ErrMKWire
	}
	f.Deltas = make([]KeyDelta, count)
	for i := range f.Deltas {
		p := b[mkHeaderSize+i*mkDeltaSize:]
		d := KeyDelta{binary.BigEndian.Uint32(p), binary.BigEndian.Uint32(p[4:]), binary.BigEndian.Uint32(p[8:]), binary.BigEndian.Uint32(p[12:]), int32(binary.BigEndian.Uint32(p[16:])), binary.BigEndian.Uint32(p[20:])}
		if int64(d.KeyID) >= int64(keys) {
			return MultiKeyFrame{}, ErrMKWire
		}
		f.Deltas[i] = d
	}
	if canonical, err := f.MarshalBinary(); err != nil || !bytes.Equal(canonical, b) {
		return MultiKeyFrame{}, ErrMKWire
	}
	return f, nil
}

// Leg is one component of an atomic bundle. In Sent/Recv WAL records Qty is
// the cumulative edge counter instead.
type Leg struct {
	Key uint32
	Qty int64
}
type GroupOrder struct {
	ID   int64
	Legs []Leg
}

type MKConfig struct {
	ID, N, Keys  int
	Initial      []int64
	Dir          string
	Mode         SyncMode
	Barrier      BarrierMode
	Bootstrap    bool
	PerKeyPlanes bool // baseline: Keys independent control planes (one KeyDelta per datagram, per-key keepalives)
	Yield        bool // coupled coalescence: locally stranded units migrate to lower-ID demanders
}

// MKLedger is the durable state. Every counter only grows:
// avail[k] = initial + returned + sum(recv) - sum(sent) - consumed.
type MKLedger struct {
	ID, N, Keys        int
	Initial            []int64
	Epoch              int64
	Consumed, Returned []int64
	Sent, Recv         [][]int64 // [peer][key]
	Orders             map[int64][]Leg
	Released           map[int64]bool
}

func newMKLedger(c MKConfig) MKLedger {
	l := MKLedger{ID: c.ID, N: c.N, Keys: c.Keys, Initial: slices.Clone(c.Initial), Consumed: make([]int64, c.Keys), Returned: make([]int64, c.Keys), Sent: make([][]int64, c.N), Recv: make([][]int64, c.N), Orders: map[int64][]Leg{}, Released: map[int64]bool{}}
	for j := range c.N {
		l.Sent[j] = make([]int64, c.Keys)
		l.Recv[j] = make([]int64, c.Keys)
	}
	return l
}
func (l *MKLedger) Avail(k uint32) int64 {
	a := l.Initial[k] + l.Returned[k] - l.Consumed[k]
	for j := range l.N {
		a += l.Recv[j][k] - l.Sent[j][k]
	}
	return a
}

const (
	mkRecEpoch byte = iota + 1
	mkRecConsume
	mkRecRelease
	mkRecSent
	mkRecRecv
)

type mkRecord struct {
	Kind byte
	A    int64
	Legs []Leg
}

const mkPayloadMin = 1 + 8 + 4

func (r mkRecord) appendTo(buf []byte) []byte {
	start := len(buf)
	buf = binary.LittleEndian.AppendUint32(buf, uint32(mkPayloadMin+12*len(r.Legs)))
	buf = append(buf, r.Kind)
	buf = binary.LittleEndian.AppendUint64(buf, uint64(r.A))
	buf = binary.LittleEndian.AppendUint32(buf, uint32(len(r.Legs)))
	for _, g := range r.Legs {
		buf = binary.LittleEndian.AppendUint32(buf, g.Key)
		buf = binary.LittleEndian.AppendUint64(buf, uint64(g.Qty))
	}
	return binary.LittleEndian.AppendUint32(buf, crc32.ChecksumIEEE(buf[start:]))
}

func validLegs(legs []Leg, keys int) bool {
	if len(legs) == 0 {
		return false
	}
	for i, g := range legs {
		if int64(g.Key) >= int64(keys) || g.Qty <= 0 || i > 0 && g.Key <= legs[i-1].Key {
			return false
		}
	}
	return true
}

func (l *MKLedger) apply(r mkRecord) error {
	switch r.Kind {
	case mkRecEpoch:
		if r.A != l.Epoch+1 || len(r.Legs) != 3 || r.Legs[0].Qty != int64(l.ID)+1 || r.Legs[1].Qty != int64(l.N) || r.Legs[2].Qty != int64(l.Keys) {
			return errCorrupt
		}
		l.Epoch = r.A
	case mkRecConsume: // one record per atomic bundle
		if r.A <= 0 || l.Orders[r.A] != nil || !validLegs(r.Legs, l.Keys) {
			return errCorrupt
		}
		for _, g := range r.Legs {
			if l.Avail(g.Key) < g.Qty {
				return errCorrupt
			}
		}
		for _, g := range r.Legs {
			l.Consumed[g.Key] += g.Qty
		}
		l.Orders[r.A] = slices.Clone(r.Legs)
	case mkRecRelease: // dual-monotone refund: Returned only grows
		legs := l.Orders[r.A]
		if legs == nil || l.Released[r.A] || len(r.Legs) != 0 {
			return errCorrupt
		}
		for _, g := range legs {
			l.Returned[g.Key] += g.Qty
		}
		l.Released[r.A] = true
	case mkRecSent, mkRecRecv:
		j := int(r.A)
		if j < 0 || j >= l.N || j == l.ID || !validLegs(r.Legs, l.Keys) {
			return errCorrupt
		}
		row := l.Sent[j]
		if r.Kind == mkRecRecv {
			row = l.Recv[j]
		}
		for _, g := range r.Legs {
			if g.Qty <= row[g.Key] || r.Kind == mkRecSent && l.Avail(g.Key) < g.Qty-row[g.Key] {
				return errCorrupt
			}
		}
		for _, g := range r.Legs {
			row[g.Key] = g.Qty
		}
	default:
		return errCorrupt
	}
	return nil
}

func replayMK(f *os.File, l MKLedger, repair bool) (MKLedger, error) {
	br := bufio.NewReaderSize(f, 1<<16)
	var offset int64
	torn := func() (MKLedger, error) {
		if !repair {
			return l, io.ErrUnexpectedEOF
		}
		if err := f.Truncate(offset); err != nil {
			return l, err
		}
		return l, fullFsync(f)
	}
	for {
		var hdr [4]byte
		_, err := io.ReadFull(br, hdr[:])
		if err == io.EOF {
			return l, nil
		}
		if err == io.ErrUnexpectedEOF {
			return torn()
		}
		if err != nil {
			return l, err
		}
		size := int(binary.LittleEndian.Uint32(hdr[:]))
		if size < mkPayloadMin || size > 1<<20 || (size-mkPayloadMin)%12 != 0 {
			return l, fmt.Errorf("multi-key WAL length at %d", offset)
		}
		body := make([]byte, size+4)
		if _, err = io.ReadFull(br, body); err == io.ErrUnexpectedEOF || err == io.EOF {
			return torn()
		} else if err != nil {
			return l, err
		}
		if crc32.Update(crc32.ChecksumIEEE(hdr[:]), crc32.IEEETable, body[:size]) != binary.LittleEndian.Uint32(body[size:]) {
			return l, fmt.Errorf("multi-key WAL CRC at %d", offset)
		}
		r := mkRecord{Kind: body[0], A: int64(binary.LittleEndian.Uint64(body[1:]))}
		count := int(binary.LittleEndian.Uint32(body[9:]))
		if size != mkPayloadMin+12*count {
			return l, fmt.Errorf("multi-key WAL legs at %d", offset)
		}
		for i := range count {
			p := body[mkPayloadMin+12*i:]
			r.Legs = append(r.Legs, Leg{binary.LittleEndian.Uint32(p), int64(binary.LittleEndian.Uint64(p[4:]))})
		}
		if err = l.apply(r); err != nil {
			return l, fmt.Errorf("multi-key WAL offset %d: %w", offset, err)
		}
		offset += int64(4 + size + 4)
	}
}

func (c MKConfig) valid() bool {
	if c.ID < 0 || c.ID >= c.N || c.N > 65535 || c.Keys < 1 || c.Keys > 1<<24 || len(c.Initial) != c.Keys || c.Dir == "" || (c.Mode != ModeGroupCommit && c.Mode != ModePerOpSync) || !c.Barrier.valid() {
		return false
	}
	for _, v := range c.Initial {
		if v < 0 || v > math.MaxInt32 {
			return false
		}
	}
	return true
}
func mkPath(c MKConfig) string { return filepath.Join(c.Dir, "multikey.wal") }

// AuditMultiWAL replays a multi-key WAL read-only.
func AuditMultiWAL(c MKConfig) (MKLedger, error) {
	f, err := os.Open(mkPath(c))
	if err != nil {
		return MKLedger{}, err
	}
	defer f.Close()
	return replayMK(f, newMKLedger(c), false)
}

type mkWAL struct {
	file    *os.File
	mode    SyncMode
	barrier BarrierMode
	syncs   int64
}

func (w *mkWAL) commit(records []mkRecord) error {
	for len(records) > 0 {
		n := len(records)
		if w.mode == ModePerOpSync {
			n = 1
		}
		var buf []byte
		for _, r := range records[:n] {
			buf = r.appendTo(buf)
		}
		if _, err := w.file.Write(buf); err != nil {
			return err
		}
		if err := syncFile(w.file, w.barrier); err != nil {
			return err
		}
		w.syncs++
		records = records[n:]
	}
	return nil
}

type MKStats struct {
	Frames, Deltas, Keepalives, GrantedUnits, CreditedUnits, Fills int64
}
type MKState struct {
	ID                                   int
	Epoch, Syncs                         int64
	Avail, Need, Dem, Consumed, Returned []int64
	Sent, Recv                           [][]int64
	Orders                               map[int64][]Leg
	Released                             map[int64]bool
	Backlog                              int
	Stats                                MKStats
}

type mkEngine struct {
	MKLedger
	cfg                       MKConfig
	pending                   []mkRecord
	backlog                   []GroupOrder
	queued                    map[int64]bool
	need                      []int64
	q                         uint64
	step                      int64
	syncs                     int64
	peerEpoch                 []uint64
	peerQ                     [][]uint64
	peerDem, peerRecv, advDem [][]int64
	lastKey                   [][]int64
	planeOpen                 [][]bool
	demKeys, echo             []map[uint32]struct{}
	lastFrame                 []int64
	stats                     MKStats
}

func newMKEngine(c MKConfig, l MKLedger, syncs int64) *mkEngine {
	grid := func() [][]int64 {
		g := make([][]int64, c.N)
		for j := range g {
			g[j] = make([]int64, c.Keys)
		}
		return g
	}
	e := &mkEngine{MKLedger: l, cfg: c, queued: map[int64]bool{}, need: make([]int64, c.Keys), syncs: syncs, peerEpoch: make([]uint64, c.N), peerQ: make([][]uint64, c.N), peerDem: grid(), peerRecv: grid(), advDem: grid(), lastKey: grid(), planeOpen: make([][]bool, c.N), demKeys: make([]map[uint32]struct{}, c.N), echo: make([]map[uint32]struct{}, c.N), lastFrame: make([]int64, c.N)}
	for j := range c.N {
		e.peerQ[j] = make([]uint64, c.Keys)
		e.planeOpen[j] = make([]bool, c.Keys)
		e.demKeys[j] = map[uint32]struct{}{}
		e.echo[j] = map[uint32]struct{}{}
	}
	return e
}
func (e *mkEngine) log(r mkRecord) {
	if err := e.apply(r); err != nil {
		panic(err)
	}
	e.pending = append(e.pending, r)
}
func (e *mkEngine) dem(k uint32) int64 { return max(0, e.need[k]-e.Avail(k)) }
func (e *mkEngine) feasible(legs []Leg) bool {
	for _, g := range legs {
		if e.Avail(g.Key) < g.Qty {
			return false
		}
	}
	return true
}

// fill commits every backlogged bundle whose legs are all available, oldest first.
func (e *mkEngine) fill() {
	kept := e.backlog[:0]
	for _, o := range e.backlog {
		if !e.feasible(o.Legs) {
			kept = append(kept, o)
			continue
		}
		e.log(mkRecord{Kind: mkRecConsume, A: o.ID, Legs: o.Legs})
		for _, g := range o.Legs {
			e.need[g.Key] -= g.Qty
		}
		delete(e.queued, o.ID)
		e.stats.Fills++
	}
	e.backlog = kept
}

// shareable never lets a donor give away units its own fillable backlog needs.
// With Yield, a node whose remaining backlog is blocked (fill already ran)
// treats its units as stranded and coalesces them toward lower-ID demanders.
func (e *mkEngine) shareable(j int, k uint32) int64 {
	a := e.Avail(k)
	if e.cfg.Yield && j < e.ID {
		return max(0, a)
	}
	return max(0, a-e.need[k])
}

func wire32(v int64) uint32 {
	if v < 0 || v > math.MaxUint32 {
		panic("counter exceeds zero-time wire width")
	}
	return uint32(v)
}
func (e *mkEngine) delta(j int, k uint32) KeyDelta {
	d := e.dem(k)
	e.advDem[j][k] = d
	e.planeOpen[j][k] = true
	e.lastKey[j][k] = e.step
	return KeyDelta{KeyID: k, Sent: wire32(e.Sent[j][k]), Recv: wire32(e.Recv[j][k]), Ack: wire32(e.peerRecv[j][k]), Avail: int32(wire32(e.Avail(k))), Dem: wire32(d)}
}
func (e *mkEngine) frame(j int, deltas []KeyDelta) MultiKeyFrame {
	e.q++
	e.lastFrame[j] = e.step
	e.stats.Frames++
	e.stats.Deltas += int64(len(deltas))
	return MultiKeyFrame{From: uint16(e.ID), To: uint16(j), Epoch: uint64(e.Epoch), Q: e.q, Deltas: slices.Clone(deltas)}
}

func (e *mkEngine) tick() []MultiKeyFrame {
	e.step++
	e.fill()
	refresh := e.step%mkRefresh == 0
	chunk := MKMaxDeltas
	if e.cfg.PerKeyPlanes {
		chunk = 1
	}
	var out []MultiKeyFrame
	for j := range e.N {
		if j == e.ID {
			continue
		}
		// Grants: outstanding need at j's last cut minus what is still in flight.
		var grants []Leg
		keys := make([]uint32, 0, len(e.demKeys[j]))
		for k := range e.demKeys[j] {
			keys = append(keys, k)
		}
		slices.Sort(keys)
		for _, k := range keys {
			outstanding := e.peerDem[j][k] - (e.Sent[j][k] - e.peerRecv[j][k])
			if give := min(outstanding, e.shareable(j, k)); give > 0 {
				grants = append(grants, Leg{k, e.Sent[j][k] + give})
				e.stats.GrantedUnits += give
			}
		}
		if len(grants) > 0 {
			e.log(mkRecord{Kind: mkRecSent, A: int64(j), Legs: grants})
		}
		mark := make([]bool, e.Keys)
		for _, g := range grants {
			mark[g.Key] = true
		}
		for k := range e.echo[j] {
			mark[k] = true
		}
		clear(e.echo[j])
		for k := range e.Keys {
			d := e.dem(uint32(k))
			if d != e.advDem[j][k] || refresh && (d > 0 || e.Sent[j][k] > e.peerRecv[j][k]) {
				mark[k] = true
			}
		}
		var deltas []KeyDelta
		for k, ok := range mark {
			if ok {
				deltas = append(deltas, e.delta(j, uint32(k)))
			}
		}
		for len(deltas) > 0 {
			n := min(chunk, len(deltas))
			out = append(out, e.frame(j, deltas[:n]))
			deltas = deltas[n:]
		}
		if e.cfg.PerKeyPlanes {
			for k := range e.Keys {
				if e.planeOpen[j][k] && !mark[k] && e.step-e.lastKey[j][k] >= mkKeepalive {
					out = append(out, e.frame(j, []KeyDelta{e.delta(j, uint32(k))}))
					e.stats.Keepalives++
				}
			}
		} else if e.step-e.lastFrame[j] >= mkKeepalive {
			out = append(out, e.frame(j, nil))
			e.stats.Keepalives++
		}
	}
	return out
}

func (e *mkEngine) receive(f MultiKeyFrame) error {
	j := int(f.From)
	if j == e.ID || int(f.To) != e.ID || j >= e.N {
		return ErrMKWire
	}
	for _, d := range f.Deltas {
		if int64(d.KeyID) >= int64(e.Keys) || int64(d.Recv) > e.Sent[j][d.KeyID] || int64(d.Ack) > e.Recv[j][d.KeyID] {
			return ErrMKWire
		}
	}
	if f.Epoch > e.peerEpoch[j] {
		e.peerEpoch[j] = f.Epoch
		clear(e.peerQ[j])
	}
	var credits []Leg
	for _, d := range f.Deltas {
		k := d.KeyID
		if int64(d.Sent) > e.Recv[j][k] {
			credits = append(credits, Leg{k, int64(d.Sent)})
			e.stats.CreditedUnits += int64(d.Sent) - e.Recv[j][k]
		}
		// Control fields from one delta form a single consistent cut at j.
		if f.Epoch == e.peerEpoch[j] && f.Q > e.peerQ[j][k] {
			e.peerQ[j][k] = f.Q
			e.peerDem[j][k] = int64(d.Dem)
			e.peerRecv[j][k] = max(e.peerRecv[j][k], int64(d.Recv))
			if d.Dem > 0 {
				e.demKeys[j][k] = struct{}{}
			} else {
				delete(e.demKeys[j], k)
			}
		}
	}
	if len(credits) > 0 {
		e.log(mkRecord{Kind: mkRecRecv, A: int64(j), Legs: credits})
	}
	for _, d := range f.Deltas {
		if int64(d.Ack) < e.Recv[j][d.KeyID] {
			e.echo[j][d.KeyID] = struct{}{}
		}
	}
	return nil
}

type mkOp struct {
	run  func(*mkEngine) error
	done chan error
}

// MKWireStats counts node-originated datagrams after canonical re-validation.
type MKWireStats struct {
	Datagrams, Bytes, Validated, SendErrors, Received, Rejected atomic.Int64
}

type MultiNode struct {
	queue        chan mkOp
	stop, closed chan struct{}
	once         sync.Once
	closeErr     error
	Wire         MKWireStats
	n, keys      int
}

func OpenMulti(c MKConfig) (*MultiNode, error) {
	if !c.valid() {
		return nil, errors.New("invalid multi-key config")
	}
	flags := os.O_RDWR | os.O_APPEND
	if c.Bootstrap {
		if err := os.MkdirAll(c.Dir, 0700); err != nil {
			return nil, err
		}
		flags |= os.O_CREATE | os.O_EXCL
	}
	f, err := os.OpenFile(mkPath(c), flags, 0600)
	if err != nil {
		return nil, err
	}
	l := newMKLedger(c)
	w := &mkWAL{file: f, mode: c.Mode, barrier: c.Barrier}
	if !c.Bootstrap {
		if l, err = replayMK(f, l, true); err == nil && l.Epoch == 0 {
			err = errCorrupt
		}
	}
	if err == nil {
		r := mkRecord{Kind: mkRecEpoch, A: l.Epoch + 1, Legs: []Leg{{0, int64(c.ID) + 1}, {1, int64(c.N)}, {2, int64(c.Keys)}}}
		if err = l.apply(r); err == nil {
			err = w.commit([]mkRecord{r})
		}
	}
	if err != nil {
		f.Close()
		return nil, err
	}
	m := &MultiNode{queue: make(chan mkOp, 1024), stop: make(chan struct{}), closed: make(chan struct{}), n: c.N, keys: c.Keys}
	go m.serve(w, newMKEngine(c, l, w.syncs))
	return m, nil
}

// serve is the single owner of the engine. No result, packet or ACK leaves a
// batch before the whole batch's WAL is durable.
func (m *MultiNode) serve(w *mkWAL, e *mkEngine) {
	defer close(m.closed)
	defer func() { m.closeErr = w.file.Close() }()
	var fatal error
	for {
		var first mkOp
		select {
		case <-m.stop:
			return
		case first = <-m.queue:
		}
		size := 1
		if w.mode == ModeGroupCommit {
			size += min(255, len(m.queue))
		}
		batch := make([]mkOp, size)
		batch[0] = first
		for i := 1; i < size; i++ {
			batch[i] = <-m.queue
		}
		results := make([]error, size)
		if fatal == nil {
			for i, op := range batch {
				results[i] = op.run(e)
			}
			if err := w.commit(e.pending); err != nil {
				log.Print("ERROR multi-key WAL commit failed, node stopped serving")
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
func (m *MultiNode) do(run func(*mkEngine) error) error {
	op := mkOp{run, make(chan error, 1)}
	select {
	case m.queue <- op:
	case <-m.closed:
		return ErrClosed
	}
	select {
	case err := <-op.done:
		return err
	case <-m.closed:
		return ErrClosed
	}
}
func (m *MultiNode) Close() error { m.once.Do(func() { close(m.stop) }); <-m.closed; return m.closeErr }

func (e *mkEngine) known(id int64, legs []Leg) (bool, error) {
	if id <= 0 || !validLegs(legs, e.Keys) {
		return false, ErrOrder
	}
	if old := e.Orders[id]; old != nil {
		if !slices.Equal(old, legs) {
			return false, ErrOrder
		}
		return true, nil
	}
	if e.queued[id] {
		return false, ErrOrder
	}
	return false, nil
}

// ConsumeGroup atomically consumes every leg in ONE WAL record or none (ErrQuota).
func (m *MultiNode) ConsumeGroup(id int64, legs []Leg) error {
	legs = slices.Clone(legs)
	return m.do(func(e *mkEngine) error {
		if done, err := e.known(id, legs); done || err != nil {
			return err
		}
		if !e.feasible(legs) {
			return ErrQuota
		}
		e.log(mkRecord{Kind: mkRecConsume, A: id, Legs: legs})
		return nil
	})
}

// SubmitGroups fills each bundle atomically now if possible, otherwise queues
// it; queued legs become advertised demand and fill when credit arrives.
func (m *MultiNode) SubmitGroups(orders []GroupOrder) (filled int, err error) {
	orders = slices.Clone(orders)
	for i := range orders {
		orders[i].Legs = slices.Clone(orders[i].Legs)
	}
	err = m.do(func(e *mkEngine) error {
		for _, o := range orders {
			if done, err := e.known(o.ID, o.Legs); err != nil {
				return err
			} else if done {
				continue
			}
			if e.feasible(o.Legs) {
				e.log(mkRecord{Kind: mkRecConsume, A: o.ID, Legs: o.Legs})
				filled++
				continue
			}
			e.backlog = append(e.backlog, o)
			e.queued[o.ID] = true
			for _, g := range o.Legs {
				e.need[g.Key] += g.Qty
			}
		}
		return nil
	})
	return
}

// ReleaseGroup refunds a filled bundle by growing Returned; idempotent.
func (m *MultiNode) ReleaseGroup(id int64) error {
	return m.do(func(e *mkEngine) error {
		if e.Orders[id] == nil {
			return ErrOrder
		}
		if e.Released[id] {
			return nil
		}
		e.log(mkRecord{Kind: mkRecRelease, A: id})
		e.fill()
		return nil
	})
}

func (m *MultiNode) Tick() (out []MultiKeyFrame, err error) {
	err = m.do(func(e *mkEngine) error { out = e.tick(); return nil })
	return
}

// ReceiveBatch applies many frames under one WAL barrier; malformed frames are counted and skipped.
func (m *MultiNode) ReceiveBatch(frames []MultiKeyFrame) (rejected int, err error) {
	err = m.do(func(e *mkEngine) error {
		for _, f := range frames {
			if e.receive(f) != nil {
				rejected++
			}
		}
		e.fill()
		return nil
	})
	return
}

func (m *MultiNode) Snapshot() (s MKState, err error) {
	err = m.do(func(e *mkEngine) error {
		s = MKState{ID: e.ID, Epoch: e.Epoch, Syncs: e.syncs, Avail: make([]int64, e.Keys), Need: slices.Clone(e.need), Dem: make([]int64, e.Keys), Consumed: slices.Clone(e.Consumed), Returned: slices.Clone(e.Returned), Sent: make([][]int64, e.N), Recv: make([][]int64, e.N), Orders: make(map[int64][]Leg, len(e.Orders)), Released: make(map[int64]bool, len(e.Released)), Backlog: len(e.backlog), Stats: e.stats}
		for k := range e.Keys {
			s.Avail[k] = e.Avail(uint32(k))
			s.Dem[k] = e.dem(uint32(k))
		}
		for j := range e.N {
			s.Sent[j] = slices.Clone(e.MKLedger.Sent[j])
			s.Recv[j] = slices.Clone(e.MKLedger.Recv[j])
		}
		for id, legs := range e.Orders {
			s.Orders[id] = legs
		}
		for id := range e.MKLedger.Released {
			s.Released[id] = true
		}
		return nil
	})
	return
}

// RunUDP drives the node over one UDP socket. All traffic goes through route
// (direct peer fan-in is not needed for the tests). The ticker is a local
// scheduler only; nothing time-derived is ever written to the wire.
func (m *MultiNode) RunUDP(ctx context.Context, conn *net.UDPConn, route *net.UDPAddr, tick time.Duration) error {
	incoming := make(chan MultiKeyFrame, 4096)
	failed := make(chan error, 1)
	done := make(chan struct{})
	defer close(done)
	go func() {
		buf := make([]byte, 65536)
		for {
			size, src, err := conn.ReadFromUDP(buf)
			if err != nil {
				failed <- err
				return
			}
			f, err := ValidateMultiKeyZeroTimeFrame(buf[:size], m.n, m.keys)
			if err != nil || src.Port != route.Port || !src.IP.Equal(route.IP) {
				m.Wire.Rejected.Add(1)
				continue
			}
			m.Wire.Received.Add(1)
			select {
			case incoming <- f:
			case <-done:
				return
			}
		}
	}()
	ticker := time.NewTicker(tick)
	defer ticker.Stop()
	for {
		var frames []MultiKeyFrame
		var err error
		select {
		case <-ctx.Done():
			return nil
		case err := <-failed:
			return err
		case <-ticker.C:
			frames, err = m.Tick()
		case f := <-incoming:
			batch := []MultiKeyFrame{f}
		drain:
			for len(batch) < 1024 {
				select {
				case g := <-incoming:
					batch = append(batch, g)
				default:
					break drain
				}
			}
			var rejected int
			rejected, err = m.ReceiveBatch(batch)
			m.Wire.Rejected.Add(int64(rejected))
		}
		if err != nil {
			return err
		}
		for _, f := range frames {
			b, err := f.MarshalBinary()
			if err != nil {
				return err
			}
			if _, err = ValidateMultiKeyZeroTimeFrame(b, m.n, m.keys); err != nil {
				return err
			}
			m.Wire.Validated.Add(1)
			if _, err = conn.WriteToUDP(b, route); err != nil {
				m.Wire.SendErrors.Add(1) // e.g. ENOBUFS on a loopback burst: an ordinary loss
				continue
			}
			m.Wire.Datagrams.Add(1)
			m.Wire.Bytes.Add(int64(len(b)))
		}
	}
}
