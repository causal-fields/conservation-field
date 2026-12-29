package field

import (
	"bytes"
	"context"
	"crypto/ecdh"
	"crypto/sha256"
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
// (From, To, KeyID) edge; frames carry no timestamps, clocks or rates. Every
// datagram is the canonical frame followed by a pairwise HMAC-SHA256 tag.
const (
	MKMaxDatagram = 1200
	mkHeaderSize  = 2 + 1 + 2 + 2 + 6*8 + 2
	mkDeltaSize   = 4 + 6*8
	MKMaxDeltas   = (MKMaxDatagram - WireTagSize - mkHeaderSize) / mkDeltaSize
	mkVersion     = 2
	mkKeepalive   = 40 // ticks between liveness probes on a ranged edge
	mkBackoffMin  = 16 // probe/refresh period of an unranged edge, doubled per unanswered probe
	mkBackoffMax  = 2048
	mkMaxQty      = 1 << 40 // per-leg and per-key initial bound; keeps every sum far below MaxInt64
)

var ErrMKWire = errors.New("invalid multi-key zero-time frame")

// KeyDelta is the causal cut of one key on one directed edge.
// Sent: cumulative units From has sent To. Recv: cumulative units From has
// received from To. Ack: From's view of To's Recv (lets To stop echoing).
// Avail is From's current stock. Dem is From's unmet demand; Rank > 0 marks
// it as a feasible claim with that priority (missing units of From's head
// bundle, lower wins, ties to the lower node ID). Rank 0 is bare pressure:
// it only asks peers to report their Avail for the key.
type KeyDelta struct {
	KeyID           uint32
	Sent, Recv, Ack uint64
	Avail           int64
	Dem, Rank       uint64
}

type MultiKeyFrame struct {
	From, To uint16
	Epoch, Q uint64 // logical incarnation and frame sequence, not time
	Echo     uint64 // the sender's view of the receiver's epoch
	Cover    uint64 // keys with nonzero Sent on this edge; a rebooted receiver heals once it has seen them all
	P, AQ    uint64 // probe serial and the latest probe serial echoed back: logical ranging, never time
	Deltas   []KeyDelta
}

func wireInt(v uint64) bool { return v <= math.MaxInt64 }

func (f MultiKeyFrame) MarshalBinary() ([]byte, error) {
	if len(f.Deltas) > MKMaxDeltas || f.From == f.To || f.Epoch == 0 || f.Q == 0 {
		return nil, ErrMKWire
	}
	header := [...]uint64{f.Epoch, f.Q, f.Echo, f.Cover, f.P, f.AQ}
	for _, v := range header {
		if !wireInt(v) {
			return nil, ErrMKWire
		}
	}
	b := make([]byte, 0, mkHeaderSize+len(f.Deltas)*mkDeltaSize+WireTagSize)
	b = append(b, 'M', 'K', mkVersion)
	b = binary.BigEndian.AppendUint16(b, f.From)
	b = binary.BigEndian.AppendUint16(b, f.To)
	for _, v := range header {
		b = binary.BigEndian.AppendUint64(b, v)
	}
	b = binary.BigEndian.AppendUint16(b, uint16(len(f.Deltas)))
	for i, d := range f.Deltas {
		if i > 0 && d.KeyID <= f.Deltas[i-1].KeyID || d.Avail < 0 || d.Ack > d.Sent {
			return nil, ErrMKWire
		}
		b = binary.BigEndian.AppendUint32(b, d.KeyID)
		for _, v := range [...]uint64{d.Sent, d.Recv, d.Ack, uint64(d.Avail), d.Dem, d.Rank} {
			if !wireInt(v) {
				return nil, ErrMKWire
			}
			b = binary.BigEndian.AppendUint64(b, v)
		}
	}
	return b, nil
}

// ValidateMultiKeyZeroTimeFrame accepts only the exact canonical encoding of
// an (already authenticated) payload: fixed header, integer tuples, strictly
// ascending keys, every counter within int64, no trailing bytes. There is no
// field that could carry a clock.
func ValidateMultiKeyZeroTimeFrame(b []byte, n, keys int) (MultiKeyFrame, error) {
	if len(b) < mkHeaderSize || len(b) > MKMaxDatagram-WireTagSize || b[0] != 'M' || b[1] != 'K' || b[2] != mkVersion {
		return MultiKeyFrame{}, ErrMKWire
	}
	f := MultiKeyFrame{From: binary.BigEndian.Uint16(b[3:]), To: binary.BigEndian.Uint16(b[5:])}
	for i, v := range []*uint64{&f.Epoch, &f.Q, &f.Echo, &f.Cover, &f.P, &f.AQ} {
		*v = binary.BigEndian.Uint64(b[7+8*i:])
	}
	count := int(binary.BigEndian.Uint16(b[mkHeaderSize-2:]))
	if len(b) != mkHeaderSize+count*mkDeltaSize || int(f.From) >= n || int(f.To) >= n {
		return MultiKeyFrame{}, ErrMKWire
	}
	f.Deltas = make([]KeyDelta, count)
	for i := range f.Deltas {
		p := b[mkHeaderSize+i*mkDeltaSize:]
		u := func(w int) uint64 { return binary.BigEndian.Uint64(p[4+8*w:]) }
		d := KeyDelta{KeyID: binary.BigEndian.Uint32(p), Sent: u(0), Recv: u(1), Ack: u(2), Avail: int64(u(3)), Dem: u(4), Rank: u(5)}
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

// Leg is one component of an atomic bundle. In Sent WAL records Qty is the
// cumulative edge counter instead.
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
	// ClusterID, WireKey and WirePeers (indexed by node ID) derive the
	// pairwise UDP keys, exactly as for single-key nodes.
	ClusterID string
	WireKey   *ecdh.PrivateKey
	WirePeers []*ecdh.PublicKey
}

// MKLedger is the durable state. Every counter only grows. Units received
// from peers are not logged: they are volatile and, after a restart, rebuilt
// from the peers' durable cumulative Sent, so availability under-reports
// until then and can never over-report.
type MKLedger struct {
	ID, N, Keys        int
	Initial            []int64
	Epoch              int64
	Consumed, Returned []int64
	Sent               [][]int64 // [peer][key]
	SentKeys           []int     // [peer] keys with nonzero Sent
	Orders             map[int64][]Leg
	Released           map[int64]bool
	Intents            map[int64][]Leg // queued bundles, durable across restarts
	Queue              []int64         // FIFO order of Intents
	Cancelled          map[int64]bool
	identity           []Leg
}

// mkIdentity binds the WAL to its node, cluster size, key space and the exact
// initial issuance: SHA-256 of Initial rides in legs 3..6.
func mkIdentity(c MKConfig) []Leg {
	buf := make([]byte, 0, 8*len(c.Initial))
	for _, v := range c.Initial {
		buf = binary.LittleEndian.AppendUint64(buf, uint64(v))
	}
	sum := sha256.Sum256(buf)
	legs := []Leg{{0, int64(c.ID) + 1}, {1, int64(c.N)}, {2, int64(c.Keys)}}
	for i := range 4 {
		legs = append(legs, Leg{uint32(3 + i), int64(binary.LittleEndian.Uint64(sum[8*i:]))})
	}
	return legs
}

func newMKLedger(c MKConfig) MKLedger {
	l := MKLedger{ID: c.ID, N: c.N, Keys: c.Keys, Initial: slices.Clone(c.Initial), Consumed: make([]int64, c.Keys), Returned: make([]int64, c.Keys), Sent: make([][]int64, c.N), SentKeys: make([]int, c.N), Orders: map[int64][]Leg{}, Released: map[int64]bool{}, Intents: map[int64][]Leg{}, Cancelled: map[int64]bool{}, identity: mkIdentity(c)}
	for j := range c.N {
		l.Sent[j] = make([]int64, c.Keys)
	}
	return l
}

const (
	mkRecEpoch byte = iota + 1
	mkRecConsume
	mkRecRelease
	mkRecSent
	mkRecIntent
	mkRecCancel
	mkRecCommit // batch trailer: A = record count << 32 | CRC32 of the batch bytes
)

type mkRecord struct {
	Kind byte
	A    int64
	Legs []Leg
}

const (
	mkPayloadMin = 1 + 8 + 4
	mkCommitSize = 4 + mkPayloadMin + 4
)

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

func mkCommitTag(count int, batch []byte) int64 {
	return int64(count)<<32 | int64(crc32.ChecksumIEEE(batch))
}

// parseMK decodes one whole, CRC-valid record at the start of data.
func parseMK(data []byte) (mkRecord, int, bool) {
	if len(data) < 4 {
		return mkRecord{}, 0, false
	}
	size := int(binary.LittleEndian.Uint32(data))
	if size < mkPayloadMin || size > 1<<20 || (size-mkPayloadMin)%12 != 0 || len(data) < 4+size+4 {
		return mkRecord{}, 0, false
	}
	if crc32.ChecksumIEEE(data[:4+size]) != binary.LittleEndian.Uint32(data[4+size:]) {
		return mkRecord{}, 0, false
	}
	body := data[4 : 4+size]
	r := mkRecord{Kind: body[0], A: int64(binary.LittleEndian.Uint64(body[1:]))}
	count := int(binary.LittleEndian.Uint32(body[9:]))
	if size != mkPayloadMin+12*count {
		return mkRecord{}, 0, false
	}
	for i := range count {
		p := body[mkPayloadMin+12*i:]
		r.Legs = append(r.Legs, Leg{binary.LittleEndian.Uint32(p), int64(binary.LittleEndian.Uint64(p[4:]))})
	}
	return r, 4 + size + 4, true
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

func validBundle(legs []Leg, keys int) bool {
	if !validLegs(legs, keys) {
		return false
	}
	for _, g := range legs {
		if g.Qty > mkMaxQty {
			return false
		}
	}
	return true
}

func (l *MKLedger) dequeue(id int64) {
	delete(l.Intents, id)
	if i := slices.Index(l.Queue, id); i >= 0 {
		l.Queue = slices.Delete(l.Queue, i, i+1)
	}
}

// apply validates structure and monotonicity. It cannot check availability:
// received units are volatile, so the live engine checks before it logs.
func (l *MKLedger) apply(r mkRecord) error {
	switch r.Kind {
	case mkRecEpoch:
		if r.A != l.Epoch+1 || !slices.Equal(r.Legs, l.identity) {
			return errCorrupt
		}
		l.Epoch = r.A
	case mkRecIntent:
		if r.A <= 0 || l.Orders[r.A] != nil || l.Intents[r.A] != nil || l.Cancelled[r.A] || !validBundle(r.Legs, l.Keys) {
			return errCorrupt
		}
		l.Intents[r.A] = slices.Clone(r.Legs)
		l.Queue = append(l.Queue, r.A)
	case mkRecCancel:
		if l.Intents[r.A] == nil || len(r.Legs) != 0 {
			return errCorrupt
		}
		l.dequeue(r.A)
		l.Cancelled[r.A] = true
	case mkRecConsume: // one record per atomic bundle
		if r.A <= 0 || l.Orders[r.A] != nil || l.Cancelled[r.A] || !validBundle(r.Legs, l.Keys) {
			return errCorrupt
		}
		if q := l.Intents[r.A]; q != nil && !slices.Equal(q, r.Legs) {
			return errCorrupt
		}
		for _, g := range r.Legs {
			if l.Consumed[g.Key] > math.MaxInt64-g.Qty {
				return errCorrupt
			}
		}
		for _, g := range r.Legs {
			l.Consumed[g.Key] += g.Qty
		}
		l.dequeue(r.A)
		l.Orders[r.A] = slices.Clone(r.Legs)
	case mkRecRelease: // dual-monotone refund: Returned only grows
		legs := l.Orders[r.A]
		if legs == nil || l.Released[r.A] || len(r.Legs) != 0 {
			return errCorrupt
		}
		for _, g := range legs {
			l.Returned[g.Key] += g.Qty // Returned <= Consumed, which did not overflow
		}
		l.Released[r.A] = true
	case mkRecSent:
		j := int(r.A)
		if j < 0 || j >= l.N || j == l.ID || !validLegs(r.Legs, l.Keys) {
			return errCorrupt
		}
		row := l.Sent[j]
		for _, g := range r.Legs {
			if g.Qty <= row[g.Key] {
				return errCorrupt
			}
		}
		for _, g := range r.Legs {
			if row[g.Key] == 0 {
				l.SentKeys[j]++
			}
			row[g.Key] = g.Qty
		}
	default:
		return errCorrupt
	}
	return nil
}

// replayMK applies committed batches only. A bad record followed by any valid
// commit trailer lies inside an acknowledged batch and is corruption.
// Anything after the last trailer (a partial record, whole but uncommitted
// records, or zeroed sectors) was never acknowledged and is truncated.
func replayMK(f *os.File, dir string, l MKLedger, repair bool, barrier BarrierMode) (MKLedger, error) {
	data, err := io.ReadAll(f)
	if err != nil {
		return l, err
	}
	committed, off := 0, 0
	var batch []mkRecord
	for off < len(data) {
		r, size, ok := parseMK(data[off:])
		if !ok {
			break
		}
		if r.Kind != mkRecCommit {
			batch = append(batch, r)
			off += size
			continue
		}
		if len(r.Legs) != 0 || r.A != mkCommitTag(len(batch), data[committed:off]) {
			return l, fmt.Errorf("multi-key WAL commit at %d: %w", off, errCorrupt)
		}
		for _, b := range batch {
			if err := l.apply(b); err != nil {
				return l, fmt.Errorf("multi-key WAL offset %d: %w", off, err)
			}
		}
		batch = batch[:0]
		off += size
		committed = off
	}
	for scan := off + 1; off < len(data) && scan+mkCommitSize <= len(data); scan++ {
		if binary.LittleEndian.Uint32(data[scan:]) != mkPayloadMin || data[scan+4] != mkRecCommit {
			continue
		}
		if _, _, ok := parseMK(data[scan:]); ok {
			return l, fmt.Errorf("multi-key WAL CRC at %d inside committed batch: %w", off, errCorrupt)
		}
	}
	if committed == len(data) || !repair {
		return l, nil
	}
	if err := f.Truncate(int64(committed)); err != nil {
		return l, err
	}
	if err := syncFile(f, barrier); err != nil {
		return l, err
	}
	return l, syncDir(dir, barrier)
}

func (c MKConfig) valid() bool {
	if c.ID < 0 || c.ID >= c.N || c.N > 65535 || c.Keys < 1 || c.Keys > 1<<24 || len(c.Initial) != c.Keys || c.Dir == "" || (c.Mode != ModeGroupCommit && c.Mode != ModePerOpSync) || !c.Barrier.valid() {
		return false
	}
	for _, v := range c.Initial {
		if v < 0 || v > mkMaxQty {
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
	return replayMK(f, c.Dir, newMKLedger(c), false, c.Barrier)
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
		buf = mkRecord{Kind: mkRecCommit, A: mkCommitTag(n, buf)}.appendTo(buf)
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
	Frames, Deltas, Keepalives, GrantedUnits, CreditedUnits, Fills, Probes, RTTSamples int64
}
type MKState struct {
	ID                                   int
	Epoch, Syncs, Rank                   int64
	Avail, Need, Dem, Consumed, Returned []int64
	Sent, Recv                           [][]int64
	Orders                               map[int64][]Leg
	Released                             map[int64]bool
	Backlog                              int
	Healing                              []bool
	RTT                                  []float64 // per-peer round trip in local scheduler ticks; 0 = unranged
	Stats                                MKStats
}

// mkPeer is everything this node knows about one peer, plus what it last
// told that peer. Nothing here is durable: after either side restarts it is
// rebuilt from cumulative counters.
type mkPeer struct {
	epoch                     uint64
	q                         []uint64 // latest control sequence per key, zero until reported in this epoch
	dem, rank, avail, recv    []int64  // the peer's latest causal cut per key; recv is its Recv from us
	advDem, advRank, advAvail []int64  // our last advertisement to the peer; advAvail -1 = never
	lastKey                   []int64
	planeOpen                 []bool
	demKeys, echo             map[uint32]struct{}
	replay                    bool
	lastRefresh               int64
	// Ranging, in local scheduler ticks only.
	probeQ, echoP uint64
	probeStep     int64
	rtt           float64
	backoff       int64
	missedProbes  int
	needEcho      bool
	healing       bool
	healCoverMax  uint64
	healed        map[uint32]struct{}
}

func (p *mkPeer) refreshEvery() int64 {
	if p.rtt == 0 {
		return p.backoff
	}
	return max(2, int64(math.Ceil(2*p.rtt))+1)
}

// probeDue reports whether the next frame to the peer should carry a probe.
// An unanswered probe on an unranged edge doubles the backoff, so a dead or
// partitioned peer costs one datagram per mkBackoffMax ticks.
func (p *mkPeer) probeDue(step int64) bool {
	if p.probeQ != 0 {
		timeout := p.backoff
		if p.rtt > 0 {
			timeout = max(4, int64(math.Ceil(4*p.rtt)))
		}
		if step-p.probeStep < timeout {
			return false
		}
		p.probeQ = 0
		p.missedProbes++
		if p.rtt == 0 {
			p.backoff = min(2*p.backoff, mkBackoffMax)
		} else {
			p.rtt, p.backoff = 0, mkBackoffMin
		}
		return true
	}
	every := int64(mkKeepalive)
	if p.rtt == 0 {
		every = p.backoff
	}
	return step-p.probeStep >= every
}

type mkEngine struct {
	MKLedger
	cfg     MKConfig
	pending []mkRecord
	backlog []GroupOrder
	need    []int64
	recv    [][]int64 // volatile: max of each peer's cumulative Sent
	q       uint64
	step    int64
	syncs   int64
	peers   []mkPeer
	stats   MKStats
	// The claim plan, recomputed every tick after fill.
	rank                int64
	claimNeed, holdNeed map[uint32]int64
	holdSince           map[uint32]int64
}

func newMKEngine(c MKConfig, l MKLedger, syncs int64) *mkEngine {
	row := func(v int64) []int64 {
		r := make([]int64, c.Keys)
		if v != 0 {
			for k := range r {
				r[k] = v
			}
		}
		return r
	}
	e := &mkEngine{MKLedger: l, cfg: c, need: make([]int64, c.Keys), recv: make([][]int64, c.N), syncs: syncs, peers: make([]mkPeer, c.N), claimNeed: map[uint32]int64{}, holdNeed: map[uint32]int64{}, holdSince: map[uint32]int64{}}
	for j := range c.N {
		e.recv[j] = row(0)
		e.peers[j] = mkPeer{q: make([]uint64, c.Keys), dem: row(0), rank: row(0), avail: row(0), recv: row(0), advDem: row(0), advRank: row(0), advAvail: row(-1), demKeys: map[uint32]struct{}{}, echo: map[uint32]struct{}{}, probeStep: math.MinInt64 / 2, backoff: mkBackoffMin}
		if c.PerKeyPlanes {
			e.peers[j].lastKey = row(0)
			e.peers[j].planeOpen = make([]bool, c.Keys)
		}
		if j != c.ID && l.Epoch > 1 {
			// Volatile receipts were lost: until this peer has replayed its
			// cumulative Sent to this incarnation, availability under-reports.
			e.peers[j].healing = true
			e.peers[j].healed = map[uint32]struct{}{}
		}
	}
	for _, id := range l.Queue {
		legs := l.Intents[id]
		e.backlog = append(e.backlog, GroupOrder{id, legs})
		for _, g := range legs {
			e.need[g.Key] += g.Qty
		}
	}
	return e
}
func (e *mkEngine) log(r mkRecord) {
	if err := e.apply(r); err != nil {
		panic(err)
	}
	e.pending = append(e.pending, r)
}
func (e *mkEngine) Avail(k uint32) int64 {
	a := e.Initial[k] + e.Returned[k] - e.Consumed[k]
	for j := range e.N {
		a += e.recv[j][k] - e.Sent[j][k]
	}
	return a
}
func (e *mkEngine) dem(k uint32) int64 { return max(0, e.need[k]-max(0, e.Avail(k))) }
func (e *mkEngine) feasible(legs []Leg) bool {
	for _, g := range legs {
		if e.Avail(g.Key) < g.Qty || e.Consumed[g.Key] > math.MaxInt64-g.Qty {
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
		e.stats.Fills++
	}
	e.backlog = kept
}

// pool is the stock this node can see for a key: its own plus every peer's
// last reported Avail. allKnown is false while some peer this node has heard
// from has not yet reported the key; a peer never heard from counts as empty.
func (e *mkEngine) pool(k uint32) int64 {
	s := max(0, e.Avail(k))
	for j := range e.N {
		if j != e.ID {
			s += e.peers[j].avail[k]
		}
	}
	return s
}
func (e *mkEngine) peerSilent(p *mkPeer) bool { return p.missedProbes >= 2 }

// holdTTL bounds how many local scheduler ticks a bundle may hold stock while
// waiting for a peer that has not reported a key. It scales with ranged RTT
// (capped at mkBackoffMax) and uses zero wall-clock time.
func (e *mkEngine) holdTTL() int64 {
	ttl := int64(2 * mkBackoffMin)
	for j := range e.N {
		if j == e.ID {
			continue
		}
		p := &e.peers[j]
		if p.rtt > 0 {
			ttl = max(ttl, max(4, int64(math.Ceil(4*p.rtt))))
		} else if p.epoch != 0 && !e.peerSilent(p) {
			ttl = max(ttl, 2*p.backoff)
		}
	}
	return min(ttl, mkBackoffMax)
}

func (e *mkEngine) allKnown(k uint32) bool {
	unknown := false
	for j := range e.N {
		if j == e.ID {
			continue
		}
		p := &e.peers[j]
		if p.epoch != 0 && p.q[k] == 0 && !e.peerSilent(p) {
			unknown = true
			break
		}
	}
	if !unknown {
		delete(e.holdSince, k)
		return true
	}
	since, ok := e.holdSince[k]
	if !ok {
		e.holdSince[k] = e.step
		return false
	}
	return e.step-since >= e.holdTTL()
}

// plan is the decentralized N-way coalescence step. Walking the backlog in
// FIFO order against the visible pool, each bundle is
//   - feasible: every leg fits; it joins this node's claim (reserved only
//     against claims of worse priority),
//   - unknown: some leg depends on a peer that has not reported; its legs are
//     held until it does, so no node gives away units before it can rank,
//   - infeasible: some leg exceeds the whole cluster's reported stock; it
//     holds nothing, so a bundle that can never complete cannot strand units
//     another node's bundle needs.
//
// Priorities form a total order (head-bundle missing units, then node ID), so
// units flow toward one winner per contested key and no cycle can form.
func (e *mkEngine) plan() {
	clear(e.claimNeed)
	clear(e.holdNeed)
	for k := range e.holdSince {
		if e.need[k] == 0 {
			delete(e.holdSince, k)
		}
	}
	e.rank = 0
	cum := map[uint32]int64{}
	for _, o := range e.backlog {
		deficit, infeasible, unknown := false, false, false
		for _, g := range o.Legs {
			// Skip any bundle touching a deficit key (Avail < 0 from an
			// unhealed peer) so deficit keys never pull or distort rank until
			// healed, while non-deficit keys participate normally.
			if e.Avail(g.Key) < 0 {
				deficit = true
				break
			}
			if cum[g.Key]+g.Qty <= e.pool(g.Key) {
				continue
			}
			if e.allKnown(g.Key) {
				infeasible = true
			} else {
				unknown = true
			}
		}
		switch {
		case deficit, infeasible:
		case unknown:
			for _, g := range o.Legs {
				e.holdNeed[g.Key] += g.Qty
			}
		default:
			var miss int64
			for _, g := range o.Legs {
				cum[g.Key] += g.Qty
				e.claimNeed[g.Key] += g.Qty
				miss += max(0, g.Qty-max(0, e.Avail(g.Key)))
			}
			if e.rank == 0 {
				e.rank = miss
			}
		}
	}
}

func better(rank int64, id int, otherRank int64, other int) bool {
	return rank < otherRank || rank == otherRank && id < other
}

// allocateGrants distributes shareable stock per contested key in strict
// (rank, nodeID) priority order across all healed peers and this node's own
// feasible claim, rather than in peer-index loop order. Gifts are suppressed
// per-peer only while that peer's edge is still healing; unhealed Recv from
// another peer only conservatively underestimates Avail, so granting to healed
// peers preserves exact conservation.
func (e *mkEngine) allocateGrants() [][]Leg {
	grants := make([][]Leg, e.N)
	var active []uint32
	seen := make([]bool, e.Keys)
	for j := range e.N {
		if j == e.ID || e.peers[j].healing {
			continue
		}
		for k := range e.peers[j].demKeys {
			if e.peers[j].rank[k] > 0 && !seen[k] {
				seen[k] = true
				active = append(active, k)
			}
		}
	}
	slices.Sort(active)
	type claimant struct {
		j          int
		rank, want int64
	}
	var claimants []claimant
	for _, k := range active {
		avail := e.Avail(k) - e.holdNeed[k]
		if avail <= 0 {
			continue
		}
		claimants = claimants[:0]
		for j := range e.N {
			if j == e.ID || e.peers[j].healing {
				continue
			}
			p := &e.peers[j]
			if p.rank[k] <= 0 {
				continue
			}
			want := min(p.dem[k]-(e.Sent[j][k]-p.recv[k]), math.MaxInt64-e.Sent[j][k])
			if want > 0 {
				claimants = append(claimants, claimant{j: j, rank: p.rank[k], want: want})
			}
		}
		if len(claimants) == 0 {
			continue
		}
		slices.SortFunc(claimants, func(a, b claimant) int {
			if a.rank == b.rank && a.j == b.j {
				return 0
			}
			if better(a.rank, a.j, b.rank, b.j) {
				return -1
			}
			return 1
		})
		reserved := false
		for _, c := range claimants {
			if !reserved && e.rank > 0 && better(e.rank, e.ID, c.rank, c.j) {
				avail -= e.claimNeed[k]
				reserved = true
			}
			if avail <= 0 {
				break
			}
			give := min(c.want, avail)
			grants[c.j] = append(grants[c.j], Leg{k, e.Sent[c.j][k] + give})
			e.stats.GrantedUnits += give
			avail -= give
		}
	}
	return grants
}

func (e *mkEngine) advert(k uint32) (dem, rank int64) {
	if e.rank > 0 {
		if d := e.claimNeed[k] - max(0, e.Avail(k)); d > 0 {
			return d, e.rank
		}
	}
	return e.dem(k), 0
}

func (e *mkEngine) delta(j int, k uint32) KeyDelta {
	p := &e.peers[j]
	dem, rank := e.advert(k)
	avail := max(0, e.Avail(k))
	p.advDem[k], p.advRank[k], p.advAvail[k] = dem, rank, avail
	if e.cfg.PerKeyPlanes {
		p.planeOpen[k] = true
		p.lastKey[k] = e.step
	}
	return KeyDelta{KeyID: k, Sent: uint64(e.Sent[j][k]), Recv: uint64(e.recv[j][k]), Ack: uint64(p.recv[k]), Avail: avail, Dem: uint64(dem), Rank: uint64(rank)}
}
func (e *mkEngine) frame(j int, deltas []KeyDelta, probe bool) MultiKeyFrame {
	p := &e.peers[j]
	e.q++
	e.stats.Frames++
	e.stats.Deltas += int64(len(deltas))
	f := MultiKeyFrame{From: uint16(e.ID), To: uint16(j), Epoch: uint64(e.Epoch), Q: e.q, Echo: p.epoch, Cover: uint64(e.SentKeys[j]), AQ: p.echoP, Deltas: slices.Clone(deltas)}
	p.needEcho = false
	if probe {
		f.P, p.probeQ, p.probeStep = e.q, e.q, e.step
		e.stats.Probes++
	}
	return f
}

func (e *mkEngine) tick() []MultiKeyFrame {
	e.step++
	e.fill()
	e.plan()
	grantsByPeer := e.allocateGrants()
	for j, grants := range grantsByPeer {
		if len(grants) > 0 {
			e.log(mkRecord{Kind: mkRecSent, A: int64(j), Legs: grants})
		}
	}
	chunk := MKMaxDeltas
	if e.cfg.PerKeyPlanes {
		chunk = 1
	}
	var out []MultiKeyFrame
	for j := range e.N {
		if j == e.ID {
			continue
		}
		p := &e.peers[j]
		refresh := e.step-p.lastRefresh >= p.refreshEvery()
		if refresh {
			p.lastRefresh = e.step
		}
		grants := grantsByPeer[j]
		mark := make([]bool, e.Keys)
		for _, g := range grants {
			mark[g.Key] = true
		}
		for k := range p.echo {
			mark[k] = true
		}
		clear(p.echo)
		replay := p.replay
		p.replay = false
		for k := range e.Keys {
			key := uint32(k)
			dem, rank := e.advert(key)
			pressured := p.dem[k] > 0
			if replay && e.Sent[j][k] > 0 ||
				dem != p.advDem[k] || rank != p.advRank[k] ||
				pressured && max(0, e.Avail(key)) != p.advAvail[k] ||
				refresh && (dem > 0 || e.Sent[j][k] > p.recv[k] || pressured) {
				mark[k] = true
			}
		}
		var deltas []KeyDelta
		for k, ok := range mark {
			if ok {
				deltas = append(deltas, e.delta(j, uint32(k)))
			}
		}
		probe := p.probeDue(e.step)
		for len(deltas) > 0 {
			n := min(chunk, len(deltas))
			out = append(out, e.frame(j, deltas[:n], probe))
			probe = false
			deltas = deltas[n:]
		}
		if e.cfg.PerKeyPlanes {
			for k := range e.Keys {
				if p.planeOpen[k] && !mark[k] && e.step-p.lastKey[k] >= mkKeepalive {
					out = append(out, e.frame(j, []KeyDelta{e.delta(j, uint32(k))}, false))
					e.stats.Keepalives++
				}
			}
		}
		if probe || p.needEcho {
			out = append(out, e.frame(j, nil, probe))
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
		if int64(d.KeyID) >= int64(e.Keys) || int64(d.Recv) > e.Sent[j][d.KeyID] {
			return ErrMKWire
		}
	}
	p := &e.peers[j]
	if f.Epoch > p.epoch {
		// A new incarnation lost every volatile view of this edge: forget its
		// old cut, re-advertise everything and replay our cumulative Sent.
		rebooted := p.epoch != 0
		p.epoch = f.Epoch
		clear(p.q)
		clear(p.recv)
		clear(p.dem)
		clear(p.rank)
		clear(p.avail)
		clear(p.demKeys)
		clear(p.advDem)
		clear(p.advRank)
		for k := range p.advAvail {
			p.advAvail[k] = -1
		}
		p.replay = true
		p.probeQ = 0
		p.echoP = 0
		p.needEcho = false
		p.missedProbes = 0
		if rebooted {
			p.rtt = 0
			p.backoff = mkBackoffMin
		}
		if p.healing {
			p.healCoverMax = 0
			clear(p.healed)
		}
		clear(e.holdSince)
	}
	current := f.Epoch == p.epoch
	echoed := f.Echo == uint64(e.Epoch)
	for _, d := range f.Deltas {
		k := d.KeyID
		advanced := false
		if s := int64(d.Sent); s > e.recv[j][k] {
			e.recv[j][k] = s
			advanced = true
		}
		// Control fields from one delta form a single consistent cut at j.
		if current && f.Q > p.q[k] {
			p.q[k] = f.Q
			p.dem[k], p.rank[k], p.avail[k] = int64(d.Dem), int64(d.Rank), d.Avail
			p.recv[k] = max(p.recv[k], int64(d.Recv))
			if d.Dem > 0 {
				p.demKeys[k] = struct{}{}
			} else {
				delete(p.demKeys, k)
			}
		}
		if p.healing && current && echoed && d.Sent > 0 {
			p.healed[k] = struct{}{}
		}
		if advanced || current && int64(d.Ack) < e.recv[j][k] {
			p.echo[k] = struct{}{}
		}
	}
	if p.healing && current && echoed {
		if f.Cover > p.healCoverMax {
			p.healCoverMax = f.Cover
		}
		if uint64(len(p.healed)) >= p.healCoverMax {
			p.healing, p.healed, p.healCoverMax = false, nil, 0
		}
	}
	if current {
		if echoed && f.AQ != 0 && f.AQ == p.probeQ {
			sample := float64(max(1, e.step-p.probeStep))
			if p.rtt == 0 {
				p.rtt = sample
			} else {
				p.rtt += (sample - p.rtt) / 8
			}
			p.probeQ, p.backoff, p.missedProbes = 0, mkBackoffMin, 0
			e.stats.RTTSamples++
		}
		if f.P > p.echoP {
			p.echoP, p.needEcho = f.P, true
		}
	}
	return nil
}

type mkOp struct {
	run  func(*mkEngine) error
	done chan error
}

// MKWireStats counts datagrams at the UDP boundary. Datagrams counts send
// attempts; SendErrors the attempts the kernel refused.
type MKWireStats struct {
	Datagrams, Bytes, Validated, SendErrors, Received, Rejected, AuthRejected atomic.Int64
}

type MultiNode struct {
	queue        chan mkOp
	stop, closed chan struct{}
	once         sync.Once
	closeErr     error
	Wire         MKWireStats
	id, n, keys  int
	auth         *wireAuth
}

func OpenMulti(c MKConfig) (*MultiNode, error) {
	if !c.valid() {
		return nil, errors.New("invalid multi-key config")
	}
	var auth *wireAuth
	if c.WireKey != nil {
		if len(c.WirePeers) != c.N {
			return nil, errors.New("invalid wire key configuration")
		}
		var err error
		if auth, err = newWireAuth(c.ClusterID, c.ID, c.WireKey, c.WirePeers); err != nil {
			return nil, err
		}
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
	if c.Bootstrap {
		err = syncDir(c.Dir, c.Barrier)
	} else if l, err = replayMK(f, c.Dir, l, true, c.Barrier); err == nil && l.Epoch == 0 {
		err = errCorrupt
	}
	if err == nil {
		r := mkRecord{Kind: mkRecEpoch, A: l.Epoch + 1, Legs: l.identity}
		if err = l.apply(r); err == nil {
			err = w.commit([]mkRecord{r})
		}
	}
	if err != nil {
		f.Close()
		return nil, err
	}
	m := &MultiNode{queue: make(chan mkOp, 1024), stop: make(chan struct{}), closed: make(chan struct{}), id: c.ID, n: c.N, keys: c.Keys, auth: auth}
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

// known classifies an order ID: already filled with the same legs (done),
// already queued with the same legs (queued), or new. Anything conflicting,
// cancelled or out of bounds is ErrOrder.
func (e *mkEngine) known(id int64, legs []Leg) (done, queued bool, err error) {
	if id <= 0 || !validBundle(legs, e.Keys) || e.Cancelled[id] {
		return false, false, ErrOrder
	}
	if old := e.Orders[id]; old != nil {
		return slices.Equal(old, legs), false, orderConflict(old, legs)
	}
	if old := e.Intents[id]; old != nil {
		return false, slices.Equal(old, legs), orderConflict(old, legs)
	}
	return false, false, nil
}
func orderConflict(old, legs []Leg) error {
	if !slices.Equal(old, legs) {
		return ErrOrder
	}
	return nil
}

// ConsumeGroup atomically consumes every leg in ONE WAL record or none (ErrQuota).
func (m *MultiNode) ConsumeGroup(id int64, legs []Leg) error {
	legs = slices.Clone(legs)
	return m.do(func(e *mkEngine) error {
		done, queued, err := e.known(id, legs)
		if done || err != nil {
			return err
		}
		if queued {
			return ErrOrder
		}
		if !e.feasible(legs) {
			return ErrQuota
		}
		e.log(mkRecord{Kind: mkRecConsume, A: id, Legs: legs})
		return nil
	})
}

// SubmitGroups validates the whole batch first, so a bad order rejects the
// batch without logging anything. Each bundle then fills atomically now if
// possible, otherwise its intent is logged and queued: queued legs become
// advertised demand and fill when credit arrives, across restarts. Retrying
// an order that is already filled or queued with the same legs is a no-op.
func (m *MultiNode) SubmitGroups(orders []GroupOrder) (filled int, err error) {
	orders = slices.Clone(orders)
	for i := range orders {
		orders[i].Legs = slices.Clone(orders[i].Legs)
	}
	err = m.do(func(e *mkEngine) error {
		seen := make(map[int64][]Leg, len(orders))
		added := map[uint32]int64{}
		for _, o := range orders {
			done, queued, err := e.known(o.ID, o.Legs)
			if err != nil {
				return err
			}
			if prev, dup := seen[o.ID]; dup {
				if !slices.Equal(prev, o.Legs) {
					return ErrOrder
				}
				continue
			}
			seen[o.ID] = o.Legs
			if done || queued {
				continue
			}
			for _, g := range o.Legs {
				if e.need[g.Key] > math.MaxInt64-added[g.Key]-g.Qty {
					return ErrOrder
				}
				added[g.Key] += g.Qty
			}
		}
		for _, o := range orders {
			if done, queued, _ := e.known(o.ID, o.Legs); done || queued {
				continue
			}
			if e.feasible(o.Legs) {
				e.log(mkRecord{Kind: mkRecConsume, A: o.ID, Legs: o.Legs})
				filled++
				continue
			}
			e.log(mkRecord{Kind: mkRecIntent, A: o.ID, Legs: o.Legs})
			e.backlog = append(e.backlog, o)
			for _, g := range o.Legs {
				e.need[g.Key] += g.Qty
			}
		}
		return nil
	})
	return
}

// CancelGroup withdraws a queued bundle durably; retrying is a no-op.
func (m *MultiNode) CancelGroup(id int64) error {
	return m.do(func(e *mkEngine) error {
		if e.Cancelled[id] {
			return nil
		}
		legs := e.Intents[id]
		if legs == nil {
			return ErrOrder
		}
		e.log(mkRecord{Kind: mkRecCancel, A: id})
		e.backlog = slices.DeleteFunc(e.backlog, func(o GroupOrder) bool { return o.ID == id })
		for _, g := range legs {
			e.need[g.Key] -= g.Qty
		}
		return nil
	})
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

// ReceiveBatch applies many already authenticated frames under one WAL
// barrier; inconsistent frames are counted and skipped.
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
		s = MKState{ID: e.ID, Epoch: e.Epoch, Syncs: e.syncs, Rank: e.rank, Avail: make([]int64, e.Keys), Need: slices.Clone(e.need), Dem: make([]int64, e.Keys), Consumed: slices.Clone(e.Consumed), Returned: slices.Clone(e.Returned), Sent: make([][]int64, e.N), Recv: make([][]int64, e.N), Orders: make(map[int64][]Leg, len(e.Orders)), Released: make(map[int64]bool, len(e.Released)), Backlog: len(e.backlog), Healing: make([]bool, e.N), RTT: make([]float64, e.N), Stats: e.stats}
		for k := range e.Keys {
			s.Avail[k] = e.Avail(uint32(k))
			s.Dem[k] = e.dem(uint32(k))
		}
		for j := range e.N {
			s.Sent[j] = slices.Clone(e.MKLedger.Sent[j])
			s.Recv[j] = slices.Clone(e.recv[j])
			for _, received := range s.Recv[j] {
				s.Stats.CreditedUnits += received
			}
			s.Healing[j] = e.peers[j].healing
			s.RTT[j] = e.peers[j].rtt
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

// RunUDP drives the node over one UDP socket. With one route per node traffic
// is direct; a single route selects a keyless loopback relay. Every datagram
// is authenticated before any field of it is trusted. The ticker is a local
// scheduler only; nothing time-derived is ever written to the wire.
func (m *MultiNode) RunUDP(ctx context.Context, conn *net.UDPConn, routes []*net.UDPAddr, tick time.Duration) error {
	if m.auth == nil {
		return errors.New("wire authentication not configured")
	}
	if tick <= 0 || len(routes) != m.n && len(routes) != 1 {
		return errors.New("invalid scheduler or route configuration")
	}
	route := func(j int) *net.UDPAddr {
		if len(routes) == 1 {
			return routes[0]
		}
		return routes[j]
	}
	if err := conn.SetReadDeadline(time.Time{}); err != nil {
		return err
	}
	ctx, cancel := context.WithCancel(ctx)
	var wg sync.WaitGroup
	defer wg.Wait()
	defer cancel()
	context.AfterFunc(ctx, func() { _ = conn.SetReadDeadline(time.Now()) })
	incoming := make(chan MultiKeyFrame, 4096)
	failed := make(chan error, 1)
	wg.Go(func() {
		buf := make([]byte, 2048)
		for {
			size, src, err := conn.ReadFromUDP(buf)
			if err != nil {
				if ctx.Err() == nil {
					failed <- err
				}
				return
			}
			m.Wire.Received.Add(1)
			if size < mkHeaderSize+WireTagSize || size > MKMaxDatagram {
				m.Wire.Rejected.Add(1)
				continue
			}
			from := int(binary.BigEndian.Uint16(buf[3:]))
			payload, ok := m.auth.open(from, buf[:size])
			if !ok {
				m.Wire.AuthRejected.Add(1)
				continue
			}
			f, err := ValidateMultiKeyZeroTimeFrame(payload, m.n, m.keys)
			if err != nil || int(f.To) != m.id || src.Port != route(from).Port || !src.IP.Equal(route(from).IP) {
				m.Wire.Rejected.Add(1)
				continue
			}
			select {
			case incoming <- f:
			case <-ctx.Done():
				return
			}
		}
	})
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
			m.Wire.Datagrams.Add(1)
			// A refused send (ENOBUFS on a loopback burst) is an ordinary
			// loss healed by the next cumulative frame.
			if _, err = conn.WriteToUDP(m.auth.seal(int(f.To), b), route(int(f.To))); err != nil {
				m.Wire.SendErrors.Add(1)
				continue
			}
			m.Wire.Bytes.Add(int64(len(b) + WireTagSize))
		}
	}
}
