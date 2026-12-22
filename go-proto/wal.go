package field

import (
	"encoding/binary"
	"errors"
	"fmt"
	"hash/crc32"
	"io"
	"os"
	"path/filepath"
)

type SyncMode int

const (
	ModePerOpSync SyncMode = iota
	ModeGroupCommit
)

// BarrierMode selects the durability primitive behind every WAL flush. SyncMode
// already names the batching policy (per-op vs group commit), so the flush
// primitive is a separate, orthogonal knob.
//
// On darwin os.File.Sync is implemented with fcntl(F_FULLFSYNC), so the zero
// value keeps the exact behaviour of earlier builds. SyncFsync issues a raw
// fsync(2), which on macOS only hands data to the drive and does not flush the
// drive's volatile cache.
type BarrierMode int

const (
	SyncFullFsync BarrierMode = iota
	SyncFsync
)

func (m BarrierMode) valid() bool { return m == SyncFullFsync || m == SyncFsync }
func (m BarrierMode) String() string {
	if m == SyncFsync {
		return "fsync(2)"
	}
	return fullFsyncName
}
func syncFile(f *os.File, m BarrierMode) error {
	if m == SyncFsync {
		return plainFsync(f)
	}
	return fullFsync(f)
}

// Fixed width frames. The CRC covers the tag as well as every payload word.
// Every synced batch ends with a RecordCommit trailer; replay applies a batch
// only after its trailer verifies, so a torn group commit vanishes whole.
const (
	RecordEpoch      int64 = iota + 1
	RecordConsume          // order, delta, cumulative consumption
	RecordSent             // peer, cumulative debit
	RecordReceipt          // durable evidence only, never a live credit on ordinary restart
	RecordWriteOff         // dead, generation, local receipt, upper, checkpoint, minted, contingent, final
	RecordContingent       // dead, order, delta
	RecordSeal
	RecordCompensate // dead, order, units
	RecordSettlement // dead, final sales, overlap
	RecordCommit     // batch trailer: record count, CRC32 of the batch's frames
)

type record struct{ Kind, A, B, C, D, E, F, G, H int64 }

const frameSize = 9*8 + 4

func (r record) appendTo(buf []byte) []byte {
	start := len(buf)
	for _, v := range [...]int64{r.Kind, r.A, r.B, r.C, r.D, r.E, r.F, r.G, r.H} {
		buf = binary.LittleEndian.AppendUint64(buf, uint64(v))
	}
	return binary.LittleEndian.AppendUint32(buf, crc32.ChecksumIEEE(buf[start:]))
}

type Sale struct{ OrderID, Delta int64 }
type Ledger struct {
	ID, N                    int
	Initial, Epoch, Consumed int64
	Sent, Witness            []int64
	Orders                   map[int64]int64
	Sales                    []Sale
	Contracts                map[int]*Contract
	Sealed                   bool
	// Seq counts applied records; signed receipts bind to it.
	Seq    int64
	signer *receiptSigner
}

func newLedger(id, n int, initial int64) Ledger {
	return Ledger{ID: id, N: n, Initial: initial, Sent: make([]int64, n), Witness: make([]int64, n), Orders: make(map[int64]int64), Contracts: make(map[int]*Contract)}
}

var errCorrupt = errors.New("invalid WAL record")

func (l *Ledger) apply(r record) error {
	j := int(r.A)
	switch r.Kind {
	case RecordEpoch:
		if r.A != l.Epoch+1 || r.B != int64(l.ID) || r.C != int64(l.N) || r.D != l.Initial {
			return errCorrupt
		}
		l.Epoch = r.A
		l.signer.rotate(uint64(r.A))
	case RecordConsume:
		if l.Sealed || r.A <= 0 || r.B <= 0 || r.C <= l.Consumed || r.C != l.Consumed+r.B || l.Orders[r.A] != 0 {
			return errCorrupt
		}
		l.Orders[r.A] = r.B
		l.Sales = append(l.Sales, Sale{r.A, r.B})
		l.Consumed = r.C
		l.signer.sign(ReceiptConsume, 0, uint64(r.A), uint64(r.B), uint64(l.Seq+1))
	case RecordSent, RecordReceipt:
		if j < 0 || j >= l.N || j == l.ID || l.Sealed || l.Contracts[j] != nil {
			return errCorrupt
		}
		row := l.Sent
		if r.Kind == RecordReceipt {
			row = l.Witness
		}
		if r.B <= row[j] {
			return errCorrupt
		}
		row[j] = r.B
	case RecordSeal:
		if l.Sealed {
			return errCorrupt
		}
		l.Sealed = true
	default:
		if err := l.applyContract(r); err != nil {
			return err
		}
	}
	l.Seq++
	return nil
}

// AuditWAL is read-only. Only the owner opening the WAL can truncate a short tail.
func AuditWAL(dir string, id, n int, initial int64) (Ledger, error) {
	f, err := os.Open(filepath.Join(dir, "ledger.wal"))
	if err != nil {
		return Ledger{}, err
	}
	defer f.Close()
	return replay(f, newLedger(id, n, initial), false, SyncFullFsync)
}
func decodeFrame(b []byte) (record, bool) {
	var r record
	if crc32.ChecksumIEEE(b[:frameSize-4]) != binary.LittleEndian.Uint32(b[frameSize-4:]) {
		return r, false
	}
	for k, p := range []*int64{&r.Kind, &r.A, &r.B, &r.C, &r.D, &r.E, &r.F, &r.G, &r.H} {
		*p = int64(binary.LittleEndian.Uint64(b[k*8:]))
	}
	return r, true
}

// replay applies committed batches only. A bad frame followed by any valid
// commit trailer lies inside an acknowledged batch and is corruption. Anything
// after the last trailer (a partial frame, whole but uncommitted frames, or
// zeroed sectors) was never acknowledged and is truncated by the owner.
func replay(f *os.File, l Ledger, repair bool, barrier BarrierMode) (Ledger, error) {
	data, err := io.ReadAll(f)
	if err != nil {
		return l, err
	}
	committed, batchStart, off := 0, 0, 0
	var batch []record
	for ; off+frameSize <= len(data); off += frameSize {
		r, ok := decodeFrame(data[off : off+frameSize])
		if !ok {
			break
		}
		if r.Kind != RecordCommit {
			batch = append(batch, r)
			continue
		}
		if r.A != int64(len(batch)) || r.B != int64(crc32.ChecksumIEEE(data[batchStart:off])) {
			return l, fmt.Errorf("WAL commit at %d: %w", off, errCorrupt)
		}
		for _, b := range batch {
			if err := l.apply(b); err != nil {
				return l, fmt.Errorf("WAL offset %d: %w", off, err)
			}
		}
		batch = batch[:0]
		committed = off + frameSize
		batchStart = committed
	}
	if off+frameSize <= len(data) {
		for scan := off + frameSize; scan+frameSize <= len(data); scan += frameSize {
			if r, ok := decodeFrame(data[scan : scan+frameSize]); ok && r.Kind == RecordCommit {
				return l, fmt.Errorf("WAL CRC at %d inside committed batch: %w", off, errCorrupt)
			}
		}
	}
	if committed == len(data) || !repair {
		return l, nil
	}
	if err := f.Truncate(int64(committed)); err != nil {
		return l, err
	}
	return l, syncFile(f, barrier)
}

type wal struct {
	file    *os.File
	mode    SyncMode
	barrier BarrierMode
	syncs   int64
}

func openWAL(c Config, l Ledger) (*wal, Ledger, error) { return openWALWithSyncMode(c, l, c.Barrier) }
func openWALWithSyncMode(c Config, l Ledger, barrier BarrierMode) (*wal, Ledger, error) {
	if !barrier.valid() {
		return nil, l, errors.New("invalid WAL barrier mode")
	}
	flags := os.O_RDWR | os.O_APPEND
	if c.Bootstrap {
		if err := os.MkdirAll(c.Dir, 0700); err != nil {
			return nil, l, err
		}
		flags |= os.O_CREATE | os.O_EXCL
	}
	f, err := os.OpenFile(filepath.Join(c.Dir, "ledger.wal"), flags, 0600)
	if err != nil {
		return nil, l, err
	}
	w := &wal{file: f, mode: c.Mode, barrier: barrier}
	if c.Bootstrap {
		err = syncDir(c.Dir, barrier)
	} else {
		l, err = replay(f, l, true, barrier)
		if err == nil && l.Epoch == 0 {
			err = errCorrupt
		}
	}
	if err == nil {
		r := record{Kind: RecordEpoch, A: l.Epoch + 1, B: int64(l.ID), C: int64(l.N), D: l.Initial}
		if err = l.apply(r); err == nil {
			err = w.commit([]record{r})
		}
	}
	if err != nil {
		f.Close()
		return nil, l, err
	}
	return w, l, nil
}
func (w *wal) commit(records []record) error {
	for len(records) > 0 {
		n := len(records)
		if w.mode == ModePerOpSync {
			n = 1
		}
		buf := make([]byte, 0, (n+1)*frameSize)
		for _, r := range records[:n] {
			buf = r.appendTo(buf)
		}
		buf = record{Kind: RecordCommit, A: int64(n), B: int64(crc32.ChecksumIEEE(buf))}.appendTo(buf)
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

// syncDir makes a newly created WAL's directory entry durable, so a crash
// right after Bootstrap cannot lose the file that later restarts require.
func syncDir(dir string, barrier BarrierMode) error {
	d, err := os.Open(dir)
	if err != nil {
		return err
	}
	if err := syncFile(d, barrier); err != nil {
		d.Close()
		return err
	}
	return d.Close()
}
