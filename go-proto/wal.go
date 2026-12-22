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
	case RecordConsume:
		if l.Sealed || r.A <= 0 || r.B <= 0 || r.C <= l.Consumed || r.C != l.Consumed+r.B || l.Orders[r.A] != 0 {
			return errCorrupt
		}
		l.Orders[r.A] = r.B
		l.Sales = append(l.Sales, Sale{r.A, r.B})
		l.Consumed = r.C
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
		return l.applyContract(r)
	}
	return nil
}

// AuditWAL is read-only. Only the owner opening the WAL can truncate a short tail.
func AuditWAL(dir string, id, n int, initial int64) (Ledger, error) {
	f, err := os.Open(filepath.Join(dir, "ledger.wal"))
	if err != nil {
		return Ledger{}, err
	}
	defer f.Close()
	return replay(f, newLedger(id, n, initial), false)
}
func replay(f *os.File, l Ledger, repair bool) (Ledger, error) {
	var buf [frameSize]byte
	for offset := int64(0); ; offset += frameSize {
		_, err := io.ReadFull(f, buf[:])
		if err == io.EOF {
			return l, nil
		}
		if err == io.ErrUnexpectedEOF && repair {
			if err = f.Truncate(offset); err != nil {
				return l, err
			}
			return l, f.Sync()
		}
		if err != nil {
			return l, err
		}
		if crc32.ChecksumIEEE(buf[:frameSize-4]) != binary.LittleEndian.Uint32(buf[frameSize-4:]) {
			return l, fmt.Errorf("WAL CRC at %d", offset)
		}
		var r record
		for k, p := range []*int64{&r.Kind, &r.A, &r.B, &r.C, &r.D, &r.E, &r.F, &r.G, &r.H} {
			*p = int64(binary.LittleEndian.Uint64(buf[k*8:]))
		}
		if err = l.apply(r); err != nil {
			return l, fmt.Errorf("WAL offset %d: %w", offset, err)
		}
	}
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
	if !c.Bootstrap {
		l, err = replay(f, l, true)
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
		buf := make([]byte, 0, n*frameSize)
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
