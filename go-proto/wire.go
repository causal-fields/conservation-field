package field

import (
	"encoding/binary"
	"errors"
)

const (
	ST = "ST"
	PL = "PL"
)

var ErrWire = errors.New("invalid zero-time packet")

// HintDemand is a fixed-point count per flight. P and AQ are probe identities.
type Packet struct {
	Tag                                         string
	From, To                                    int
	Epoch, Q, S, R, A, C, P, AQ                 int64
	HintID, HintEpoch, HintQ, HintA, HintDemand int64
}

const wireSize = 2 + 4 + 13*8

func (p Packet) valid(n int) bool {
	if (p.Tag != ST && p.Tag != PL) || p.From < 0 || p.To < 0 || p.From >= n || p.To >= n || p.From == p.To || p.Epoch <= 0 || p.Q <= 0 || p.S < 0 || p.R < 0 || p.C < 0 || p.P < 0 || p.AQ < 0 {
		return false
	}
	if p.HintEpoch == 0 {
		return p.HintID == 0 && p.HintQ == 0 && p.HintA == 0 && p.HintDemand == 0
	}
	return p.HintEpoch > 0 && p.HintQ > 0 && p.HintDemand >= 0 && p.HintID >= 0 && p.HintID < int64(n) && int(p.HintID) != p.From && int(p.HintID) != p.To
}
func (p Packet) MarshalBinary() ([]byte, error) {
	if !p.valid(65535) {
		return nil, ErrWire
	}
	b := make([]byte, 0, wireSize)
	b = append(b, p.Tag...)
	b = binary.BigEndian.AppendUint16(b, uint16(p.From))
	b = binary.BigEndian.AppendUint16(b, uint16(p.To))
	for _, v := range [...]int64{p.Epoch, p.Q, p.S, p.R, p.A, p.C, p.P, p.AQ, p.HintID, p.HintEpoch, p.HintQ, p.HintA, p.HintDemand} {
		b = binary.BigEndian.AppendUint64(b, uint64(v))
	}
	return b, nil
}
func ZeroTimeWire(b []byte, n int) (Packet, error) {
	if len(b) != wireSize {
		return Packet{}, ErrWire
	}
	p := Packet{Tag: string(b[:2]), From: int(binary.BigEndian.Uint16(b[2:])), To: int(binary.BigEndian.Uint16(b[4:]))}
	for k, v := range []*int64{&p.Epoch, &p.Q, &p.S, &p.R, &p.A, &p.C, &p.P, &p.AQ, &p.HintID, &p.HintEpoch, &p.HintQ, &p.HintA, &p.HintDemand} {
		*v = int64(binary.BigEndian.Uint64(b[6+k*8:]))
	}
	if !p.valid(n) {
		return Packet{}, ErrWire
	}
	return p, nil
}
