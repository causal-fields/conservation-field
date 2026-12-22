package field

import (
	"crypto/ecdh"
	"crypto/hmac"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"math"
)

const (
	ST = "ST"
	PL = "PL"
)

var ErrWire = errors.New("invalid zero-time packet")

// HintDemand is a fixed-point count per flight. P and AQ are probe identities.
// H=1 marks a sender still healing after reboot: its volatile recv is being
// rebuilt from the peers' cumulative Sent, so its A under-reports.
type Packet struct {
	Tag                                         string
	From, To                                    int
	Epoch, Q, S, R, A, C, P, AQ, H              int64
	HintID, HintEpoch, HintQ, HintA, HintDemand int64
}

const wireSize = 2 + 4 + 14*8

// WireTagSize is the HMAC-SHA256 tag appended to every UDP datagram.
const WireTagSize = sha256.Size

// PacketDatagramSize is the exact authenticated single-key datagram length.
const PacketDatagramSize = wireSize + WireTagSize

func (p Packet) valid(n int) bool {
	if (p.Tag != ST && p.Tag != PL) || p.From < 0 || p.To < 0 || p.From >= n || p.To >= n || p.From == p.To || p.Epoch <= 0 || p.Q <= 0 || p.S < 0 || p.R < 0 || p.C < 0 || p.P < 0 || p.AQ < 0 || (p.H != 0 && p.H != 1) {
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
	b := make([]byte, 0, PacketDatagramSize)
	b = append(b, p.Tag...)
	b = binary.BigEndian.AppendUint16(b, uint16(p.From))
	b = binary.BigEndian.AppendUint16(b, uint16(p.To))
	for _, v := range [...]int64{p.Epoch, p.Q, p.S, p.R, p.A, p.C, p.P, p.AQ, p.H, p.HintID, p.HintEpoch, p.HintQ, p.HintA, p.HintDemand} {
		b = binary.BigEndian.AppendUint64(b, uint64(v))
	}
	return b, nil
}
func ZeroTimeWire(b []byte, n int) (Packet, error) {
	if len(b) != wireSize {
		return Packet{}, ErrWire
	}
	p := Packet{Tag: string(b[:2]), From: int(binary.BigEndian.Uint16(b[2:])), To: int(binary.BigEndian.Uint16(b[4:]))}
	for k, v := range []*int64{&p.Epoch, &p.Q, &p.S, &p.R, &p.A, &p.C, &p.P, &p.AQ, &p.H, &p.HintID, &p.HintEpoch, &p.HintQ, &p.HintA, &p.HintDemand} {
		*v = int64(binary.BigEndian.Uint64(b[6+k*8:]))
	}
	if !p.valid(n) {
		return Packet{}, ErrWire
	}
	return p, nil
}

const wireDomain = "conservation-field/wire/v1\x00"

// wireAuth holds one pairwise HMAC key per peer. The key is derived from the
// static X25519 agreement of both peers and bound to the cluster and the
// unordered pair, so no clock, nonce exchange or coordinator is involved.
// Replays are harmless: every counter on the wire is cumulative and merged
// with max, and epochs are merged monotonically.
type wireAuth struct {
	self int
	keys [][]byte
}

func newWireAuth(cluster string, self int, priv *ecdh.PrivateKey, peers []*ecdh.PublicKey) (*wireAuth, error) {
	if priv == nil || cluster == "" || self < 0 || self >= len(peers) || len(peers) > math.MaxUint16 {
		return nil, errors.New("invalid wire key configuration")
	}
	a := &wireAuth{self: self, keys: make([][]byte, len(peers))}
	for j, pub := range peers {
		if j == self {
			continue
		}
		if pub == nil {
			return nil, errors.New("invalid wire key configuration")
		}
		shared, err := priv.ECDH(pub)
		if err != nil {
			return nil, err
		}
		m := hmac.New(sha256.New, shared)
		m.Write([]byte(wireDomain))
		m.Write(binary.BigEndian.AppendUint32(nil, uint32(len(cluster))))
		m.Write([]byte(cluster))
		m.Write(binary.BigEndian.AppendUint16(nil, uint16(min(self, j))))
		m.Write(binary.BigEndian.AppendUint16(nil, uint16(max(self, j))))
		a.keys[j] = m.Sum(nil)
	}
	return a, nil
}

func (a *wireAuth) tag(peer int, payload []byte) []byte {
	m := hmac.New(sha256.New, a.keys[peer])
	m.Write(payload)
	return m.Sum(nil)
}

// seal appends the tag for the datagram to peer.
func (a *wireAuth) seal(to int, payload []byte) []byte {
	return append(payload, a.tag(to, payload)...)
}

// open authenticates a datagram claiming to come from peer and returns its
// payload. Nothing in the payload is trusted before this succeeds.
func (a *wireAuth) open(from int, b []byte) ([]byte, bool) {
	if from < 0 || from >= len(a.keys) || from == a.self || len(b) < WireTagSize {
		return nil, false
	}
	payload := b[:len(b)-WireTagSize]
	return payload, hmac.Equal(b[len(payload):], a.tag(from, payload))
}
