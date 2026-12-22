package field

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"slices"
)

// Non-repudiable write-off and zombie reconciliation. Everything an offline
// auditor needs is a public keyring, its own quorum policy M, and signed
// artifacts. No live server, clock or unsigned counter is trusted.

type ReceiptKind uint8

const (
	ReceiptConsume ReceiptKind = 1
	ReceiptRelease ReceiptKind = 2
)

const (
	domainReceipt    = "conservation-field/receipt/v1\x00"
	domainGenesis    = "conservation-field/genesis/v1\x00"
	domainContingent = "conservation-field/contingent/v1\x00"
	domainFence      = "conservation-field/fence/v1\x00"
	domainSend       = "conservation-field/send-proof/v1\x00"
	domainCloseout   = "conservation-field/closeout/v1\x00"
)

var (
	ErrSignature = errors.New("invalid Ed25519 signature")
	ErrChain     = errors.New("broken or replayed receipt hash chain")
	ErrQuorum    = errors.New("fence/closeout quorum not met by distinct valid signers")
	ErrCloseout  = errors.New("closeout proof inconsistent with signed evidence")
	ErrZombie    = errors.New("zombie receipts exceed proven capacity")
)

type Hash = [32]byte

// NodeKeyring holds node and operator public keys; private keys only exist in
// the issuing keyring and are stripped by Public().
type NodeKeyring struct {
	Nodes, Operators       []ed25519.PublicKey
	nodePriv, operatorPriv []ed25519.PrivateKey
}

func NewNodeKeyring(nodes, operators int) (*NodeKeyring, error) {
	k := &NodeKeyring{}
	for range nodes {
		pub, priv, err := ed25519.GenerateKey(nil)
		if err != nil {
			return nil, err
		}
		k.Nodes, k.nodePriv = append(k.Nodes, pub), append(k.nodePriv, priv)
	}
	for range operators {
		pub, priv, err := ed25519.GenerateKey(nil)
		if err != nil {
			return nil, err
		}
		k.Operators, k.operatorPriv = append(k.Operators, pub), append(k.operatorPriv, priv)
	}
	return k, nil
}
func (k *NodeKeyring) Public() *NodeKeyring {
	return &NodeKeyring{Nodes: slices.Clone(k.Nodes), Operators: slices.Clone(k.Operators)}
}
func (k *NodeKeyring) node(id uint32) (ed25519.PublicKey, bool) {
	if int(id) >= len(k.Nodes) || len(k.Nodes[id]) != ed25519.PublicKeySize {
		return nil, false
	}
	return k.Nodes[id], true
}
func verifySig(pub ed25519.PublicKey, msg, sig []byte) bool {
	return len(pub) == ed25519.PublicKeySize && len(sig) == ed25519.SignatureSize && ed25519.Verify(pub, msg, sig)
}

// SignedReceipt is one hash-chained ledger entry signed by its node.
type SignedReceipt struct {
	Kind      ReceiptKind
	NodeID    uint32
	Epoch     uint64
	KeyID     uint32
	OrderID   uint64
	Qty       uint64
	LedgerSeq uint64
	PrevHash  Hash
	Sig       []byte
}

func (r SignedReceipt) SigningBytes() []byte {
	b := append([]byte(nil), domainReceipt...)
	b = append(b, byte(r.Kind))
	b = binary.BigEndian.AppendUint32(b, r.NodeID)
	b = binary.BigEndian.AppendUint64(b, r.Epoch)
	b = binary.BigEndian.AppendUint32(b, r.KeyID)
	b = binary.BigEndian.AppendUint64(b, r.OrderID)
	b = binary.BigEndian.AppendUint64(b, r.Qty)
	b = binary.BigEndian.AppendUint64(b, r.LedgerSeq)
	return append(b, r.PrevHash[:]...)
}
func (r SignedReceipt) Hash() Hash { return sha256.Sum256(r.SigningBytes()) }

func GenesisHash(node uint32, epoch uint64) Hash {
	b := binary.BigEndian.AppendUint32([]byte(domainGenesis), node)
	return sha256.Sum256(binary.BigEndian.AppendUint64(b, epoch))
}

// ContingentGenesis roots the recipient's dedicated chain of contingent sales
// made against one fence, so the auditor can verify it from its first link.
func ContingentGenesis(fence Hash, recipient uint32) Hash {
	b := append([]byte(domainContingent), fence[:]...)
	return sha256.Sum256(binary.BigEndian.AppendUint32(b, recipient))
}

// ReceiptChain is the signer side of a node's ledger.
type ReceiptChain struct {
	NodeID   uint32
	Epoch    uint64
	Seq      uint64
	Tip      Hash
	Receipts []SignedReceipt
	priv     ed25519.PrivateKey
}

func (k *NodeKeyring) NewChain(node uint32, epoch uint64) *ReceiptChain {
	return &ReceiptChain{NodeID: node, Epoch: epoch, Tip: GenesisHash(node, epoch), priv: k.nodePriv[node]}
}
func (k *NodeKeyring) NewContingentChain(fence Hash, recipient uint32, epoch uint64) *ReceiptChain {
	return &ReceiptChain{NodeID: recipient, Epoch: epoch, Tip: ContingentGenesis(fence, recipient), priv: k.nodePriv[recipient]}
}
func (c *ReceiptChain) Append(kind ReceiptKind, keyID uint32, order, qty uint64) SignedReceipt {
	c.Seq++
	r := SignedReceipt{Kind: kind, NodeID: c.NodeID, Epoch: c.Epoch, KeyID: keyID, OrderID: order, Qty: qty, LedgerSeq: c.Seq, PrevHash: c.Tip}
	r.Sig = ed25519.Sign(c.priv, r.SigningBytes())
	c.Tip = r.Hash()
	c.Receipts = append(c.Receipts, r)
	return r
}

type chainOrder struct {
	key      uint32
	qty, seq uint64
	released bool
}

// chainVerifier replays receipts: signature, identity, sequence, link, and the
// dual-monotone lifecycle (a release must match an unreleased consume).
type chainVerifier struct {
	pub                ed25519.PublicKey
	node               uint32
	epoch, seq         uint64
	tip                Hash
	consumed, returned map[uint32]uint64
	orders             map[uint64]*chainOrder
	sigs               int
}

func newChainVerifier(pub ed25519.PublicKey, node uint32, epoch uint64, genesis Hash) *chainVerifier {
	return &chainVerifier{pub: pub, node: node, epoch: epoch, tip: genesis, consumed: map[uint32]uint64{}, returned: map[uint32]uint64{}, orders: map[uint64]*chainOrder{}}
}
func (v *chainVerifier) apply(i int, r SignedReceipt) error {
	if r.NodeID != v.node || r.Epoch != v.epoch {
		return fmt.Errorf("%w: receipt %d identity (node %d epoch %d) != (%d, %d)", ErrChain, i, r.NodeID, r.Epoch, v.node, v.epoch)
	}
	if !verifySig(v.pub, r.SigningBytes(), r.Sig) {
		return fmt.Errorf("%w: receipt %d (seq %d order %d)", ErrSignature, i, r.LedgerSeq, r.OrderID)
	}
	if r.LedgerSeq != v.seq+1 || r.PrevHash != v.tip {
		return fmt.Errorf("%w: receipt %d seq %d does not link to seq %d", ErrChain, i, r.LedgerSeq, v.seq)
	}
	if r.Qty == 0 || r.OrderID == 0 {
		return fmt.Errorf("%w: receipt %d empty", ErrChain, i)
	}
	switch r.Kind {
	case ReceiptConsume:
		if v.orders[r.OrderID] != nil {
			return fmt.Errorf("%w: receipt %d replays order %d", ErrChain, i, r.OrderID)
		}
		v.orders[r.OrderID] = &chainOrder{key: r.KeyID, qty: r.Qty, seq: r.LedgerSeq}
		v.consumed[r.KeyID] += r.Qty
	case ReceiptRelease:
		o := v.orders[r.OrderID]
		if o == nil || o.released || o.key != r.KeyID || o.qty != r.Qty {
			return fmt.Errorf("%w: receipt %d releases unknown, released or mismatched order %d", ErrChain, i, r.OrderID)
		}
		o.released = true
		v.returned[r.KeyID] += r.Qty
	default:
		return fmt.Errorf("%w: receipt %d kind %d", ErrChain, i, r.Kind)
	}
	v.seq = r.LedgerSeq
	v.tip = r.Hash()
	v.sigs++
	return nil
}
func (v *chainVerifier) applyAll(rs []SignedReceipt) error {
	for i, r := range rs {
		if err := v.apply(i, r); err != nil {
			return err
		}
	}
	return nil
}

// VerifyReceiptChain verifies a node's chain from genesis.
func VerifyReceiptChain(kr *NodeKeyring, node uint32, epoch uint64, rs []SignedReceipt) (consumed, returned map[uint32]uint64, tip Hash, err error) {
	pub, ok := kr.node(node)
	if !ok {
		return nil, nil, Hash{}, ErrSignature
	}
	v := newChainVerifier(pub, node, epoch, GenesisHash(node, epoch))
	if err = v.applyAll(rs); err != nil {
		return nil, nil, Hash{}, err
	}
	return v.consumed, v.returned, v.tip, nil
}

type QuorumSig struct {
	Signer uint32
	Sig    []byte
}

// verifyQuorum requires at least m distinct known operators. Any unknown,
// duplicate or invalid signature rejects the whole artifact. m is the
// auditor's own policy, never a number carried inside the artifact.
func verifyQuorum(ops []ed25519.PublicKey, msg []byte, sigs []QuorumSig, m int) (int, error) {
	if m < 1 || m > len(ops) {
		return 0, ErrQuorum
	}
	seen := map[uint32]bool{}
	for _, s := range sigs {
		if int(s.Signer) >= len(ops) || seen[s.Signer] {
			return 0, fmt.Errorf("%w: unknown or duplicate signer %d", ErrQuorum, s.Signer)
		}
		if !verifySig(ops[s.Signer], msg, s.Sig) {
			return 0, fmt.Errorf("%w: operator %d", ErrSignature, s.Signer)
		}
		seen[s.Signer] = true
	}
	if len(seen) < m {
		return 0, fmt.Errorf("%w: %d of required %d", ErrQuorum, len(seen), m)
	}
	return len(seen), nil
}
func (k *NodeKeyring) quorumSign(msg []byte, signers []int) []QuorumSig {
	var out []QuorumSig
	for _, s := range signers {
		out = append(out, QuorumSig{uint32(s), ed25519.Sign(k.operatorPriv[s], msg)})
	}
	return out
}

// SignedFenceTombstone permanently retires (NodeID, Epoch). WitnessSeq and
// WitnessTip pin the last receipt the quorum observed; anything later is the
// dark window.
type SignedFenceTombstone struct {
	NodeID     uint32
	Epoch      uint64
	WitnessSeq uint64
	WitnessTip Hash
	Sigs       []QuorumSig
}

func (f SignedFenceTombstone) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32([]byte(domainFence), f.NodeID)
	b = binary.BigEndian.AppendUint64(b, f.Epoch)
	b = binary.BigEndian.AppendUint64(b, f.WitnessSeq)
	return append(b, f.WitnessTip[:]...)
}
func (f SignedFenceTombstone) Hash() Hash { return sha256.Sum256(f.SigningBytes()) }
func (k *NodeKeyring) SignFence(f SignedFenceTombstone, signers ...int) SignedFenceTombstone {
	f.Sigs = k.quorumSign(f.SigningBytes(), signers)
	return f
}
func VerifyFence(kr *NodeKeyring, m int, f SignedFenceTombstone) error {
	_, err := verifyQuorum(kr.Operators, f.SigningBytes(), f.Sigs, m)
	return err
}

// SignedSendProof: the surviving peer Signer attests a cumulative edge counter
// with the dead node. ToDead: Signer sent Cumulative to the dead node.
// FromDead: Signer received Cumulative from the dead node.
type SignedSendProof struct {
	Signer, Dead, KeyID uint32
	Epoch               uint64
	ToDead              bool
	Cumulative          uint64
	Sig                 []byte
}

func (p SignedSendProof) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32([]byte(domainSend), p.Signer)
	b = binary.BigEndian.AppendUint32(b, p.Dead)
	b = binary.BigEndian.AppendUint32(b, p.KeyID)
	b = binary.BigEndian.AppendUint64(b, p.Epoch)
	if p.ToDead {
		b = append(b, 1)
	} else {
		b = append(b, 0)
	}
	return binary.BigEndian.AppendUint64(b, p.Cumulative)
}
func (k *NodeKeyring) SignSendProof(p SignedSendProof) SignedSendProof {
	p.Sig = ed25519.Sign(k.nodePriv[p.Signer], p.SigningBytes())
	return p
}

// SignedCloseoutProof seals one key of a fenced node. Final means the quorum
// asserts sales provably stopped at FinalSeq (no dark window).
type SignedCloseoutProof struct {
	NodeID                                 uint32
	Epoch                                  uint64
	KeyID, N                               uint32
	Initial                                uint64
	FinalConsumed, FinalReturned, FinalSeq uint64
	ChainTipHash, FenceHash                Hash
	Final                                  bool
	ExposureBound                          uint64
	SendProofs                             []SignedSendProof
	Sigs                                   []QuorumSig
}

func (c SignedCloseoutProof) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32([]byte(domainCloseout), c.NodeID)
	b = binary.BigEndian.AppendUint64(b, c.Epoch)
	b = binary.BigEndian.AppendUint32(b, c.KeyID)
	b = binary.BigEndian.AppendUint32(b, c.N)
	for _, v := range [...]uint64{c.Initial, c.FinalConsumed, c.FinalReturned, c.FinalSeq, c.ExposureBound} {
		b = binary.BigEndian.AppendUint64(b, v)
	}
	b = append(b, c.ChainTipHash[:]...)
	b = append(b, c.FenceHash[:]...)
	if c.Final {
		b = append(b, 1)
	} else {
		b = append(b, 0)
	}
	b = binary.BigEndian.AppendUint32(b, uint32(len(c.SendProofs)))
	for _, p := range c.SendProofs {
		h := sha256.Sum256(append(p.SigningBytes(), p.Sig...))
		b = append(b, h[:]...)
	}
	return b
}
func (k *NodeKeyring) SignCloseout(c SignedCloseoutProof, signers ...int) SignedCloseoutProof {
	c.Sigs = k.quorumSign(c.SigningBytes(), signers)
	return c
}

type CloseoutAudit struct {
	Upper, Remaining, ExposureBound, ExactSafeReissue uint64
	ToDead, FromDead                                  uint64
	Final                                             bool
	VerifiedSignatures                                int
}

// VerifyCloseout checks fence quorum, closeout quorum, every peer-signed edge
// counter and the node-signed witnessed chain, then derives
// Remaining = Initial + sum(ToDead) - sum(FromDead) - FinalConsumed + FinalReturned.
// ExactSafeReissue is Remaining when Final, otherwise 0 (ExposureBound units
// may only be reissued contingently).
func VerifyCloseout(kr *NodeKeyring, m int, fence SignedFenceTombstone, c SignedCloseoutProof, witnessed []SignedReceipt) (CloseoutAudit, *chainVerifier, error) {
	var a CloseoutAudit
	nf, err := verifyQuorum(kr.Operators, fence.SigningBytes(), fence.Sigs, m)
	if err != nil {
		return a, nil, fmt.Errorf("fence: %w", err)
	}
	nc, err := verifyQuorum(kr.Operators, c.SigningBytes(), c.Sigs, m)
	if err != nil {
		return a, nil, fmt.Errorf("closeout: %w", err)
	}
	if c.NodeID != fence.NodeID || c.Epoch != fence.Epoch || c.FenceHash != fence.Hash() || c.FinalSeq != fence.WitnessSeq || c.ChainTipHash != fence.WitnessTip || int(c.N) > len(kr.Nodes) || c.NodeID >= c.N {
		return a, nil, fmt.Errorf("%w: closeout not bound to fence", ErrCloseout)
	}
	to := map[uint32]bool{}
	from := map[uint32]bool{}
	for i, p := range c.SendProofs {
		pub, ok := kr.node(p.Signer)
		if !ok || p.Signer == c.NodeID || p.Signer >= c.N || p.Dead != c.NodeID || p.KeyID != c.KeyID || p.Epoch != c.Epoch || !verifySig(pub, p.SigningBytes(), p.Sig) {
			return a, nil, fmt.Errorf("%w: send proof %d", ErrSignature, i)
		}
		seen := from
		if p.ToDead {
			seen, a.ToDead = to, a.ToDead+p.Cumulative
		} else {
			a.FromDead += p.Cumulative
		}
		if seen[p.Signer] {
			return a, nil, fmt.Errorf("%w: duplicate send proof from %d", ErrCloseout, p.Signer)
		}
		seen[p.Signer] = true
	}
	// A missing FromDead proof would inflate Remaining, so every survivor must attest.
	if len(from) != int(c.N)-1 || len(to) != int(c.N)-1 {
		return a, nil, fmt.Errorf("%w: need ToDead and FromDead proofs from all %d survivors", ErrCloseout, c.N-1)
	}
	pub, ok := kr.node(c.NodeID)
	if !ok {
		return a, nil, ErrSignature
	}
	v := newChainVerifier(pub, c.NodeID, c.Epoch, GenesisHash(c.NodeID, c.Epoch))
	if err := v.applyAll(witnessed); err != nil {
		return a, nil, fmt.Errorf("witnessed chain: %w", err)
	}
	if v.seq != c.FinalSeq || v.tip != c.ChainTipHash || v.consumed[c.KeyID] != c.FinalConsumed || v.returned[c.KeyID] != c.FinalReturned {
		return a, nil, fmt.Errorf("%w: FinalConsumed/FinalReturned/FinalSeq/ChainTip disagree with node-signed receipts", ErrCloseout)
	}
	a.Upper = c.Initial + a.ToDead
	if a.FromDead > a.Upper || c.FinalConsumed > a.Upper-a.FromDead+c.FinalReturned {
		return a, nil, fmt.Errorf("%w: signed counters imply negative stock", ErrCloseout)
	}
	a.Upper -= a.FromDead
	a.Remaining = a.Upper - c.FinalConsumed + c.FinalReturned
	if c.ExposureBound > a.Remaining || c.Final && c.ExposureBound != 0 {
		return a, nil, fmt.Errorf("%w: exposure bound", ErrCloseout)
	}
	a.ExposureBound, a.Final = c.ExposureBound, c.Final
	if c.Final {
		a.ExactSafeReissue = a.Remaining
	}
	a.VerifiedSignatures = nf + nc + len(c.SendProofs) + v.sigs
	return a, v, nil
}

type ZombieAudit struct {
	CloseoutAudit
	DarkConsumed, DarkReturned uint64
	ZombieNet                  int64 // dark consumed - dark returned
	ContingentUsed             uint64
	Overlap                    uint64
	Compensation               []CompensationContract
	PostAuditSafeReissue       uint64
}

// ContingentSales is the recipient's dedicated chain of sales drawn from the
// ExposureBound contingent reissue for one fence.
type ContingentSales struct {
	Recipient uint32
	Epoch     uint64
	Receipts  []SignedReceipt
}

// AuditZombieResurrection verifies a resurrected, never-fenced zombie's
// dark-window receipts (which must continue the sealed chain exactly at
// FinalSeq/ChainTipHash), the recipient's contingent chain, and returns the
// proven overlap and the zombie Order IDs that the Compensation Contract must
// cover. The overlap is attributed to the latest unreleased dark consumes.
func AuditZombieResurrection(kr *NodeKeyring, m int, fence SignedFenceTombstone, c SignedCloseoutProof, witnessed, dark []SignedReceipt, sales ContingentSales) (ZombieAudit, error) {
	var z ZombieAudit
	base, v, err := VerifyCloseout(kr, m, fence, c, witnessed)
	if err != nil {
		return z, err
	}
	z.CloseoutAudit = base
	if err := v.applyAll(dark); err != nil {
		return z, fmt.Errorf("dark window: %w", err)
	}
	if c.Final && len(dark) > 0 {
		return z, fmt.Errorf("%w: node-signed receipts after a Final closeout", ErrCloseout)
	}
	z.DarkConsumed = v.consumed[c.KeyID] - c.FinalConsumed
	z.DarkReturned = v.returned[c.KeyID] - c.FinalReturned
	z.ZombieNet = int64(z.DarkConsumed) - int64(z.DarkReturned)
	if z.ZombieNet > int64(base.Remaining) {
		return z, fmt.Errorf("%w: zombie net %d > remaining %d", ErrZombie, z.ZombieNet, base.Remaining)
	}
	pub, ok := kr.node(sales.Recipient)
	if !ok || sales.Recipient == c.NodeID {
		return z, ErrSignature
	}
	cv := newChainVerifier(pub, sales.Recipient, sales.Epoch, ContingentGenesis(fence.Hash(), sales.Recipient))
	if err := cv.applyAll(sales.Receipts); err != nil {
		return z, fmt.Errorf("contingent chain: %w", err)
	}
	for _, r := range sales.Receipts {
		if r.KeyID != c.KeyID {
			return z, fmt.Errorf("%w: contingent sale on key %d", ErrCloseout, r.KeyID)
		}
	}
	z.ContingentUsed = cv.consumed[c.KeyID] - cv.returned[c.KeyID]
	if z.ContingentUsed > base.ExposureBound {
		return z, fmt.Errorf("%w: contingent use %d > exposure %d", ErrCloseout, z.ContingentUsed, base.ExposureBound)
	}
	// True capacity after the checkpoint is Remaining; zombie and contingent
	// sales both drew on it.
	if over := int64(z.ContingentUsed) + z.ZombieNet - int64(base.Remaining); over > 0 {
		z.Overlap = uint64(over)
	}
	if z.Overlap > base.ExposureBound {
		return z, fmt.Errorf("%w: overlap %d > exposure %d", ErrZombie, z.Overlap, base.ExposureBound)
	}
	left := z.Overlap
	for i := len(dark) - 1; i >= 0 && left > 0; i-- {
		r := dark[i]
		if o := v.orders[r.OrderID]; r.Kind != ReceiptConsume || r.KeyID != c.KeyID || o.released {
			continue
		}
		units := min(left, r.Qty)
		z.Compensation = append(z.Compensation, CompensationContract{int64(r.OrderID), int64(units)})
		left -= units
	}
	if left != 0 {
		return z, fmt.Errorf("%w: overlap not attributable to signed zombie orders", ErrZombie)
	}
	if rest := int64(base.Remaining) - z.ZombieNet - int64(z.ContingentUsed); rest > 0 {
		z.PostAuditSafeReissue = uint64(rest)
	}
	z.VerifiedSignatures = base.VerifiedSignatures + len(dark) + cv.sigs
	return z, nil
}
