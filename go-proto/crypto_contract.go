package field

import (
	"crypto/ed25519"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"math"
	"slices"
)

// Non-repudiable write-off and zombie reconciliation. Everything an offline
// auditor needs is a public keyring bound to one ClusterID, its own quorum
// policy, and signed artifacts. No live server, clock or unsigned counter is
// trusted.

type ReceiptKind uint8

const (
	ReceiptConsume ReceiptKind = 1
	ReceiptRelease ReceiptKind = 2
)

const (
	domainReceipt    = "conservation-field/receipt/v2\x00"
	domainGenesis    = "conservation-field/genesis/v2\x00"
	domainContingent = "conservation-field/contingent/v2\x00"
	domainFence      = "conservation-field/fence/v2\x00"
	domainSend       = "conservation-field/send-proof/v2\x00"
	domainCloseout   = "conservation-field/closeout/v2\x00"
)

var (
	ErrSignature = errors.New("invalid Ed25519 signature")
	ErrChain     = errors.New("broken or replayed receipt hash chain")
	ErrQuorum    = errors.New("fence/closeout quorum not met by distinct valid signers")
	ErrCloseout  = errors.New("closeout proof inconsistent with signed evidence")
	ErrZombie    = errors.New("zombie receipts exceed proven capacity")
	ErrCluster   = errors.New("artifact bound to another cluster")
	ErrOverflow  = errors.New("signed counters overflow")
)

type Hash = [32]byte

// domain prefixes every signed message with its purpose and the
// length-delimited cluster, so no artifact verifies under another issuance.
func domain(purpose, cluster string) []byte {
	b := binary.BigEndian.AppendUint32([]byte(purpose), uint32(len(cluster)))
	return append(b, cluster...)
}

func safeAddU64(a, b uint64) (uint64, bool) {
	if b > math.MaxUint64-a {
		return 0, false
	}
	return a + b, true
}

func appendBool(b []byte, v bool) []byte {
	if v {
		return append(b, 1)
	}
	return append(b, 0)
}

// NodeKeyring holds node and operator public keys; private keys only exist in
// the issuing keyring and are stripped by Public().
type NodeKeyring struct {
	ClusterID              string
	Nodes, Operators       []ed25519.PublicKey
	nodePriv, operatorPriv []ed25519.PrivateKey
}

func NewNodeKeyring(cluster string, nodes, operators int) (*NodeKeyring, error) {
	if cluster == "" {
		return nil, ErrCluster
	}
	k := &NodeKeyring{ClusterID: cluster}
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
	return &NodeKeyring{ClusterID: k.ClusterID, Nodes: slices.Clone(k.Nodes), Operators: slices.Clone(k.Operators)}
}

// NodePrivateKey hands a node its own signing key at provisioning time.
func (k *NodeKeyring) NodePrivateKey(id int) ed25519.PrivateKey { return k.nodePriv[id] }

// OperatorPrivateKey hands an operator its own witness key at provisioning time.
func (k *NodeKeyring) OperatorPrivateKey(id int) ed25519.PrivateKey { return k.operatorPriv[id] }

func (k *NodeKeyring) node(id uint32) (ed25519.PublicKey, bool) {
	if int(id) >= len(k.Nodes) || len(k.Nodes[id]) != ed25519.PublicKeySize {
		return nil, false
	}
	return k.Nodes[id], true
}
func verifySig(pub ed25519.PublicKey, msg, sig []byte) bool {
	return len(pub) == ed25519.PublicKeySize && len(sig) == ed25519.SignatureSize && ed25519.Verify(pub, msg, sig)
}

// SignedReceipt is one hash-chained ledger entry signed by its node. LedgerSeq
// is the chain position; WALSeq is the position of the committed WAL record
// that produced it, so a receipt cannot be detached from its durable record.
type SignedReceipt struct {
	Kind      ReceiptKind
	Cluster   string
	NodeID    uint32
	Epoch     uint64
	KeyID     uint32
	OrderID   uint64
	Qty       uint64
	LedgerSeq uint64
	WALSeq    uint64
	PrevHash  Hash
	Sig       []byte
}

func (r SignedReceipt) SigningBytes() []byte {
	b := append(domain(domainReceipt, r.Cluster), byte(r.Kind))
	b = binary.BigEndian.AppendUint32(b, r.NodeID)
	b = binary.BigEndian.AppendUint64(b, r.Epoch)
	b = binary.BigEndian.AppendUint32(b, r.KeyID)
	b = binary.BigEndian.AppendUint64(b, r.OrderID)
	b = binary.BigEndian.AppendUint64(b, r.Qty)
	b = binary.BigEndian.AppendUint64(b, r.LedgerSeq)
	b = binary.BigEndian.AppendUint64(b, r.WALSeq)
	return append(b, r.PrevHash[:]...)
}
func (r SignedReceipt) Hash() Hash { return sha256.Sum256(r.SigningBytes()) }

// EpochCarry links an epoch's chain to everything the node signed before it:
// the previous epoch's tip and the cumulative consumed/returned totals.
// Restarting from a zero carry (amnesia) yields a different genesis.
type EpochCarry struct {
	PrevTip            Hash
	Consumed, Returned uint64
}

func GenesisHash(cluster string, node uint32, epoch uint64, carry EpochCarry) Hash {
	b := binary.BigEndian.AppendUint32(domain(domainGenesis, cluster), node)
	b = binary.BigEndian.AppendUint64(b, epoch)
	b = append(b, carry.PrevTip[:]...)
	b = binary.BigEndian.AppendUint64(b, carry.Consumed)
	return sha256.Sum256(binary.BigEndian.AppendUint64(b, carry.Returned))
}

// ContingentGenesis roots the recipient's dedicated chain of contingent sales
// made against one fence, bound to the recipient incarnation the fence named.
func ContingentGenesis(cluster string, fence Hash, recipient uint32, recipientEpoch uint64) Hash {
	b := append(domain(domainContingent, cluster), fence[:]...)
	b = binary.BigEndian.AppendUint32(b, recipient)
	return sha256.Sum256(binary.BigEndian.AppendUint64(b, recipientEpoch))
}

// ReceiptChain is the signer side of a node's ledger.
type ReceiptChain struct {
	Cluster  string
	NodeID   uint32
	Epoch    uint64
	Seq      uint64
	Tip      Hash
	Receipts []SignedReceipt
	priv     ed25519.PrivateKey
}

func (k *NodeKeyring) NewChain(node uint32, epoch uint64) *ReceiptChain {
	return k.NewChainCarry(node, epoch, EpochCarry{})
}
func (k *NodeKeyring) NewChainCarry(node uint32, epoch uint64, carry EpochCarry) *ReceiptChain {
	return &ReceiptChain{Cluster: k.ClusterID, NodeID: node, Epoch: epoch, Tip: GenesisHash(k.ClusterID, node, epoch, carry), priv: k.nodePriv[node]}
}
func (k *NodeKeyring) NewContingentChain(fence Hash, recipient uint32, epoch uint64) *ReceiptChain {
	return &ReceiptChain{Cluster: k.ClusterID, NodeID: recipient, Epoch: epoch, Tip: ContingentGenesis(k.ClusterID, fence, recipient, epoch), priv: k.nodePriv[recipient]}
}

// Append is for standalone chains whose WAL position equals the chain position.
func (c *ReceiptChain) Append(kind ReceiptKind, keyID uint32, order, qty uint64) SignedReceipt {
	return c.appendAt(kind, keyID, order, qty, c.Seq+1)
}
func (c *ReceiptChain) appendAt(kind ReceiptKind, keyID uint32, order, qty, walSeq uint64) SignedReceipt {
	c.Seq++
	r := SignedReceipt{Kind: kind, Cluster: c.Cluster, NodeID: c.NodeID, Epoch: c.Epoch, KeyID: keyID, OrderID: order, Qty: qty, LedgerSeq: c.Seq, WALSeq: walSeq, PrevHash: c.Tip}
	r.Sig = ed25519.Sign(c.priv, r.SigningBytes())
	c.Tip = r.Hash()
	c.Receipts = append(c.Receipts, r)
	return r
}

// receiptSigner is the runtime chain of a Node. It is driven only by WAL
// apply, so replay after a crash re-signs (Ed25519 is deterministic) exactly
// the receipts the node handed out before, and each epoch's genesis carries
// the previous tip and totals.
type receiptSigner struct {
	cluster            string
	node               uint32
	priv               ed25519.PrivateKey
	chain              *ReceiptChain
	carry              EpochCarry
	consumed, returned uint64
}

func (s *receiptSigner) rotate(epoch uint64) {
	if s == nil {
		return
	}
	if s.chain != nil {
		s.carry = EpochCarry{PrevTip: s.chain.Tip, Consumed: s.consumed, Returned: s.returned}
	}
	s.chain = &ReceiptChain{Cluster: s.cluster, NodeID: s.node, Epoch: epoch, Tip: GenesisHash(s.cluster, s.node, epoch, s.carry), priv: s.priv}
}

// sign never overflows: callers pass quantities already bounded by the
// ledger's int64 cumulative counters.
func (s *receiptSigner) sign(kind ReceiptKind, key uint32, order, qty, walSeq uint64) {
	if s == nil {
		return
	}
	s.chain.appendAt(kind, key, order, qty, walSeq)
	if kind == ReceiptConsume {
		s.consumed += qty
	} else {
		s.returned += qty
	}
}

type chainOrder struct {
	qty, seq uint64
	released bool
}
type orderKey struct {
	order uint64
	key   uint32
}

// chainVerifier replays receipts: cluster, identity, signature, sequence,
// WAL binding, link, and the bi-monotone lifecycle (a release must match one
// unreleased consume of the same (OrderID, KeyID) and quantity).
type chainVerifier struct {
	cluster            string
	pub                ed25519.PublicKey
	node               uint32
	epoch, seq, walSeq uint64
	tip                Hash
	consumed, returned map[uint32]uint64
	orders             map[orderKey]*chainOrder
	sigs               int
}

func newChainVerifier(cluster string, pub ed25519.PublicKey, node uint32, epoch uint64, genesis Hash) *chainVerifier {
	return &chainVerifier{cluster: cluster, pub: pub, node: node, epoch: epoch, tip: genesis, consumed: map[uint32]uint64{}, returned: map[uint32]uint64{}, orders: map[orderKey]*chainOrder{}}
}
func (v *chainVerifier) apply(i int, r SignedReceipt) error {
	if r.Cluster != v.cluster {
		return fmt.Errorf("%w: receipt %d", ErrCluster, i)
	}
	if r.NodeID != v.node || r.Epoch != v.epoch {
		return fmt.Errorf("%w: receipt %d identity (node %d epoch %d) != (%d, %d)", ErrChain, i, r.NodeID, r.Epoch, v.node, v.epoch)
	}
	if !verifySig(v.pub, r.SigningBytes(), r.Sig) {
		return fmt.Errorf("%w: receipt %d (seq %d order %d)", ErrSignature, i, r.LedgerSeq, r.OrderID)
	}
	if r.LedgerSeq != v.seq+1 || r.PrevHash != v.tip || r.WALSeq <= v.walSeq {
		return fmt.Errorf("%w: receipt %d seq %d does not link to seq %d", ErrChain, i, r.LedgerSeq, v.seq)
	}
	if r.Qty == 0 || r.OrderID == 0 {
		return fmt.Errorf("%w: receipt %d empty", ErrChain, i)
	}
	k := orderKey{r.OrderID, r.KeyID}
	switch r.Kind {
	case ReceiptConsume:
		if v.orders[k] != nil {
			return fmt.Errorf("%w: receipt %d replays order %d", ErrChain, i, r.OrderID)
		}
		sum, ok := safeAddU64(v.consumed[r.KeyID], r.Qty)
		if !ok {
			return fmt.Errorf("%w: receipt %d consumed total", ErrOverflow, i)
		}
		v.orders[k] = &chainOrder{qty: r.Qty, seq: r.LedgerSeq}
		v.consumed[r.KeyID] = sum
	case ReceiptRelease:
		o := v.orders[k]
		if o == nil || o.released || o.qty != r.Qty {
			return fmt.Errorf("%w: receipt %d releases unknown, released or mismatched order %d", ErrChain, i, r.OrderID)
		}
		o.released = true
		// returned <= consumed holds per key, since each release matches one consume.
		v.returned[r.KeyID] += r.Qty
	default:
		return fmt.Errorf("%w: receipt %d kind %d", ErrChain, i, r.Kind)
	}
	v.seq, v.walSeq = r.LedgerSeq, r.WALSeq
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

// VerifyReceiptChain verifies a node's first-epoch chain from genesis.
func VerifyReceiptChain(kr *NodeKeyring, node uint32, epoch uint64, rs []SignedReceipt) (consumed, returned map[uint32]uint64, tip Hash, err error) {
	return VerifyReceiptChainCarry(kr, node, epoch, EpochCarry{}, rs)
}

// VerifyReceiptChainCarry verifies one epoch of a node's chain whose genesis
// commits to the previous epoch's tip and totals.
func VerifyReceiptChainCarry(kr *NodeKeyring, node uint32, epoch uint64, carry EpochCarry, rs []SignedReceipt) (consumed, returned map[uint32]uint64, tip Hash, err error) {
	pub, ok := kr.node(node)
	if !ok {
		return nil, nil, Hash{}, ErrSignature
	}
	v := newChainVerifier(kr.ClusterID, pub, node, epoch, GenesisHash(kr.ClusterID, node, epoch, carry))
	if err = v.applyAll(rs); err != nil {
		return nil, nil, Hash{}, err
	}
	return v.consumed, v.returned, v.tip, nil
}

type QuorumSig struct {
	Signer uint32
	Sig    []byte
}

// Quorum is the verifier's own acceptance policy, never a number carried
// inside an artifact. Two quorums of a strict majority always intersect, so
// two conflicting artifacts need an honest signer to sign both. Byzantine
// requires M > 2n/3, so any two quorums share more than n/3 signers.
type Quorum struct {
	M         int
	Byzantine bool
}

func (q Quorum) valid(n int) bool {
	if q.M < 1 || q.M > n {
		return false
	}
	if q.Byzantine {
		return 3*q.M > 2*n
	}
	return 2*q.M > n
}

// verifyQuorum requires q.M distinct known signers. Any unknown, duplicate or
// invalid signature rejects the whole artifact.
func verifyQuorum(ops []ed25519.PublicKey, msg []byte, sigs []QuorumSig, q Quorum) (int, error) {
	if !q.valid(len(ops)) {
		return 0, fmt.Errorf("%w: policy M=%d of %d (byzantine=%t)", ErrQuorum, q.M, len(ops), q.Byzantine)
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
	if len(seen) < q.M {
		return 0, fmt.Errorf("%w: %d of required %d", ErrQuorum, len(seen), q.M)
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
// dark window. Exactly one recipient incarnation may reissue against it.
type SignedFenceTombstone struct {
	Cluster        string
	NodeID         uint32
	Epoch          uint64
	WitnessSeq     uint64
	WitnessTip     Hash
	Recipient      uint32
	RecipientEpoch uint64
	Sigs           []QuorumSig
}

func (f SignedFenceTombstone) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32(domain(domainFence, f.Cluster), f.NodeID)
	b = binary.BigEndian.AppendUint64(b, f.Epoch)
	b = binary.BigEndian.AppendUint64(b, f.WitnessSeq)
	b = append(b, f.WitnessTip[:]...)
	b = binary.BigEndian.AppendUint32(b, f.Recipient)
	return binary.BigEndian.AppendUint64(b, f.RecipientEpoch)
}
func (f SignedFenceTombstone) Hash() Hash { return sha256.Sum256(f.SigningBytes()) }
func (k *NodeKeyring) SignFence(f SignedFenceTombstone, signers ...int) SignedFenceTombstone {
	f.Cluster = k.ClusterID
	f.Sigs = k.quorumSign(f.SigningBytes(), signers)
	return f
}
func VerifyFence(kr *NodeKeyring, q Quorum, f SignedFenceTombstone) error {
	_, err := verifyFence(kr, q, f)
	return err
}
func verifyFence(kr *NodeKeyring, q Quorum, f SignedFenceTombstone) (int, error) {
	if f.Cluster != kr.ClusterID {
		return 0, ErrCluster
	}
	n, err := verifyQuorum(kr.Operators, f.SigningBytes(), f.Sigs, q)
	if err != nil {
		return 0, err
	}
	if f.Recipient == f.NodeID || int(f.Recipient) >= len(kr.Nodes) || int(f.NodeID) >= len(kr.Nodes) || f.RecipientEpoch == 0 {
		return 0, fmt.Errorf("%w: fence recipient", ErrCloseout)
	}
	return n, nil
}

// SignedSendProof: the surviving peer Signer attests a cumulative edge counter
// with the dead node. ToDead: Signer sent Cumulative to the dead node.
// FromDead: Signer received Cumulative from the dead node.
type SignedSendProof struct {
	Cluster             string
	Signer, Dead, KeyID uint32
	Epoch               uint64
	ToDead              bool
	Cumulative          uint64
	Sig                 []byte
}

func (p SignedSendProof) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32(domain(domainSend, p.Cluster), p.Signer)
	b = binary.BigEndian.AppendUint32(b, p.Dead)
	b = binary.BigEndian.AppendUint32(b, p.KeyID)
	b = binary.BigEndian.AppendUint64(b, p.Epoch)
	b = appendBool(b, p.ToDead)
	return binary.BigEndian.AppendUint64(b, p.Cumulative)
}
func (k *NodeKeyring) SignSendProof(p SignedSendProof) SignedSendProof {
	p.Cluster = k.ClusterID
	p.Sig = ed25519.Sign(k.nodePriv[p.Signer], p.SigningBytes())
	return p
}

// SignedCloseoutProof seals one key of a fenced node. Final means the quorum
// asserts sales provably stopped at FinalSeq (no dark window). The Prior*
// fields are the dead node's totals from earlier epochs; the witnessed chain's
// genesis commits to them, so a rebooted node cannot drop earlier sales.
type SignedCloseoutProof struct {
	Cluster                                string
	NodeID                                 uint32
	Epoch                                  uint64
	KeyID, N                               uint32
	Recipient                              uint32
	RecipientEpoch                         uint64
	Initial                                uint64
	PriorEpochConsumed, PriorEpochReturned uint64
	PriorTip                               Hash
	FinalConsumed, FinalReturned, FinalSeq uint64
	ChainTipHash, FenceHash                Hash
	Final                                  bool
	ExposureBound                          uint64
	SendProofs                             []SignedSendProof
	Sigs                                   []QuorumSig
}

func (c SignedCloseoutProof) SigningBytes() []byte {
	b := binary.BigEndian.AppendUint32(domain(domainCloseout, c.Cluster), c.NodeID)
	b = binary.BigEndian.AppendUint64(b, c.Epoch)
	b = binary.BigEndian.AppendUint32(b, c.KeyID)
	b = binary.BigEndian.AppendUint32(b, c.N)
	b = binary.BigEndian.AppendUint32(b, c.Recipient)
	b = binary.BigEndian.AppendUint64(b, c.RecipientEpoch)
	for _, v := range [...]uint64{c.Initial, c.PriorEpochConsumed, c.PriorEpochReturned, c.FinalConsumed, c.FinalReturned, c.FinalSeq, c.ExposureBound} {
		b = binary.BigEndian.AppendUint64(b, v)
	}
	b = append(b, c.PriorTip[:]...)
	b = append(b, c.ChainTipHash[:]...)
	b = append(b, c.FenceHash[:]...)
	b = appendBool(b, c.Final)
	b = binary.BigEndian.AppendUint32(b, uint32(len(c.SendProofs)))
	for _, p := range c.SendProofs {
		h := sha256.Sum256(append(p.SigningBytes(), p.Sig...))
		b = append(b, h[:]...)
	}
	return b
}
func (k *NodeKeyring) SignCloseout(c SignedCloseoutProof, signers ...int) SignedCloseoutProof {
	c.Cluster = k.ClusterID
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
// Remaining = Initial + sum(ToDead) - sum(FromDead) - (Prior+Final)Consumed + (Prior+Final)Returned,
// with every sum overflow-checked and Remaining <= MaxInt64 so later int64
// arithmetic is exact. ExactSafeReissue is Remaining when Final, otherwise 0
// (ExposureBound units may only be reissued contingently).
func VerifyCloseout(kr *NodeKeyring, q Quorum, fence SignedFenceTombstone, c SignedCloseoutProof, witnessed []SignedReceipt) (CloseoutAudit, *chainVerifier, error) {
	var a CloseoutAudit
	nf, err := verifyFence(kr, q, fence)
	if err != nil {
		return a, nil, fmt.Errorf("fence: %w", err)
	}
	if c.Cluster != kr.ClusterID {
		return a, nil, fmt.Errorf("closeout: %w", ErrCluster)
	}
	nc, err := verifyQuorum(kr.Operators, c.SigningBytes(), c.Sigs, q)
	if err != nil {
		return a, nil, fmt.Errorf("closeout: %w", err)
	}
	if c.NodeID != fence.NodeID || c.Epoch != fence.Epoch || c.FenceHash != fence.Hash() || c.FinalSeq != fence.WitnessSeq || c.ChainTipHash != fence.WitnessTip ||
		c.Recipient != fence.Recipient || c.RecipientEpoch != fence.RecipientEpoch || int(c.N) > len(kr.Nodes) || c.NodeID >= c.N || c.Recipient >= c.N {
		return a, nil, fmt.Errorf("%w: closeout not bound to fence", ErrCloseout)
	}
	to := map[uint32]bool{}
	from := map[uint32]bool{}
	for i, p := range c.SendProofs {
		if p.Cluster != kr.ClusterID {
			return a, nil, fmt.Errorf("%w: send proof %d", ErrCluster, i)
		}
		pub, ok := kr.node(p.Signer)
		if !ok || p.Signer == c.NodeID || p.Signer >= c.N || p.Dead != c.NodeID || p.KeyID != c.KeyID || p.Epoch != c.Epoch || !verifySig(pub, p.SigningBytes(), p.Sig) {
			return a, nil, fmt.Errorf("%w: send proof %d", ErrSignature, i)
		}
		seen, sum := from, &a.FromDead
		if p.ToDead {
			seen, sum = to, &a.ToDead
		}
		if seen[p.Signer] {
			return a, nil, fmt.Errorf("%w: duplicate send proof from %d", ErrCloseout, p.Signer)
		}
		if *sum, ok = safeAddU64(*sum, p.Cumulative); !ok {
			return a, nil, fmt.Errorf("%w: send proof %d", ErrOverflow, i)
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
	carry := EpochCarry{PrevTip: c.PriorTip, Consumed: c.PriorEpochConsumed, Returned: c.PriorEpochReturned}
	v := newChainVerifier(kr.ClusterID, pub, c.NodeID, c.Epoch, GenesisHash(kr.ClusterID, c.NodeID, c.Epoch, carry))
	if err := v.applyAll(witnessed); err != nil {
		return a, nil, fmt.Errorf("witnessed chain: %w", err)
	}
	if v.seq != c.FinalSeq || v.tip != c.ChainTipHash || v.consumed[c.KeyID] != c.FinalConsumed || v.returned[c.KeyID] != c.FinalReturned {
		return a, nil, fmt.Errorf("%w: FinalConsumed/FinalReturned/FinalSeq/ChainTip disagree with node-signed receipts", ErrCloseout)
	}
	// Carry totals are chain-wide, so they equal this key's totals only on a
	// single-key chain.
	if carry != (EpochCarry{}) {
		for k := range v.consumed {
			if k != c.KeyID {
				return a, nil, fmt.Errorf("%w: prior-epoch totals on a multi-key chain", ErrCloseout)
			}
		}
	}
	consumed, ok1 := safeAddU64(c.PriorEpochConsumed, c.FinalConsumed)
	returned, ok2 := safeAddU64(c.PriorEpochReturned, c.FinalReturned)
	upper, ok3 := safeAddU64(c.Initial, a.ToDead)
	if !ok1 || !ok2 || !ok3 {
		return a, nil, fmt.Errorf("%w: closeout totals", ErrOverflow)
	}
	if a.FromDead > upper {
		return a, nil, fmt.Errorf("%w: signed counters imply negative stock", ErrCloseout)
	}
	a.Upper = upper - a.FromDead
	have, ok := safeAddU64(a.Upper, returned)
	if !ok {
		return a, nil, fmt.Errorf("%w: closeout totals", ErrOverflow)
	}
	if consumed > have {
		return a, nil, fmt.Errorf("%w: signed counters imply negative stock", ErrCloseout)
	}
	a.Remaining = have - consumed
	if a.Remaining > math.MaxInt64 {
		return a, nil, fmt.Errorf("%w: remaining exceeds int64", ErrOverflow)
	}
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
func AuditZombieResurrection(kr *NodeKeyring, q Quorum, fence SignedFenceTombstone, c SignedCloseoutProof, witnessed, dark []SignedReceipt, sales ContingentSales) (ZombieAudit, error) {
	var z ZombieAudit
	base, v, err := VerifyCloseout(kr, q, fence, c, witnessed)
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
	if z.DarkConsumed > math.MaxInt64 || z.DarkReturned > math.MaxInt64 {
		return z, fmt.Errorf("%w: dark window totals", ErrOverflow)
	}
	z.ZombieNet = int64(z.DarkConsumed) - int64(z.DarkReturned)
	// avail is the capacity the zombie and the recipient both drew on after
	// the checkpoint, plus whatever the zombie returned in the dark window.
	avail, ok := safeAddU64(base.Remaining, z.DarkReturned)
	if !ok {
		return z, fmt.Errorf("%w: dark window totals", ErrOverflow)
	}
	if z.DarkConsumed > avail {
		return z, fmt.Errorf("%w: zombie net %d > remaining %d", ErrZombie, z.ZombieNet, base.Remaining)
	}
	// Only the recipient incarnation named in the fence may hold contingent
	// sales; any other survivor, or the same survivor after a reboot, is a
	// duplicate reissue.
	if sales.Recipient != fence.Recipient || sales.Epoch != fence.RecipientEpoch {
		return z, fmt.Errorf("%w: contingent sales by node %d epoch %d, fence names %d epoch %d", ErrCloseout, sales.Recipient, sales.Epoch, fence.Recipient, fence.RecipientEpoch)
	}
	pub, known := kr.node(sales.Recipient)
	if !known {
		return z, ErrSignature
	}
	cv := newChainVerifier(kr.ClusterID, pub, sales.Recipient, sales.Epoch, ContingentGenesis(kr.ClusterID, fence.Hash(), sales.Recipient, sales.Epoch))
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
	// ContingentUsed <= ExposureBound <= Remaining, so need cannot overflow
	// once DarkConsumed <= avail held above.
	need, ok := safeAddU64(z.DarkConsumed, z.ContingentUsed)
	if !ok {
		return z, fmt.Errorf("%w: dark window totals", ErrOverflow)
	}
	if need > avail {
		z.Overlap = need - avail
	} else {
		z.PostAuditSafeReissue = avail - need
	}
	if z.Overlap > base.ExposureBound {
		return z, fmt.Errorf("%w: overlap %d > exposure %d", ErrZombie, z.Overlap, base.ExposureBound)
	}
	left := z.Overlap
	for i := len(dark) - 1; i >= 0 && left > 0; i-- {
		r := dark[i]
		if o := v.orders[orderKey{r.OrderID, r.KeyID}]; r.Kind != ReceiptConsume || r.KeyID != c.KeyID || o.released || r.OrderID > math.MaxInt64 {
			continue
		}
		units := min(left, r.Qty)
		z.Compensation = append(z.Compensation, CompensationContract{int64(r.OrderID), int64(units)})
		left -= units
	}
	if left != 0 {
		return z, fmt.Errorf("%w: overlap not attributable to signed zombie orders", ErrZombie)
	}
	z.VerifiedSignatures = base.VerifiedSignatures + len(dark) + cv.sigs
	return z, nil
}
