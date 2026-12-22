package field

import (
	"crypto/ed25519"
	"errors"
	"math"
	"slices"
	"testing"
)

const (
	ccDead    = 2
	ccEpoch   = 1
	ccKey     = 7
	ccN       = 3
	ccCluster = "cluster-A"
	ccInitial = 30
)

// ccM is the auditor policy: strict majority 3-of-5 operators.
var ccM = Quorum{M: 3}

type cryptoScenario struct {
	kr, pub   *NodeKeyring
	chain     *ReceiptChain
	witnessed []SignedReceipt
	fence     SignedFenceTombstone
	proofs    []SignedSendProof
}

// Dead node 2 sold o101(5), o102(3), released o101, sold o103(6):
// consumed 14, returned 5. Peers sent it 6+4 and received 1+3 from it.
// Remaining = 30 + 10 - 4 - 14 + 5 = 27.
func newCryptoScenario(t *testing.T) *cryptoScenario {
	t.Helper()
	kr, err := NewNodeKeyring(ccCluster, ccN, 5)
	if err != nil {
		t.Fatal(err)
	}
	ch := kr.NewChain(ccDead, ccEpoch)
	ch.Append(ReceiptConsume, ccKey, 101, 5)
	ch.Append(ReceiptConsume, ccKey, 102, 3)
	ch.Append(ReceiptRelease, ccKey, 101, 5)
	ch.Append(ReceiptConsume, ccKey, 103, 6)
	s := &cryptoScenario{kr: kr, pub: kr.Public(), chain: ch, witnessed: slices.Clone(ch.Receipts)}
	s.fence = kr.SignFence(SignedFenceTombstone{NodeID: ccDead, Epoch: ccEpoch, WitnessSeq: ch.Seq, WitnessTip: ch.Tip, Recipient: 0, RecipientEpoch: ccEpoch}, 0, 1, 2)
	for _, p := range []SignedSendProof{
		{Signer: 0, ToDead: true, Cumulative: 6},
		{Signer: 1, ToDead: true, Cumulative: 4},
		{Signer: 0, Cumulative: 1},
		{Signer: 1, Cumulative: 3},
	} {
		p.Dead, p.KeyID, p.Epoch = ccDead, ccKey, ccEpoch
		s.proofs = append(s.proofs, kr.SignSendProof(p))
	}
	return s
}

func (s *cryptoScenario) closeoutDraft(final bool, exposure uint64) SignedCloseoutProof {
	return SignedCloseoutProof{
		NodeID: ccDead, Epoch: ccEpoch, KeyID: ccKey, N: ccN, Initial: ccInitial, Recipient: 0, RecipientEpoch: ccEpoch,
		FinalConsumed: 14, FinalReturned: 5, FinalSeq: s.fence.WitnessSeq,
		ChainTipHash: s.fence.WitnessTip, FenceHash: s.fence.Hash(),
		Final: final, ExposureBound: exposure, SendProofs: slices.Clone(s.proofs),
	}
}

func (s *cryptoScenario) closeout(final bool, exposure uint64) SignedCloseoutProof {
	return s.kr.SignCloseout(s.closeoutDraft(final, exposure), 2, 3, 4)
}

// forge signs r with an arbitrary private key.
func forge(priv ed25519.PrivateKey, r SignedReceipt) SignedReceipt {
	r.Sig = ed25519.Sign(priv, r.SigningBytes())
	return r
}

func mustReject(t *testing.T, name string, err, want error) {
	t.Helper()
	if err == nil || !errors.Is(err, want) {
		t.Fatalf("%s: got %v, want %v", name, err, want)
	}
	t.Logf("  REJECTED %-48s -> %v", name, err)
}

func TestCryptoValidChainFenceCloseout(t *testing.T) {
	s := newCryptoScenario(t)
	if len(s.pub.nodePriv) != 0 || len(s.pub.operatorPriv) != 0 {
		t.Fatal("public keyring leaks private keys")
	}
	consumed, returned, tip, err := VerifyReceiptChain(s.pub, ccDead, ccEpoch, s.witnessed)
	if err != nil {
		t.Fatal(err)
	}
	if consumed[ccKey] != 14 || returned[ccKey] != 5 || tip != s.chain.Tip {
		t.Fatalf("chain totals consumed=%d returned=%d", consumed[ccKey], returned[ccKey])
	}
	if err := VerifyFence(s.pub, ccM, s.fence); err != nil {
		t.Fatal(err)
	}
	c := s.closeout(true, 0)
	a, _, err := VerifyCloseout(s.pub, ccM, s.fence, c, s.witnessed)
	if err != nil {
		t.Fatal(err)
	}
	if a.ToDead != 10 || a.FromDead != 4 || a.Upper != 36 || a.Remaining != 27 || a.ExactSafeReissue != 27 {
		t.Fatalf("closeout audit %+v", a)
	}
	oversell := int64(c.FinalConsumed) - int64(c.FinalReturned) - int64(a.Upper)
	if oversell > 0 {
		t.Fatalf("oversell %d", oversell)
	}
	z, err := AuditZombieResurrection(s.pub, ccM, s.fence, c, s.witnessed, nil, ContingentSales{Recipient: 0, Epoch: ccEpoch})
	if err != nil {
		t.Fatal(err)
	}
	if z.Overlap != 0 || len(z.Compensation) != 0 || z.PostAuditSafeReissue != 27 {
		t.Fatalf("zombie audit on clean closeout %+v", z)
	}
	t.Logf("valid chain: %d receipts (consume o101/o102/o103, release o101) seq=%d tip=%x..",
		len(s.witnessed), s.chain.Seq, tip[:6])
	t.Logf("fence quorum %d-of-%d operators, closeout quorum %d-of-%d, %d peer-signed send proofs",
		len(s.fence.Sigs), len(s.pub.Operators), len(c.Sigs), len(s.pub.Operators), len(c.SendProofs))
	t.Logf("closeout: Initial=%d +ToDead=%d -FromDead=%d -FinalConsumed=%d +FinalReturned=%d => Remaining=%d ExactSafeReissue=%d",
		c.Initial, a.ToDead, a.FromDead, c.FinalConsumed, c.FinalReturned, a.Remaining, a.ExactSafeReissue)
	t.Logf("offline audit PASS: %d Ed25519 signatures verified, oversell=0, overlap=0", a.VerifiedSignatures)
}

func TestCryptoTamperRejected(t *testing.T) {
	s := newCryptoScenario(t)
	verify := func(rs []SignedReceipt) error {
		_, _, _, err := VerifyReceiptChain(s.pub, ccDead, ccEpoch, rs)
		return err
	}
	tamper := func(i int, f func(*SignedReceipt)) []SignedReceipt {
		rs := slices.Clone(s.witnessed)
		f(&rs[i])
		return rs
	}
	mustReject(t, "tampered Qty 3->30 on o102", verify(tamper(1, func(r *SignedReceipt) { r.Qty = 30 })), ErrSignature)
	mustReject(t, "tampered OrderID o103->o999", verify(tamper(3, func(r *SignedReceipt) { r.OrderID = 999 })), ErrSignature)
	mustReject(t, "tampered Kind release->consume", verify(tamper(2, func(r *SignedReceipt) { r.Kind = ReceiptConsume })), ErrSignature)
	mustReject(t, "tampered KeyID", verify(tamper(0, func(r *SignedReceipt) { r.KeyID = 8 })), ErrSignature)
	mustReject(t, "broken PrevHash (unsigned edit)", verify(tamper(3, func(r *SignedReceipt) { r.PrevHash[0] ^= 1 })), ErrSignature)

	// The node itself re-signs: signatures valid, links broken.
	priv := s.kr.nodePriv[ccDead]
	mustReject(t, "broken PrevHash re-signed by node key", verify(tamper(3, func(r *SignedReceipt) {
		r.PrevHash = Hash{}
		*r = forge(priv, *r)
	})), ErrChain)
	gap := append(slices.Clone(s.witnessed[:2]), s.witnessed[3])
	mustReject(t, "dropped receipt (seq gap, hides release)", verify(gap), ErrChain)
	mustReject(t, "replayed receipt", verify([]SignedReceipt{s.witnessed[0], s.witnessed[0]}), ErrChain)
	mustReject(t, "re-signed double release of o101", verify(tamper(3, func(r *SignedReceipt) {
		r.Kind, r.OrderID, r.Qty = ReceiptRelease, 101, 5
		*r = forge(priv, *r)
	})), ErrChain)

	c := s.closeout(true, 0)
	bad := c
	bad.FinalConsumed = 4
	_, _, err := VerifyCloseout(s.pub, ccM, s.fence, bad, s.witnessed)
	mustReject(t, "tampered closeout FinalConsumed", err, ErrSignature)
	bad = s.kr.SignCloseout(func() SignedCloseoutProof { d := s.closeoutDraft(true, 0); d.FinalConsumed = 4; return d }(), 0, 1, 2)
	_, _, err = VerifyCloseout(s.pub, ccM, s.fence, bad, s.witnessed)
	mustReject(t, "quorum-signed closeout contradicting chain", err, ErrCloseout)
	bad = c
	bad.SendProofs = slices.Clone(c.SendProofs)
	bad.SendProofs[2].Cumulative = 0
	_, _, err = VerifyCloseout(s.pub, ccM, s.fence, bad, s.witnessed)
	mustReject(t, "tampered send proof inside closeout", err, ErrSignature)
}

func TestCryptoForgeryAndQuorumRejected(t *testing.T) {
	s := newCryptoScenario(t)
	evil, err := NewNodeKeyring(ccCluster, ccN, 5)
	if err != nil {
		t.Fatal(err)
	}
	verify := func(rs []SignedReceipt) error {
		_, _, _, err := VerifyReceiptChain(s.pub, ccDead, ccEpoch, rs)
		return err
	}
	rs := slices.Clone(s.witnessed)
	rs[1].Sig = slices.Clone(rs[1].Sig)
	rs[1].Sig[10] ^= 0x40
	mustReject(t, "forged (bit-flipped) Ed25519 signature", verify(rs), ErrSignature)
	rs = slices.Clone(s.witnessed)
	rs[0].Sig = nil
	mustReject(t, "missing signature", verify(rs), ErrSignature)

	wrong := &ReceiptChain{Cluster: ccCluster, NodeID: ccDead, Epoch: ccEpoch, Tip: GenesisHash(ccCluster, ccDead, ccEpoch, EpochCarry{}), priv: s.kr.nodePriv[1]}
	wrong.Append(ReceiptConsume, ccKey, 101, 5)
	mustReject(t, "node1 key signing as node2", verify(wrong.Receipts), ErrSignature)
	mustReject(t, "attacker keyring signing as node2", verify(evil.NewChainWith(ccDead, ccEpoch, 101)), ErrSignature)

	draft := SignedFenceTombstone{NodeID: ccDead, Epoch: ccEpoch, WitnessSeq: s.fence.WitnessSeq, WitnessTip: s.fence.WitnessTip, Recipient: 0, RecipientEpoch: ccEpoch}
	mustReject(t, "duplicate signer x3 faking 3-of-5", VerifyFence(s.pub, ccM, s.kr.SignFence(draft, 0, 0, 0)), ErrQuorum)
	mustReject(t, "only 2-of-5 when policy M=3", VerifyFence(s.pub, ccM, s.kr.SignFence(draft, 0, 4)), ErrQuorum)
	f := s.kr.SignFence(draft, 0, 1)
	f.Sigs = append(f.Sigs, QuorumSig{Signer: 9, Sig: f.Sigs[0].Sig})
	mustReject(t, "unknown signer index 9", VerifyFence(s.pub, ccM, f), ErrQuorum)
	f = s.kr.SignFence(draft, 0, 1)
	f.Sigs = append(f.Sigs, evil.SignFence(draft, 2).Sigs...)
	mustReject(t, "attacker key claiming operator 2", VerifyFence(s.pub, ccM, f), ErrSignature)
	f = s.kr.SignFence(draft, 0, 1, 2)
	f.WitnessSeq = 2
	mustReject(t, "fence WitnessSeq moved after signing", VerifyFence(s.pub, ccM, f), ErrSignature)
	mustReject(t, "auditor policy M > operators", VerifyFence(s.pub, Quorum{M: 6}, s.fence), ErrQuorum)

	closeoutWith := func(edit func(*SignedCloseoutProof)) error {
		d := s.closeoutDraft(true, 0)
		edit(&d)
		_, _, err := VerifyCloseout(s.pub, ccM, s.fence, s.kr.SignCloseout(d, 0, 1, 2), s.witnessed)
		return err
	}
	mustReject(t, "send proof signed by wrong peer", closeoutWith(func(d *SignedCloseoutProof) {
		p := d.SendProofs[2]
		d.SendProofs[2] = p
		d.SendProofs[2].Sig = ed25519.Sign(s.kr.nodePriv[1], p.SigningBytes())
	}), ErrSignature)
	mustReject(t, "dead node attesting its own edge", closeoutWith(func(d *SignedCloseoutProof) {
		d.SendProofs[2] = s.kr.SignSendProof(SignedSendProof{Signer: ccDead, Dead: ccDead, KeyID: ccKey, Epoch: ccEpoch, Cumulative: 0})
	}), ErrSignature)
	mustReject(t, "survivor omits FromDead proof", closeoutWith(func(d *SignedCloseoutProof) {
		d.SendProofs = d.SendProofs[:3]
	}), ErrCloseout)
	mustReject(t, "closeout bound to another fence", closeoutWith(func(d *SignedCloseoutProof) {
		d.FenceHash[0] ^= 1
	}), ErrCloseout)
	c := s.closeout(true, 0)
	c.Sigs = append(c.Sigs[:2:2], c.Sigs[0])
	_, _, err = VerifyCloseout(s.pub, ccM, s.fence, c, s.witnessed)
	mustReject(t, "closeout duplicate signer faking quorum", err, ErrQuorum)
}

// NewChainWith builds a one-receipt chain claiming node's identity with this
// keyring's private key (test helper for wrong-key forgeries).
func (k *NodeKeyring) NewChainWith(node uint32, epoch, order uint64) []SignedReceipt {
	c := k.NewChain(node, epoch)
	c.Append(ReceiptConsume, ccKey, order, 5)
	return c.Receipts
}

func TestCryptoZombieResurrectionCompensation(t *testing.T) {
	s := newCryptoScenario(t)
	c := s.closeout(false, 12)
	base, _, err := VerifyCloseout(s.pub, ccM, s.fence, c, s.witnessed)
	if err != nil {
		t.Fatal(err)
	}
	if base.Remaining != 27 || base.ExactSafeReissue != 0 || base.ExposureBound != 12 {
		t.Fatalf("non-final closeout %+v", base)
	}

	// Recipient node 0 contingently reissues from ExposureBound on its own chain.
	cc := s.kr.NewContingentChain(s.fence.Hash(), 0, ccEpoch)
	cc.Append(ReceiptConsume, ccKey, 301, 5)
	cc.Append(ReceiptConsume, ccKey, 302, 4)
	cc.Append(ReceiptRelease, ccKey, 302, 4)
	cc.Append(ReceiptConsume, ccKey, 303, 6)
	sales := ContingentSales{Recipient: 0, Epoch: ccEpoch, Receipts: cc.Receipts}

	// The fenced node never saw its tombstone and kept selling on its genuine chain.
	s.chain.Append(ReceiptConsume, ccKey, 201, 7)
	s.chain.Append(ReceiptConsume, ccKey, 202, 5)
	s.chain.Append(ReceiptRelease, ccKey, 201, 7)
	s.chain.Append(ReceiptConsume, ccKey, 203, 9)
	s.chain.Append(ReceiptConsume, ccKey, 204, 4)
	s.chain.Append(ReceiptConsume, ccKey, 205, 5)
	dark := slices.Clone(s.chain.Receipts[len(s.witnessed):])

	z, err := AuditZombieResurrection(s.pub, ccM, s.fence, c, s.witnessed, dark, sales)
	if err != nil {
		t.Fatal(err)
	}
	want := []CompensationContract{{OrderID: 205, Units: 5}, {OrderID: 204, Units: 2}}
	if z.DarkConsumed != 30 || z.DarkReturned != 7 || z.ZombieNet != 23 || z.ContingentUsed != 11 ||
		z.Overlap != 7 || !slices.Equal(z.Compensation, want) || z.PostAuditSafeReissue != 0 {
		t.Fatalf("zombie audit %+v", z)
	}
	var comp int64
	for _, x := range z.Compensation {
		comp += x.Units
	}
	// After compensating the overlap, sold units equal proven capacity exactly.
	if sold := z.ZombieNet + int64(z.ContingentUsed) - comp; sold > int64(z.Remaining) {
		t.Fatalf("oversell after compensation: %d > %d", sold, z.Remaining)
	}
	t.Logf("non-final closeout: Remaining=%d ExactSafeReissue=%d ExposureBound=%d", z.Remaining, z.ExactSafeReissue, z.ExposureBound)
	t.Logf("contingent chain (node0): o301 5, o302 4, release o302, o303 6 => used U=%d <= E=%d", z.ContingentUsed, z.ExposureBound)
	t.Logf("zombie dark window seq %d..%d: consumed=%d returned=%d net Z=%d", s.fence.WitnessSeq+1, s.chain.Seq, z.DarkConsumed, z.DarkReturned, z.ZombieNet)
	t.Logf("overlap = U + Z - Remaining = %d + %d - %d = %d <= ExposureBound %d", z.ContingentUsed, z.ZombieNet, z.Remaining, z.Overlap, z.ExposureBound)
	t.Logf("compensation contract (exact zombie order IDs): %v ; post-audit safe reissue=%d ; oversell after compensation=0", z.Compensation, z.PostAuditSafeReissue)
	t.Logf("%d Ed25519 signatures verified", z.VerifiedSignatures)

	audit := func(d []SignedReceipt, cl SignedCloseoutProof, sl ContingentSales) error {
		_, err := AuditZombieResurrection(s.pub, ccM, s.fence, cl, s.witnessed, d, sl)
		return err
	}
	next := s.chain.Seq + 1
	inject := SignedReceipt{Kind: ReceiptConsume, Cluster: ccCluster, NodeID: ccDead, Epoch: ccEpoch, KeyID: ccKey, OrderID: 206, Qty: 4, LedgerSeq: next, PrevHash: s.chain.Tip}
	evil, err := NewNodeKeyring(ccCluster, ccN, 5)
	if err != nil {
		t.Fatal(err)
	}
	mustReject(t, "injected zombie receipt, attacker key", audit(append(slices.Clone(dark), forge(evil.nodePriv[ccDead], inject)), c, sales), ErrSignature)
	mustReject(t, "injected zombie receipt, survivor node1 key", audit(append(slices.Clone(dark), forge(s.kr.nodePriv[1], inject)), c, sales), ErrSignature)
	shrunk := slices.Clone(dark)
	shrunk[4].Qty = 1 // shrink o204 to dodge compensation
	mustReject(t, "tampered dark Qty to dodge compensation", audit(shrunk, c, sales), ErrSignature)
	mustReject(t, "pre-checkpoint receipt replayed as dark", audit(append([]SignedReceipt{s.witnessed[3]}, dark...), c, sales), ErrChain)
	mustReject(t, "dark window with o203 hidden (chain gap)", audit(slices.Delete(slices.Clone(dark), 3, 4), c, sales), ErrChain)
	other := s.kr.NewChain(1, ccEpoch)
	other.Append(ReceiptConsume, ccKey, 401, 3)
	mustReject(t, "cross-node genuine receipt as dark", audit(append(slices.Clone(dark), other.Receipts...), c, sales), ErrChain)
	mustReject(t, "genuine dark receipts after Final closeout", audit(dark, s.closeout(true, 0), sales), ErrCloseout)
	over := s.kr.NewContingentChain(s.fence.Hash(), 0, ccEpoch)
	over.Append(ReceiptConsume, ccKey, 301, 13)
	mustReject(t, "contingent use 13 > ExposureBound 12", audit(dark, c, ContingentSales{Recipient: 0, Epoch: ccEpoch, Receipts: over.Receipts}), ErrCloseout)
	stale := s.kr.NewContingentChain(Hash{1}, 0, ccEpoch)
	stale.Append(ReceiptConsume, ccKey, 301, 5)
	mustReject(t, "contingent chain rooted at another fence", audit(dark, c, ContingentSales{Recipient: 0, Epoch: ccEpoch, Receipts: stale.Receipts}), ErrChain)

	// A zombie that genuinely sells beyond proven capacity is a hard violation.
	big := s.kr.NewChain(ccDead, ccEpoch)
	for _, r := range s.witnessed {
		big.Append(r.Kind, r.KeyID, r.OrderID, r.Qty)
	}
	big.Append(ReceiptConsume, ccKey, 501, 28)
	mustReject(t, "genuine zombie net 28 > Remaining 27", audit(big.Receipts[len(s.witnessed):], c, sales), ErrZombie)
}

func TestCryptoContractNegatives(t *testing.T) {
	s := newCryptoScenario(t)
	c := s.closeout(false, 12)
	audit := func(sales ContingentSales) error {
		_, err := AuditZombieResurrection(s.pub, ccM, s.fence, c, s.witnessed, nil, sales)
		return err
	}
	contingent := func(recipient uint32, epoch uint64) ContingentSales {
		cc := s.kr.NewContingentChain(s.fence.Hash(), recipient, epoch)
		cc.Append(ReceiptConsume, ccKey, 301, 5)
		return ContingentSales{Recipient: recipient, Epoch: epoch, Receipts: cc.Receipts}
	}
	if err := audit(contingent(0, ccEpoch)); err != nil {
		t.Fatal(err)
	}
	// (N-1) duplicate recipients: only the incarnation named in the fence may reissue.
	mustReject(t, "contingent sales by survivor node1", audit(contingent(1, ccEpoch)), ErrCloseout)
	mustReject(t, "contingent sales by rebooted recipient epoch 2", audit(contingent(0, ccEpoch+1)), ErrCloseout)
	retarget := s.closeoutDraft(false, 12)
	retarget.Recipient = 1
	_, _, err := VerifyCloseout(s.pub, ccM, s.fence, s.kr.SignCloseout(retarget, 0, 1, 2), s.witnessed)
	mustReject(t, "closeout naming another recipient than its fence", err, ErrCloseout)

	// Cross-epoch amnesia: epoch 2's genesis commits to epoch 1's tip and totals.
	carry := EpochCarry{PrevTip: s.chain.Tip, Consumed: 14, Returned: 5}
	ch2 := s.kr.NewChainCarry(ccDead, 2, carry)
	ch2.Append(ReceiptConsume, ccKey, 111, 4)
	fence2 := s.kr.SignFence(SignedFenceTombstone{NodeID: ccDead, Epoch: 2, WitnessSeq: ch2.Seq, WitnessTip: ch2.Tip, Recipient: 0, RecipientEpoch: ccEpoch}, 0, 1, 2)
	var proofs2 []SignedSendProof
	for _, p := range s.proofs {
		p.Epoch = 2
		proofs2 = append(proofs2, s.kr.SignSendProof(p))
	}
	draft2 := SignedCloseoutProof{
		NodeID: ccDead, Epoch: 2, KeyID: ccKey, N: ccN, Initial: ccInitial, Recipient: 0, RecipientEpoch: ccEpoch,
		PriorEpochConsumed: 14, PriorEpochReturned: 5, PriorTip: s.chain.Tip,
		FinalConsumed: 4, FinalSeq: ch2.Seq, ChainTipHash: ch2.Tip, FenceHash: fence2.Hash(), Final: true, SendProofs: proofs2,
	}
	closeout2 := func(d SignedCloseoutProof, rs []SignedReceipt) (CloseoutAudit, error) {
		a, _, err := VerifyCloseout(s.pub, ccM, fence2, s.kr.SignCloseout(d, 0, 1, 2), rs)
		return a, err
	}
	a2, err := closeout2(draft2, ch2.Receipts)
	if err != nil || a2.Remaining != 23 {
		t.Fatal("epoch 2 closeout", a2, err)
	}
	forgot := draft2
	forgot.PriorEpochConsumed, forgot.PriorEpochReturned, forgot.PriorTip = 0, 0, Hash{}
	_, err = closeout2(forgot, ch2.Receipts)
	mustReject(t, "closeout dropping epoch 1 totals (Remaining 37 > 23)", err, ErrChain)
	amnesiac := s.kr.NewChain(ccDead, 2)
	amnesiac.Append(ReceiptConsume, ccKey, 111, 4)
	_, err = closeout2(draft2, amnesiac.Receipts)
	mustReject(t, "rebooted node chain from zero carry", err, ErrChain)

	// Cross-cluster replay: the same operators and nodes under another ClusterID.
	other := *s.kr
	other.ClusterID = "cluster-B"
	draft := SignedFenceTombstone{NodeID: ccDead, Epoch: ccEpoch, WitnessSeq: s.fence.WitnessSeq, WitnessTip: s.fence.WitnessTip, Recipient: 0, RecipientEpoch: ccEpoch}
	foreign := other.SignFence(draft, 0, 1, 2)
	mustReject(t, "fence signed for cluster-B", VerifyFence(s.pub, ccM, foreign), ErrCluster)
	foreign.Cluster = ccCluster
	mustReject(t, "cluster-B fence relabelled as cluster-A", VerifyFence(s.pub, ccM, foreign), ErrSignature)
	bChain := other.NewChain(ccDead, ccEpoch)
	bChain.Append(ReceiptConsume, ccKey, 101, 5)
	_, _, _, err = VerifyReceiptChain(s.pub, ccDead, ccEpoch, bChain.Receipts)
	mustReject(t, "cluster-B receipt replayed in cluster-A", err, ErrCluster)
	relabelled := slices.Clone(bChain.Receipts)
	relabelled[0].Cluster = ccCluster
	_, _, _, err = VerifyReceiptChain(s.pub, ccDead, ccEpoch, relabelled)
	mustReject(t, "cluster-B receipt relabelled", err, ErrSignature)

	// Quorum policy: strict majority 2m > n, Byzantine 3m > 2n.
	mustReject(t, "policy m=1 of 5", VerifyFence(s.pub, Quorum{M: 1}, s.fence), ErrQuorum)
	mustReject(t, "policy m=2 of 5", VerifyFence(s.pub, Quorum{M: 2}, s.fence), ErrQuorum)
	mustReject(t, "byzantine policy m=3 of 5", VerifyFence(s.pub, Quorum{M: 3, Byzantine: true}, s.fence), ErrQuorum)
	mustReject(t, "byzantine m=4 with 3 signers", VerifyFence(s.pub, Quorum{M: 4, Byzantine: true}, s.fence), ErrQuorum)
	if err := VerifyFence(s.pub, Quorum{M: 4, Byzantine: true}, s.kr.SignFence(draft, 0, 1, 2, 3)); err != nil {
		t.Fatal(err)
	}

	// Overflow: every signed counter sum is checked before any int64 use.
	_, _, err = VerifyCloseout(s.pub, ccM, s.fence, s.kr.SignCloseout(func() SignedCloseoutProof {
		d := s.closeoutDraft(true, 0)
		d.SendProofs = slices.Clone(d.SendProofs)
		d.SendProofs[0] = s.kr.SignSendProof(SignedSendProof{Signer: 0, Dead: ccDead, KeyID: ccKey, Epoch: ccEpoch, ToDead: true, Cumulative: math.MaxUint64})
		return d
	}(), 0, 1, 2), s.witnessed)
	mustReject(t, "ToDead proofs summing past 2^64", err, ErrOverflow)
	_, _, err = VerifyCloseout(s.pub, ccM, s.fence, s.kr.SignCloseout(func() SignedCloseoutProof {
		d := s.closeoutDraft(true, 0)
		d.Initial = 1<<63 + 10
		return d
	}(), 0, 1, 2), s.witnessed)
	mustReject(t, "Remaining above MaxInt64", err, ErrOverflow)
	big := s.kr.NewChain(1, ccEpoch)
	big.Append(ReceiptConsume, ccKey, 1, math.MaxUint64)
	big.Append(ReceiptConsume, ccKey, 2, 1)
	_, _, _, err = VerifyReceiptChain(s.pub, 1, ccEpoch, big.Receipts)
	mustReject(t, "chain consumed total past 2^64", err, ErrOverflow)

	// Orders are (OrderID, KeyID): one order may span keys; releases match exactly once.
	multi := s.kr.NewChain(1, ccEpoch)
	multi.Append(ReceiptConsume, 7, 900, 5)
	multi.Append(ReceiptConsume, 8, 900, 5)
	multi.Append(ReceiptRelease, 8, 900, 5)
	consumed, returned, _, err := VerifyReceiptChain(s.pub, 1, ccEpoch, multi.Receipts)
	if err != nil || consumed[7] != 5 || consumed[8] != 5 || returned[8] != 5 || returned[7] != 0 {
		t.Fatal("multi-key order", consumed, returned, err)
	}
	bad := s.kr.NewChain(1, ccEpoch)
	for _, r := range multi.Receipts {
		bad.Append(r.Kind, r.KeyID, r.OrderID, r.Qty)
	}
	bad.Append(ReceiptRelease, 7, 900, 4)
	_, _, _, err = VerifyReceiptChain(s.pub, 1, ccEpoch, bad.Receipts)
	mustReject(t, "release with mismatched quantity", err, ErrChain)
	twice := s.kr.NewChain(1, ccEpoch)
	for _, r := range multi.Receipts {
		twice.Append(r.Kind, r.KeyID, r.OrderID, r.Qty)
	}
	twice.Append(ReceiptRelease, 8, 900, 5)
	_, _, _, err = VerifyReceiptChain(s.pub, 1, ccEpoch, twice.Receipts)
	mustReject(t, "second release of (900, key 8)", err, ErrChain)
}
