import Ix.Cert.Whir.SingleDigestDirect
import Ix.Cert.MultiStark.V7PureVerifierSound

/-! # Executed direct v7 batches on a single digest table

Expose the decoded batch, bounded preamble, canonical grinding witnesses,
public rows and actual challenger and commitment checks, on the same input
table as the key reader and envelope. The claims concern execution and do
not assume a distribution on the table or bound the probability of forgery.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Direct

open Cryptix.CertiFRI
open Cryptix.CertiFRI.Fri
open Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Digest64 Goldilocks GoldilocksExt5 prunedMmcs PrunedPaths)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.Merkle.Blake2b8Way (Salt64 v7ZkInputMmcs v7ZkFriMmcs)
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open Ix.Cert.MultiStark.V7PureVerifierSound (meetsCdhz25FloorFri_cases)
open _root_.MultiStark.V7.PureVerifierV7
open private BatchHashes BatchHashes.base BatchHashes.ext BatchHashes.zkBase BatchHashes.zkExt
  BatchHashes.sampleExt V7ChState.inner
  V7ChState V7ChState.ok v7Challenger v7BatchInit
  verifyProtocolV7DecodedWith verifyProtocolV7ZkDecodedWith verifyEnvelopeUsing
  verifyBatchPinnedZk openingClaimsPinnedZk pinningPointOkZk
  from MultiStark.Modules.V7.PureVerifierV7
open private batch from Ix.Cert.Whir.SingleDigestDirect
open Ix.Cert.IxVMBridge.V7Envelope
open private bind_throw except_ok_else except_ok_then except_assert except_reject
  from Ix.Cert.IxVMBridge.V7Envelope

abbrev TransparentPath := PrunedPaths Digest64
abbrev HiddenPath := HidingMultiProof Salt64 TransparentPath
abbrev TransparentBatch := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  TransparentPath TransparentPath
abbrev HiddenBatch := PinnedBatchProof Goldilocks GoldilocksExt5 Digest64
  v7ZkInputMmcs.MultiProof v7ZkFriMmcs.MultiProof

def challenger (H : Oracle) := v7Challenger (batch H)

def beginBatch (H : Oracle) (k : DecodedV7Key) :=
  v7BatchInit (batch H) k.seed k.vkDigest64
    .v7TranscriptAbsorbBatch .v7TranscriptSqueezeBatch

def beginZkBatch (H : Oracle) (k : DecodedV7ZkKey) :=
  v7BatchInit (batch H) k.seed k.vkDigest64
    .v7ZkTranscriptAbsorbBatch .v7ZkTranscriptSqueezeBatch

def inputMmcs (H : Oracle) := prunedMmcs (BatchHashes.base (batch H))
def friMmcs (H : Oracle) := prunedMmcs (BatchHashes.ext (batch H))

/-- The matched key inherits the entire FRI floor checked on the header, for
either mode and any table. In particular the multi-arity flag is forced. -/
theorem accepted_floor {H : Oracle} {zk : Bool} {vk wire env : ByteArray}
    (ok : verify H zk vk wire env = .ok ()) :
    if zk then ∀ k, zkKey H vk = some k → meetsCdhz25FloorFri 0 k.sys.fri = true
    else ∀ k, key H vk = some k → meetsCdhz25FloorFri 0 k.sys.fri = true := by
  cases zk <;> simp only [verify, verifyEnvelopeUsing, Bool.false_eq_true, ↓reduceIte,
    bind_throw, except_ok_else, except_ok_then] at ok ⊢
  all_goals
    intro k read
    obtain ⟨_, _, _, _, _, _, _, _, _, floor, _, _, ok⟩ := ok
    cases hc : decodeClaims wire <;> simp only [hc, except_ok_else] at ok
    · exact (except_reject _ ok).elim
    simp only [read, except_ok_else, except_assert] at ok
    have eq := ok.2.2.1
    simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at eq
    obtain ⟨⟨⟨⟨⟨hb, hq⟩, hp⟩, ha⟩, hf⟩, hz⟩ := eq
    rw [hb, hq, hp, ha, hf] at floor
    have same : k.sys.fri =
        ⟨k.sys.fri.logBlowup, k.sys.fri.logFinalPolyLen, k.sys.fri.maxLogArity,
          k.sys.fri.numQueries, 0, k.sys.fri.queryPowBits⟩ := by rw [← hz]
    rw [same]
    exact floor

/-- The exact witness conditions from the decoded proof. -/
def CanonicalPow {P : Type} (fri : FriParams)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P) : Prop :=
  ∀ proof ∈ pb.batch.proofs,
    (fri.commitPowBits = 0 → ∀ w ∈ proof.openingProof.commitPowWitnesses, w = 0) ∧
    (fri.queryPowBits = 0 → proof.openingProof.queryPowWitness = 0)

private theorem canonical {P : Type} (fri : FriParams)
    (pb : PinnedBatchProof Goldilocks GoldilocksExt5 Digest64 P P)
    (h : (pb.batch.proofs.all fun p =>
        (fri.commitPowBits != 0 || p.openingProof.commitPowWitnesses.all (· == 0)) &&
        (fri.queryPowBits != 0 || p.openingProof.queryPowWitness == 0)) = true) :
    CanonicalPow fri pb := by
  intro p mem
  obtain ⟨commit, query⟩ := Bool.and_eq_true_iff.mp (Array.all_eq_true_iff_forall_mem.mp h p mem)
  constructor
  · intro zero
    have all : p.openingProof.commitPowWitnesses.all (· == 0) = true := by
      simpa only [zero, bne_self_eq_false, Bool.false_or] using commit
    intro w hw
    exact eq_of_beq (Array.all_eq_true_iff_forall_mem.mp all w hw)
  · intro zero
    simpa [zero] using query

variable {H : Oracle} {vk wire env : ByteArray}

/-- Once a bounded sample fails, observing another message does not clear the failure. -/
private theorem observe_bad {hs : BatchHashes} {s : V7ChState} (bad : V7ChState.ok s = false)
    (x : Observation Goldilocks GoldilocksExt5 Digest64) :
    (v7Challenger hs).observe s x = s := by
  simp [v7Challenger, bad]

private theorem observe_all_bad {hs : BatchHashes} {s : V7ChState} (bad : V7ChState.ok s = false)
    (xs : List (Observation Goldilocks GoldilocksExt5 Digest64)) :
    (v7Challenger hs).observeAll s xs = s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    unfold Challenger.observeAll at ih ⊢
    rw [List.foldl_cons, observe_bad bad, ih]

private theorem sample_bad {hs : BatchHashes} {s : V7ChState} (bad : V7ChState.ok s = false) :
    (v7Challenger hs).sampleExt s = (0, s) := by
  simp [v7Challenger, bad]

private theorem sample_ok {hs : BatchHashes} {s : V7ChState}
    (nz : ((v7Challenger hs).sampleExt s).1 ≠ 0) :
    V7ChState.ok ((v7Challenger hs).sampleExt s).2 = true := by
  cases h : V7ChState.ok s with
  | false => rw [sample_bad h] at nz; exact False.elim (nz rfl)
  | true =>
    cases sample : BatchHashes.sampleExt hs 64 (V7ChState.inner s) with
    | mk c x =>
      cases x <;> simp [v7Challenger, h, sample] at nz ⊢

private theorem main_ok {hs : BatchHashes} {s : V7ChState} {i : Nat}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath}
    (valid : zetaOk proof (mainChallenges (v7Challenger hs)
      ((v7Challenger hs).observe s (observeNat i)) proof).zeta = true) :
    V7ChState.ok s = true ∧ V7ChState.ok (mainChallenges (v7Challenger hs)
      ((v7Challenger hs).observe s (observeNat i)) proof).state = true := by
  have nz := (Bool.and_eq_true_iff.mp valid).1
  simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at nz
  constructor
  · cases h : V7ChState.ok s with
    | true => rfl
    | false =>
      unfold mainChallenges at nz
      simp only [observe_bad h, observe_all_bad h, sample_bad h, ne_eq, not_true_eq_false] at nz
  · unfold mainChallenges at nz ⊢
    exact sample_ok nz

private theorem draw_ok {hs : BatchHashes} {s : V7ChState}
    {xs : List (Observation Goldilocks GoldilocksExt5 Digest64)}
    (ok : V7ChState.ok (lookupChallenges (v7Challenger hs)
      ((v7Challenger hs).observeAll s xs)).2.2 = true) : V7ChState.ok s = true := by
  cases h : V7ChState.ok s with
  | true => rfl
  | false =>
    unfold lookupChallenges at ok
    simp only [observe_all_bad h, observe_bad h, sample_bad h, h, Bool.false_eq_true] at ok

/-- The transparent verifier checks zeta at every shard. Its nonzero
test rules out bounded sampler exhaustion, which returns zero and keeps
a failed state for each subsequent operation. -/
private def transparentShardWith (hs : BatchHashes) (k : DecodedV7Key)
    (z0 beta gamma : GoldilocksExt5) (s : V7ChState)
    (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (hdr : ShardHeader Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath) : Prop :=
  let chal := v7Challenger hs
  let ch := mainChallenges chal (chal.observe s (observeNat i)) proof
  let acc := claimsAccumulator beta gamma hdr.claims
  let claims := openingClaimsPinned k.sys proof ch.zeta z0 pins
  shapeOk k.sys proof = true ∧ hdr.active = proof.active ∧
  hdr.stage1Commit = proof.stage1Commit ∧ hdr.logDegrees = proof.logDegrees ∧
  acc.1 = true ∧ V7ChState.ok ch.state = true ∧
  zetaOk proof ch.zeta = true ∧
  pinningPointOk k.sys.fri.logBlowup proof z0 = true ∧
  tensorCapOk k.sys.fri (claimShape claims) = true ∧
  verifyClaimsFromTensorMultiArity (prunedMmcs (BatchHashes.base hs))
    (prunedMmcs (BatchHashes.ext hs)) chal ch.state k.sys.fri claims proof.openingProof = true ∧
  constraintsOk k.sys proof beta gamma acc.2 ch.alpha ch.zeta = true

private theorem transparent_shard {hs : BatchHashes} {k : DecodedV7Key}
    {z0 beta gamma : GoldilocksExt5} {s : V7ChState}
    {pins : Array (Array GoldilocksExt5)} {i : Nat}
    {hdr : ShardHeader Goldilocks Digest64}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath}
    (ok : shardOkPinned true (prunedMmcs (BatchHashes.base hs))
      (prunedMmcs (BatchHashes.ext hs)) (v7Challenger hs) k.sys s beta gamma z0 i hdr pins proof =
        true) :
    V7ChState.ok s = true ∧ transparentShardWith hs k z0 beta gamma s pins i hdr proof := by
  simp only [shardOkPinned, checkAfterChallengesPinned, Bool.and_eq_true,
    beq_iff_eq, ↓reduceIte, and_assoc] at ok
  obtain ⟨shape, act, stage, degree, acc, zeta, rest⟩ := ok
  obtain ⟨valid, health⟩ := main_ok zeta
  exact ⟨valid, shape, act, stage, degree, acc, health, zeta, rest⟩

private def transparentChecksWith (hs : BatchHashes) (init : V7ChState)
    (k : DecodedV7Key) (pb : TransparentBatch) : Prop :=
  let chal := v7Challenger hs
  let pre := pb.batch.preamble
  let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pre))
  let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
  let msgs := messagesAccumulator lc.1 lc.2.1
    (pre.messages.toList.map fun m => (m.args, m.multiplicity))
  pre.headers.size ≠ 0 ∧ pre.headers.size = pb.batch.proofs.size ∧
  pinsOk k.sys pre pb.pinned = true ∧ V7ChState.ok z0.2 = true ∧ V7ChState.ok lc.2.2 = true ∧
  msgs.1 = true ∧
  pb.batch.proofs.foldl (fun total proof => total + residual proof) msgs.2 = 0 ∧
  ∀ pair shard, (pair, shard) ∈ (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx →
    transparentShardWith hs k z0.1 lc.1 lc.2.1 lc.2.2 (pb.pinned.getD shard #[]) shard pair.1 pair.2

private theorem transparent_checks {hs : BatchHashes} {init : V7ChState}
    {k : DecodedV7Key} {pb : TransparentBatch}
    (h : verifyBatchPinned true (prunedMmcs (BatchHashes.base hs))
      (prunedMmcs (BatchHashes.ext hs)) (v7Challenger hs) init k.sys pb = true) :
    transparentChecksWith hs init k pb := by
  simp only [verifyBatchPinned, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  have positive := h.1.1.1
  have size := h.1.1.2
  have witness : ∃ pair i,
      (pair, i) ∈ (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx := by
    have ne : (pb.batch.preamble.headers.toList.zip pb.batch.proofs.toList).zipIdx ≠ [] := by
      intro empty
      have e := congrArg List.length empty
      simp only [List.length_zipIdx, List.length_zip, Array.length_toList, size,
        List.length_nil] at e
      exact positive (size.trans ((Nat.min_self _).symm.trans e))
    obtain ⟨⟨p, i⟩, mem⟩ := List.exists_mem_of_ne_nil _ ne
    exact ⟨p, i, mem⟩
  obtain ⟨p, i, mem⟩ := witness
  have valid := (transparent_shard (k := k) (List.all_eq_true.mp h.2.1.2 (p, i) mem)).1
  refine ⟨positive, size, h.1.2, draw_ok valid, valid, h.2.1.1, h.2.2, ?_⟩
  intro pair j occurs
  exact (transparent_shard (k := k) (List.all_eq_true.mp h.2.1.2 (pair, j) occurs)).2

/-- All transparent checks use the deployed seed, branch and hash domains. -/
def TransparentChecks (H : Oracle) (k : DecodedV7Key) (pb : TransparentBatch) : Prop :=
  transparentChecksWith (batch H) (beginBatch H k) k pb

/-- The executed transparent callback supplies a nonempty batch, an exact
multi-arity opening verification and a healthy transcript for every shard. -/
theorem accepted_transparent_batch (ok : verify H false vk wire env = .ok ()) :
    ∃ (k : DecodedV7Key) (rows : Array (Array Goldilocks)) (pb : TransparentBatch),
      key H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      decodeV7ProofBytes (env.extract 141 env.size) = some pb ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      v7BatchPreambleOkWith ixV7RomPolicy false 0 0 k.sys pb = true ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = rows ∧
      CanonicalPow k.sys.fri pb ∧
      verifyBatchPinned true (inputMmcs H) (friMmcs H) (challenger H)
        (beginBatch H k) k.sys pb = true ∧ TransparentChecks H k pb := by
  obtain ⟨_, _, _, dig, rows, read, framed, _, mode⟩ := accepted ok
  simp only [Bool.false_eq_true, ↓reduceIte] at mode
  obtain ⟨k, hk, eq, call⟩ := mode
  have floor : meetsCdhz25FloorFri 0 k.sys.fri = true := (accepted_floor ok : ∀ k,
    key H vk = some k → meetsCdhz25FloorFri 0 k.sys.fri = true) k hk
  have multi := decide_eq_true (meetsCdhz25FloorFri_cases floor).2.2.2.2.1
  unfold check verifyProtocolV7DecodedWith at call
  split at call
  · rename_i pb hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at call
    obtain ⟨⟨⟨pre, same⟩, pow⟩, verified⟩ := call
    rw [multi] at verified
    exact ⟨k, rows, pb, hk, eq, read, framed, dig, hp, floor, pre, same,
      canonical k.sys.fri pb pow, verified, transparent_checks (k := k) verified⟩
  · cases call

/-- Every claim and opening here is computed from the corresponding
header, shard proof, challenge state and ordered pin vector. -/
private def zkShardWith (hs : BatchHashes) (k : DecodedV7ZkKey)
    (z0 beta gamma : GoldilocksExt5) (s : V7ChState)
    (pins : Array (Array GoldilocksExt5)) (shard : Nat)
    (hdr : ShardHeader Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath) : Prop :=
  let ch := mainChallenges (v7Challenger hs) ((v7Challenger hs).observe s (observeNat shard)) proof
  let acc := claimsAccumulator beta gamma hdr.claims
  let claims := openingClaimsPinnedZk k.sys proof ch.zeta z0 pins
  shapeOkZk k.hidingParams k.sys proof = true ∧
  hdr.active = proof.active ∧ hdr.stage1Commit = proof.stage1Commit ∧
  hdr.logDegrees = proof.logDegrees ∧ acc.1 = true ∧
  V7ChState.ok ch.state = true ∧
  zetaOkZk k.sys proof ch.zeta = true ∧
  pinningPointOkZk k.sys.fri.logBlowup proof z0 = true ∧
  tensorCapOk k.sys.fri (claimShape claims) = true ∧
  verifyClaimsFromTensorMultiArity (hidingMmcs (prunedMmcs (BatchHashes.zkBase hs)))
    (hidingMmcs (prunedMmcs (BatchHashes.zkExt hs))) (v7Challenger hs)
    ch.state k.sys.fri claims proof.openingProof = true ∧
  constraintsOkZk k.sys proof beta gamma acc.2 ch.alpha ch.zeta = true

/-- The hiding call on the decoded batch, including its exact transcript
and the final residual balance. There is one proof for every header. -/
private def zkChecksWith (hs : BatchHashes) (init : V7ChState)
    (k : DecodedV7ZkKey) (pb : HiddenBatch) : Prop :=
  let chal := v7Challenger hs
  let pre := pb.batch.preamble
  let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pre))
  let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
  let msgs := messagesAccumulator lc.1 lc.2.1
    (pre.messages.toList.map fun m => (m.args, m.multiplicity))
  pre.headers.size ≠ 0 ∧ pre.headers.size = pb.batch.proofs.size ∧
  pinsOk k.sys pre pb.pinned = true ∧ V7ChState.ok z0.2 = true ∧ V7ChState.ok lc.2.2 = true ∧
  msgs.1 = true ∧
  pb.batch.proofs.foldl (fun total proof => total + residual proof) msgs.2 = 0 ∧
  ∀ pair shard, (pair, shard) ∈ (pre.headers.toList.zip pb.batch.proofs.toList).zipIdx →
    zkShardWith hs k z0.1 lc.1 lc.2.1 lc.2.2 (pb.pinned.getD shard #[]) shard pair.1 pair.2

private theorem zk_checks {hs : BatchHashes} {init : V7ChState}
    {k : DecodedV7ZkKey} {pb : HiddenBatch}
    (h : verifyBatchPinnedZk hs true k.hidingParams
      init k.sys pb = true) : zkChecksWith hs init k pb := by
  unfold verifyBatchPinnedZk at h
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ↓reduceIte] at h
  refine ⟨h.1.1.1, h.1.1.2, h.1.2, h.2.1.1, h.2.1.2, h.2.2.1.1, h.2.2.2, ?_⟩
  intro pair i occurs
  have step := List.all_eq_true.mp h.2.2.1.2 (pair, i) occurs
  simp only [Bool.and_eq_true, beq_iff_eq, and_assoc] at step
  exact step

/-- Instantiate both hiding hashers, the challenger, the transcript seed
and the exact two lookup draws with the single table of the envelope. -/
def ZkChecks (H : Oracle) (k : DecodedV7ZkKey) (pb : HiddenBatch) :=
  zkChecksWith (batch H) (beginZkBatch H k) k pb

/-- The executed hiding callback verifies the opening claims from its own
shard challenges with salted base and extension rows on the same table. -/
theorem accepted_hiding_batch (ok : verify H true vk wire env = .ok ()) :
    ∃ (k : DecodedV7ZkKey) (rows : Array (Array Goldilocks)) (pb : HiddenBatch),
      zkKey H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      decodeV7ZkProofBytes (env.extract 141 env.size) = some pb ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      v7BatchPreambleOkWith ixV7RomPolicy true k.hidingParams.minLogDegree
        k.hidingParams.randomizerWidth k.sys pb = true ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = rows ∧
      CanonicalPow k.sys.fri pb ∧ ZkChecks H k pb := by
  obtain ⟨_, _, _, dig, rows, read, framed, _, mode⟩ := accepted ok
  simp only [↓reduceIte] at mode
  obtain ⟨k, hk, eq, call⟩ := mode
  have floor : meetsCdhz25FloorFri 0 k.sys.fri = true := (accepted_floor ok : ∀ k,
    zkKey H vk = some k → meetsCdhz25FloorFri 0 k.sys.fri = true) k hk
  have multi := decide_eq_true (meetsCdhz25FloorFri_cases floor).2.2.2.2.1
  unfold checkZk verifyProtocolV7ZkDecodedWith at call
  split at call
  · rename_i pb hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at call
    obtain ⟨⟨⟨pre, same⟩, pow⟩, verified⟩ := call
    rw [multi] at verified
    exact ⟨k, rows, pb, hk, eq, read, framed, dig, hp, floor, pre, same,
      canonical k.sys.fri pb pow, zk_checks (k := k) verified⟩
  · cases call

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_floor

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted_transparent_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_transparent_batch

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.accepted_hiding_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_hiding_batch

end Ix.Cert.Whir.SingleDigest.Direct
