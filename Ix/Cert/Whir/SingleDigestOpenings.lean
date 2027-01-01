import Ix.Cert.Whir.SingleDigestFri

/-! # From direct v7 envelope bytes to every opening on the accepted transcript

The shard number, hidden or transparent hashers, lookup draws, pin vector
and starting state for the folded opening proof are computed from the
same decoded batch. No path, transcript, tree or database witness is
assumed. Root output evidence is for the actual hash function on this
table. Membership in a compressed oracle database is a separate question.
-/

set_option autoImplicit false

namespace Ix.Cert.Whir.SingleDigest.Direct

open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 (Goldilocks GoldilocksExt5 Digest64 prunedMmcs)
open Cryptix.CertiFRI.P3.V7 (Blake2bDomain)
open Cryptix.CertiFRI.P3.Wire (decodeClaims encodeClaims)
open Cryptix.CertiFRI.P3.CommitOutputs (IsHashOutput forall_commitment_openingClaimsPinned)
open Cryptix.Merkle.Blake2b8Way (baseRowBytes ext5RowBytes saltedBaseRowBytes saltedExt5RowBytes)
open Ix.Cert.MultiStark.V7PureVerifier (ixV7RomPolicy)
open _root_.MultiStark.V7.PureVerifierV7
open private BatchHashes BatchHashes.base BatchHashes.ext BatchHashes.zkBase BatchHashes.zkExt
  V7ChState v7Challenger openingClaimsPinnedZk from MultiStark.Modules.V7.PureVerifierV7
open private batch hasher from Ix.Cert.Whir.SingleDigestDirect
open private transparentChecksWith transparentShardWith zkChecksWith zkShardWith
  from Ix.Cert.Whir.SingleDigestBatch

namespace Openings

/-- The stages of this shard and the fixed commitment of its system
use the input hasher. Every folding round uses the extension hasher. -/
def ShardRoots {T U P : Type} (ih : MerkleHasher T Digest64) (fh : MerkleHasher U Digest64)
    (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 P P) : Prop :=
  IsHashOutput ih proof.stage1Commit ∧ IsHashOutput ih proof.stage2Commit ∧
  IsHashOutput ih proof.quotientCommit ∧
  (∀ c, sys.preprocessedCommit = some c → IsHashOutput ih c) ∧
  ∀ i (hi : i < proof.openingProof.commitPhaseCommits.size),
    IsHashOutput fh proof.openingProof.commitPhaseCommits[i]

private theorem zk_commitments {P : Digest64 → Prop} (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath)
    (zeta z0 : GoldilocksExt5) (pins : Array (Array GoldilocksExt5))
    (h : ∀ i (hi : i < (openingClaimsPinnedZk sys proof zeta z0 pins).size),
      P (openingClaimsPinnedZk sys proof zeta z0 pins)[i].commitment) :
    P proof.stage1Commit ∧ P proof.stage2Commit ∧ P proof.quotientCommit ∧
      ∀ c, sys.preprocessedCommit = some c → P c := by
  unfold openingClaimsPinnedZk at h
  cases hc : sys.preprocessedCommit with
  | none =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun _ hc' => by cases hc'⟩
  | some c =>
    simp only [hc] at h
    refine ⟨by simpa using h 0 (by simp), by simpa using h 1 (by simp),
      by simpa using h 2 (by simp), fun c' hc' => ?_⟩
    cases hc'
    simpa using h 3 (by simp)

/-- The exact opening proof after the transparent shard's main challenges. -/
private def plainAt (hs : BatchHashes) (k : DecodedV7Key)
    (z0 : GoldilocksExt5) (s : V7ChState) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath) : Prop :=
  let chal := v7Challenger hs
  let ch := mainChallenges chal (chal.observe s (observeNat i)) proof
  let claims := openingClaimsPinned k.sys proof ch.zeta z0 pins
  let ih := BatchHashes.base hs
  let fh := BatchHashes.ext hs
  Tensor (prunedMmcs ih) (prunedMmcs fh) (Pruned ih) (Pruned fh) chal ch.state
    k.sys.fri claims proof.openingProof ∧ ShardRoots ih fh k.sys proof

private theorem plain_at {hs : BatchHashes} {k : DecodedV7Key}
    {z0 beta gamma : GoldilocksExt5} {s : V7ChState}
    {pins : Array (Array GoldilocksExt5)} {i : Nat}
    {hdr : ShardHeader Goldilocks Digest64}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 TransparentPath TransparentPath}
    (checked : transparentShardWith hs k z0 beta gamma s pins i hdr proof) :
    plainAt hs k z0 s pins i proof := by
  have call := checked.2.2.2.2.2.2.2.2.2.1
  obtain ⟨trace, inputs, rounds⟩ := transparent call
  obtain ⟨st1, st2, quot, fixed⟩ := forall_commitment_openingClaimsPinned
    (P := IsHashOutput (BatchHashes.base hs)) k.sys proof _ z0 pins inputs
  exact ⟨trace, st1, st2, quot, fixed, rounds⟩

/-- Hiding checks derive the auxiliary salt rows from the supplied
openings on the same challenge chain. -/
private def hiddenAt (hs : BatchHashes) (k : DecodedV7ZkKey)
    (z0 : GoldilocksExt5) (s : V7ChState) (pins : Array (Array GoldilocksExt5)) (i : Nat)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath) : Prop :=
  let chal := v7Challenger hs
  let ch := mainChallenges chal (chal.observe s (observeNat i)) proof
  let claims := openingClaimsPinnedZk k.sys proof ch.zeta z0 pins
  let ih := BatchHashes.zkBase hs
  let fh := BatchHashes.zkExt hs
  Tensor (hidingMmcs (prunedMmcs ih)) (hidingMmcs (prunedMmcs fh)) (Salted ih) (Salted fh)
    chal ch.state k.sys.fri claims proof.openingProof ∧ ShardRoots ih fh k.sys proof

private theorem hidden_at {hs : BatchHashes} {k : DecodedV7ZkKey}
    {z0 beta gamma : GoldilocksExt5} {s : V7ChState}
    {pins : Array (Array GoldilocksExt5)} {i : Nat}
    {hdr : ShardHeader Goldilocks Digest64}
    {proof : Proof Goldilocks GoldilocksExt5 Digest64 HiddenPath HiddenPath}
    (checked : zkShardWith hs k z0 beta gamma s pins i hdr proof) :
    hiddenAt hs k z0 s pins i proof := by
  have call := checked.2.2.2.2.2.2.2.2.2.1
  obtain ⟨trace, inputs, rounds⟩ := hiding_tensor call
  obtain ⟨st1, st2, quot, fixed⟩ := zk_commitments
    (P := IsHashOutput (BatchHashes.zkBase hs)) k.sys proof _ z0 pins inputs
  exact ⟨trace, st1, st2, quot, fixed, rounds⟩

private theorem same_index {A B : Type} (headers : Array A) (proofs : Array B)
    (size : headers.size = proofs.size) (i : Nat) (hi : i < proofs.size) :
    ∃ hdr, ((hdr, proofs[i]), i) ∈ (headers.toList.zip proofs.toList).zipIdx := by
  have len : i < (headers.toList.zip proofs.toList).zipIdx.length := by simp [size, hi]
  have mem := List.getElem_mem len
  simp only [List.getElem_zipIdx, List.getElem_zip, Array.getElem_toList, Nat.zero_add] at mem
  exact ⟨_, mem⟩

private def plainOpenings (hs : BatchHashes) (init : V7ChState)
    (k : DecodedV7Key) (pb : TransparentBatch) : Prop :=
  let chal := v7Challenger hs
  let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pb.batch.preamble))
  let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
  ∀ i (hi : i < pb.batch.proofs.size),
    plainAt hs k z0.1 lc.2.2 (pb.pinned.getD i #[]) i pb.batch.proofs[i]

private theorem plain_batch {hs : BatchHashes} {init : V7ChState}
    {k : DecodedV7Key} {pb : TransparentBatch}
    (checks : transparentChecksWith hs init k pb) :
    plainOpenings hs init k pb := by
  intro i hi
  have size := checks.2.1
  obtain ⟨hdr, mem⟩ := same_index _ _ size i hi
  have step := checks.2.2.2.2.2.2.2 _ i mem
  exact plain_at step

private def hiddenOpenings (hs : BatchHashes) (init : V7ChState)
    (k : DecodedV7ZkKey) (pb : HiddenBatch) : Prop :=
  let chal := v7Challenger hs
  let z0 := chal.sampleExt (chal.observeAll init (batchFirstMessage k.sys pb.batch.preamble))
  let lc := lookupChallenges chal (chal.observeAll z0.2 (pinnedMessage pb.pinned))
  ∀ i (hi : i < pb.batch.proofs.size),
    hiddenAt hs k z0.1 lc.2.2 (pb.pinned.getD i #[]) i pb.batch.proofs[i]

private theorem hidden_batch {hs : BatchHashes} {init : V7ChState}
    {k : DecodedV7ZkKey} {pb : HiddenBatch}
    (checks : zkChecksWith hs init k pb) : hiddenOpenings hs init k pb := by
  intro i hi
  have size := checks.2.1
  obtain ⟨hdr, mem⟩ := same_index _ _ size i hi
  have step := checks.2.2.2.2.2.2.2 _ i mem
  exact hidden_at step

/-- All opening proofs, on the original shard numbering. -/
def Transparent (H : Oracle) (k : DecodedV7Key) (pb : TransparentBatch) : Prop :=
  plainOpenings (batch H) (beginBatch H k) k pb

/-- All hiding openings, including the salts selected by the verifier. -/
def Hidden (H : Oracle) (k : DecodedV7ZkKey) (pb : HiddenBatch) : Prop :=
  hiddenOpenings (batch H) (beginZkBatch H k) k pb

variable {H : Oracle} {vk wire env : ByteArray}

/-- A root has a single byte-table preimage in one of the two Merkle
domains of the selected mode. The input differs from any claim query,
without any assertion about distinct outputs. -/
def Reply (H : Oracle) (zk : Bool) (root : Digest64) : Prop :=
  ∃ (domain : Blake2bDomain) (payload : ByteArray),
    (domain = (if zk then .v7ZkMerkleLeaf else .v7MerkleLeaf) ∨
     domain = (if zk then .v7ZkMerkleCompress else .v7MerkleCompress)) ∧
    (∀ wire, query domain payload ≠ query .v7Claim wire) ∧ H (query domain payload) = root

def ShardReplies {P : Type} (H : Oracle) (zk : Bool) (sys : System Goldilocks Digest64)
    (proof : Proof Goldilocks GoldilocksExt5 Digest64 P P) : Prop :=
  Reply H zk proof.stage1Commit ∧ Reply H zk proof.stage2Commit ∧
  Reply H zk proof.quotientCommit ∧
  (∀ c, sys.preprocessedCommit = some c → Reply H zk c) ∧
  ∀ i (hi : i < proof.openingProof.commitPhaseCommits.size),
    Reply H zk proof.openingProof.commitPhaseCommits[i]

private theorem output_reply {T : Type} (H : Oracle) (zk : Bool)
    (encode : Array T → ByteArray) {root : Digest64}
    (ok : IsHashOutput (hasher (whir H)
      (if zk then .v7ZkMerkleLeaf else .v7MerkleLeaf)
      (if zk then .v7ZkMerkleCompress else .v7MerkleCompress) encode) root) :
    Reply H zk root := by
  rcases ok with ⟨row, h⟩ | ⟨l, r, h⟩
  · refine ⟨_, encode row, .inl rfl, ?_, h⟩
    intro wire eq
    have impossible := (query_eq_iff.mp eq).1
    cases zk <;> contradiction
  · refine ⟨_, l.toBytes ++ r.toBytes, .inr rfl, ?_, h⟩
    intro wire eq
    have impossible := (query_eq_iff.mp eq).1
    cases zk <;> contradiction

theorem Transparent.replies {k : DecodedV7Key} {pb : TransparentBatch}
    (opened : Transparent H k pb) (i : Nat) (hi : i < pb.batch.proofs.size) :
    ShardReplies H false k.sys pb.batch.proofs[i] := by
  obtain ⟨one, two, quotient, fixed, rounds⟩ := (opened i hi).2
  exact ⟨output_reply H false baseRowBytes one, output_reply H false baseRowBytes two,
    output_reply H false baseRowBytes quotient,
    fun c hc => output_reply H false baseRowBytes (fixed c hc),
    fun j hj => output_reply H false ext5RowBytes (rounds j hj)⟩

theorem Hidden.replies {k : DecodedV7ZkKey} {pb : HiddenBatch}
    (opened : Hidden H k pb) (i : Nat) (hi : i < pb.batch.proofs.size) :
    ShardReplies H true k.sys pb.batch.proofs[i] := by
  obtain ⟨one, two, quotient, fixed, rounds⟩ := (opened i hi).2
  exact ⟨output_reply H true saltedBaseRowBytes one, output_reply H true saltedBaseRowBytes two,
    output_reply H true saltedBaseRowBytes quotient,
    fun c hc => output_reply H true saltedBaseRowBytes (fixed c hc),
    fun j hj => output_reply H true saltedExt5RowBytes (rounds j hj)⟩

/-- F9 00 fixes the input rows, per-shard transcripts, checked paths,
folding commitments, and canonical witness conditions on one oracle. -/
theorem accepted_transparent (ok : verify H false vk wire env = .ok ()) :
    ∃ (k : DecodedV7Key) (rows : Array (Array Goldilocks)) (pb : TransparentBatch),
      key H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      decodeV7ProofBytes (env.extract 141 env.size) = some pb ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      v7BatchPreambleOkWith ixV7RomPolicy false 0 0 k.sys pb = true ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = rows ∧
      CanonicalPow k.sys.fri pb ∧ TransparentChecks H k pb ∧ Transparent H k pb ∧
      ∀ i (hi : i < pb.batch.proofs.size), ShardReplies H false k.sys pb.batch.proofs[i] := by
  obtain ⟨k, rows, pb, hk, vkEq, read, framed, dig, body, floor, pre, pub, pow, _, checks⟩ :=
    accepted_transparent_batch ok
  have opened : Transparent H k pb := plain_batch checks
  exact ⟨k, rows, pb, hk, vkEq, read, framed, dig, body, floor, pre, pub, pow, checks,
    opened, opened.replies⟩

/-- F9 02 uses the actual layout-9 reader and hiding proof body.
The salt extension, transcript and fold rows are all derived. -/
theorem accepted_hiding (ok : verify H true vk wire env = .ok ()) :
    ∃ (k : DecodedV7ZkKey) (rows : Array (Array Goldilocks)) (pb : HiddenBatch),
      zkKey H vk = some k ∧ env.extract 13 77 = k.vkDigest64.toBytes ∧
      decodeClaims wire = some rows ∧ wire = encodeClaims rows ∧
      env.extract 77 141 = (H (query .v7Claim wire)).toBytes ∧
      decodeV7ZkProofBytes (env.extract 141 env.size) = some pb ∧
      meetsCdhz25FloorFri 0 k.sys.fri = true ∧
      v7BatchPreambleOkWith ixV7RomPolicy true k.hidingParams.minLogDegree
        k.hidingParams.randomizerWidth k.sys pb = true ∧
      pb.batch.preamble.headers.foldl (fun acc h => acc ++ h.claims) #[] = rows ∧
      CanonicalPow k.sys.fri pb ∧ ZkChecks H k pb ∧ Hidden H k pb ∧
      ∀ i (hi : i < pb.batch.proofs.size), ShardReplies H true k.sys pb.batch.proofs[i] := by
  obtain ⟨k, rows, pb, hk, vkEq, read, framed, dig, body, floor, pre, pub, pow, checks⟩ :=
    accepted_hiding_batch ok
  have opened : Hidden H k pb := hidden_batch checks
  exact ⟨k, rows, pb, hk, vkEq, read, framed, dig, body, floor, pre, pub, pow, checks,
    opened, opened.replies⟩

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.Transparent.replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transparent.replies

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.Hidden.replies' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Hidden.replies

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_transparent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_transparent

/-- info: 'Ix.Cert.Whir.SingleDigest.Direct.Openings.accepted_hiding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms accepted_hiding

end Openings
end Ix.Cert.Whir.SingleDigest.Direct
