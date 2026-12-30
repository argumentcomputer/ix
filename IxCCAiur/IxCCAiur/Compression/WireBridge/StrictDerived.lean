import IxCCAiur.Compression.WireBridge.StrictKeyed
import IxCCAiur.Compression.WireBridge.ProofLayoutDerived
import IxCCAiur.Compression.WireBridge.PcsLayoutDerived
import IxCCAiur.Compression.WireBridge.InputLayoutDerived

/-! # The strict root entry with the layout checks derived (`WireBridge.StrictDerived`)

The three layout checks of `shardRestB` relate the mirror's decoded opening proof to CertiFRI's:
`proofLayoutOk` (`proofLayoutOk_of_root`), `pcsLayoutOk` (`pcsLayoutOk_shardClaims`) and
`inputLayoutOk` (`inputLayoutOk_of_root`) follow from the mirror's acceptance, the key checks and
the other per-shard checks. `shardCoreB` is `shardRestB` without them: the challenger-buffer
bounds, CertiFRI's shape check, `zetaOk`, `pinningPointOk`, the mirror's shape checks and the byte
checks of the witnesses and opened words.

`verifyBatchBytesPinned_of_strictDerived`: acceptance of `verifyRootBytesStrictDerived`, with
`decodeKey`, `keyOk` and `programKeyBoundsOk` on the key, gives CertiFRI's pinned verifier.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- `shardRestB` without the three layout checks. -/
def shardCoreBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (a : PinnedBatch) (i : Nat)
    (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide ((challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
      ≤ 1024 * 2 ^ 64)
    && Stark.shapeOkWith qlog S P
    && zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1
    && shardMirrorShapeOk m p
    && witnessBytesOk p.openingProof
    && pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof
    && openedBytesOk p.openingProof

theorem shardRestB_eq (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) :
    shardRestBQ qlog k m S mb a i p P =
      (proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof
        && pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
        && inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof
        && shardCoreBQ qlog k m S a i p P) := by
  unfold shardRestBQ shardCoreBQ
  cases proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof <;>
    cases pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) <;>
    cases inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof <;>
    simp

/-- `restKeyedAtB` with `shardCoreB` in place of `shardRestB`. -/
def restDerivedAtBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Bool :=
  decide ((challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide ((challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardCoreBQ qlog k m S a i p P
      | _, _ => false

/-- `restDerivedAtB` on the decoded bytes, false when the batch or the system does not decode. -/
def restDerivedBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    restDerivedAtBQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- **The strict root entry with the layout checks derived**: the mirror's root verifier, at most
one claim no longer than the key's longest lookup message, and `restDerivedB`. -/
def verifyRootBytesStrictDerivedQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restDerivedBQ qlog kb pb k
      | none => false

/-- `verifyRootBytesStrictDerivedQ` with the shipped shape check. -/
abbrev verifyRootBytesStrictDerived := verifyRootBytesStrictDerivedQ Stark.quotientLog

/-- **The derived strict entry without the quotient-domain bound**: the per-shard shape check is
`Stark.shapeOkWeak` (`k ≤ maxLogDegree` for every active circuit), the bound the in-circuit verifier
enforces. -/
abbrev verifyRootBytesStrictDerivedWeak := verifyRootBytesStrictDerivedQ (fun _ => 0)

/-- **The derived strict entry gives CertiFRI's pinned verifier, under key checks alone.** If
`verifyRootBytesStrictDerived` accepts `kb`, `cb`, `pb`, `decodeKey kb = some k`,
`Pinned.keyOk k` and the key passes `FixedTables.programKeyBoundsOk`, then
`Pinned.verifyBatchBytesPinned kb cb pb` accepts. -/
theorem verifyBatchBytesPinnedQ_of_strictDerived {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerivedQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
      pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictDerivedQ, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQ_of_strictKeyed (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3)
    (r4 := r4) (r5 := r5) (r6 := r6) (r7 := r7) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3)
    (s4 := s4) (s5 := s5) (s6 := s6) (s7 := s7) ?_ hk hkey hunseg hwt hbounds
  simp only [verifyRootBytesStrictKeyedQ, hk, hacc, hone, beq_self_eq_true, Bool.true_and]
  unfold restDerivedBQ at hrest
  unfold restKeyedBQ
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [ha, hS] at hrest ⊢
      unfold restDerivedAtBQ at hrest
      unfold restKeyedAtBQ
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrest ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun i hi => ?_⟩
      have hi' := h4 i hi
      split at hi'
      · rename_i p P hp hP
        simp only [hp, hP]
        have hcore := hi'
        simp only [shardCoreBQ, Bool.and_eq_true] at hcore
        obtain ⟨⟨⟨⟨⟨⟨⟨-, hshape⟩, -⟩, -⟩, hms⟩, -⟩, hbuf⟩, -⟩ := hcore
        have hlay := proofLayoutOk_of_root hacc hk hkey ha hS hp hP hshape
        rw [shardRestB_eq, hlay, pcsLayoutOk_shardClaims hacc hk hkey ha hS hp hP hshape,
          inputLayoutOk_of_root hacc hk hkey ha hS hp hP hshape hms hlay hbuf, hi']
        rfl
      · exact absurd hi' (by simp)

/-- `verifyBatchBytesPinnedQ_of_strictDerived` with the shipped shape check. -/
theorem verifyBatchBytesPinned_of_strictDerived
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerived r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  rw [Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_q]
  exact verifyBatchBytesPinnedQ_of_strictDerived (qlog := Stark.quotientLog) h hk hkey hunseg hwt hbounds

/-- **The weak derived strict entry gives CertiFRI's pinned verifier without the quotient-domain
bound, under key checks alone.** If `verifyRootBytesStrictDerivedWeak` accepts `kb`, `cb`, `pb`,
`decodeKey kb = some k`, `Pinned.keyOk k` and the key passes `FixedTables.programKeyBoundsOk`,
then `Pinned.verifyBatchBytesPinnedWeak kb cb pb` accepts. CertiFRI's soundness and knowledge
soundness theorems hold for that verifier with the bounds of the shipped one
(`CryptixProofs.CertiFRI.P3.VerifyBytesPinnedWeak`). -/
theorem verifyBatchBytesPinnedWeak_of_strictDerived
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictDerivedWeak r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb
      pb = true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak kb cb pb = true :=
  verifyBatchBytesPinnedQ_of_strictDerived (qlog := fun _ => 0) h hk hkey hunseg hwt hbounds

end WireBridge

namespace WireBridge.MirrorFixture

open StarkWire CompressWrapPure

/-! ## Non-vacuity

On the three honest batches of `MirrorFixture` the derived strict entry accepts; it rejects the
batch with a changed claimed value. -/

/-- The derived strict entry at zero reserved words and the statement digest of the key and
claims bytes. -/
def strictDerivedAccepts (f : Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrictDerived 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

#guard fixtures.all strictDerivedAccepts

#guard fixtures.all fun f => !strictDerivedAccepts (changedPin f)

end WireBridge.MirrorFixture
