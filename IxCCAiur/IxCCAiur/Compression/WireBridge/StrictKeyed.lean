import IxCCAiur.Compression.WireBridge.StrictEntry
import Ix.Cert.MultiStark.KeyBounds
import Ix.Cert.MultiStark.FixedTablesCore

/-! # The strict root entry with the tensor cap moved to the key (`WireBridge.StrictKeyed`)

`verifyRootBytesStrict` checks CertiFRI's tensor cap `tensorCapOk` on every shard. The cap
depends on a shard only through the widths and the opening counts its key fixes:
`KeyBounds.tensorCapOk_of_keyOk` derives it from CertiFRI's shape check of the shard, the key's
admissibility and the per-key check `KeyBounds.tensorKeyOk`, which `ix verify`'s key check makes
(`FixedTables.programKeyBoundsOk`, part of `programKeyCheck`).

`verifyRootBytesStrictKeyed` is `verifyRootBytesStrict` without the per-shard cap;
`verifyBatchBytesPinned_of_strictKeyed` gives CertiFRI's pinned verifier from it, `decodeKey`,
`keyOk` and `programKeyBoundsOk`, all checks on the key.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

open MirrorFixture in
/-- `MirrorFixture.shardB` without the tensor cap. -/
def shardRestBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest) (mb : StarkWire.BatchProof)
    (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof) : Bool :=
  decide ((challenger3V6Batch.observeAll (shardState k S a i) (secondMessage P)).input.size
      ≤ 1024 * 2 ^ 64)
    && Stark.shapeOkWith qlog S P
    && zetaOk P (mainChallenges challenger3V6Batch (shardState k S a i) P).zeta
    && pinningPointOk S.fri.logBlowup P (zOf (v6BatchInit k) S a).1
    && proofLayoutOk (claimShape (shardClaims k S a i P)) P.openingProof
    && shardMirrorShapeOk m p
    && pcsLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P)
    && witnessBytesOk p.openingProof
    && pcsBufferOk (mainChallenges challenger3V6Batch (shardState k S a i) P).state S.fri
      (shardClaims k S a i P) P.openingProof
    && inputLayoutOk (mirrorShardArgs m mb i p) S.fri (shardClaims k S a i P) P.openingProof
    && openedBytesOk p.openingProof

theorem shardB_eq (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) (i : Nat) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) :
    MirrorFixture.shardBQ qlog k m S mb a i p P =
      (tensorCapOk S.fri (claimShape (shardClaims k S a i P)) &&
        shardRestBQ qlog k m S mb a i p P) := by
  unfold MirrorFixture.shardBQ shardRestBQ
  cases tensorCapOk S.fri (claimShape (shardClaims k S a i P)) <;> simp

/-- `restAtB` with `shardRestB` in place of `shardB`. -/
def restKeyedAtBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (S : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Bool :=
  decide ((challenger3V6Batch.observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    && decide ((challenger3V6Batch.observeAll (zOf (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    && (shardProofListToList mb.proofs).length == a.batch.proofs.size
    && (List.range (shardProofListToList mb.proofs).length).all fun i =>
      match (shardProofListToList mb.proofs)[i]?, a.batch.proofs[i]? with
      | some p, some P => shardRestBQ qlog k m S mb a i p P
      | _, _ => false

/-- `shardRestBQ` with the shipped shape check. -/
abbrev shardRestB := shardRestBQ Stark.quotientLog

/-- `restKeyedAtBQ` with the shipped shape check. -/
abbrev restKeyedAtB := restKeyedAtBQ Stark.quotientLog

/-- `restKeyedAtB` on the decoded bytes, false when the batch or the system does not decode. -/
def restKeyedBQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) (kb pb : ByteArray)
    (k : Key) : Bool :=
  match decodeBatchPinned pb, k.toPinnedSystem with
  | some a, some S =>
    restKeyedAtBQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a
  | _, _ => false

/-- **The strict root entry with the tensor cap moved to the key**: the mirror's root verifier,
at most one claim no longer than the key's longest lookup message, and `restKeyedB`. -/
def verifyRootBytesStrictKeyedQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat)
    (kb cb pb : ByteArray) : Bool :=
  verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) == 1
    && claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val == 1
    && match decodeKey kb with
      | some k => restKeyedBQ qlog kb pb k
      | none => false

/-- `restKeyedBQ` with the shipped shape check. -/
abbrev restKeyedB := restKeyedBQ Stark.quotientLog

/-- `verifyRootBytesStrictKeyedQ` with the shipped shape check. -/
abbrev verifyRootBytesStrictKeyed := verifyRootBytesStrictKeyedQ Stark.quotientLog

/-- The per-shard tensor cap under a key that passes `keyOk` and the tensor bound. -/
theorem tensorCap_of_bounds {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) (hb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog S P = true) :
    tensorCapOk S.fri (claimShape (shardClaims k S a i P)) = true := by
  obtain ⟨-, -, S₀, hS₀, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  obtain ⟨hpins, -⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP
  exact Ix.Cert.MultiStark.KeyBounds.tensorCapOk_of_keyOk S P hb hshape hfixed hheight _ _ _ hpins

/-- **The keyed strict entry gives CertiFRI's pinned verifier, under key checks alone.** If
`verifyRootBytesStrictKeyed` accepts `kb`, `cb`, `pb`, `decodeKey kb = some k`, `Pinned.keyOk k`
and the key passes `FixedTables.programKeyBoundsOk`, then `Pinned.verifyBatchBytesPinned kb cb pb`
accepts. -/
theorem verifyBatchBytesPinnedQ_of_strictKeyed {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictKeyedQ qlog r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true := by
  simp only [verifyRootBytesStrictKeyedQ, hk, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨hacc, hone⟩, hrest⟩ := h
  refine verifyBatchBytesPinnedQ_of_strict (r0 := r0) (r1 := r1) (r2 := r2) (r3 := r3) (r4 := r4)
    (r5 := r5) (r6 := r6) (r7 := r7) (s0 := s0) (s1 := s1) (s2 := s2) (s3 := s3) (s4 := s4)
    (s5 := s5) (s6 := s6) (s7 := s7) ?_ hk hkey hunseg hwt
  simp only [verifyRootBytesStrictQ, hk, hacc, hone, beq_self_eq_true, Bool.true_and]
  unfold Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk at hbounds
  rw [hk] at hbounds
  unfold restKeyedBQ at hrest
  unfold restRunnableBQ
  cases ha : decodeBatchPinned pb with
  | none => simp [ha] at hrest
  | some a =>
    cases hS : k.toPinnedSystem with
    | none => simp [ha, hS] at hrest
    | some S =>
      simp only [hS] at hbounds
      simp only [ha, hS] at hrest ⊢
      unfold restKeyedAtBQ at hrest
      unfold restAtBQ
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range] at hrest ⊢
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hrest
      refine ⟨⟨⟨h1, h2⟩, h3⟩, fun i hi => ?_⟩
      have hi' := h4 i hi
      split at hi'
      · rename_i p P hp hP
        simp only [hp, hP]
        rw [shardB_eq, hi', Bool.and_true]
        have hshape : Stark.shapeOkWith qlog S P = true := by
          simp only [shardRestBQ, Bool.and_eq_true] at hi'
          exact hi'.1.1.1.1.1.1.1.1.1.2
        exact tensorCap_of_bounds hacc hk hkey ha hS hbounds hp hP hshape
      · exact absurd hi' (by simp)

/-- `verifyBatchBytesPinnedQ_of_strictKeyed` with the shipped shape check. -/
theorem verifyBatchBytesPinned_of_strictKeyed
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (h : verifyRootBytesStrictKeyed r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb =
      true)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hbounds : Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk kb = true) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true := by
  rw [Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned_eq_q]
  exact verifyBatchBytesPinnedQ_of_strictKeyed (qlog := Stark.quotientLog) h hk hkey hunseg hwt hbounds

end WireBridge

namespace WireBridge.MirrorFixture

open StarkWire CompressWrapPure

/-! ## Non-vacuity

On the three honest batches of `MirrorFixture` the keys pass the tensor bound and the keyed strict
entry accepts; it rejects the batch with a changed claimed value. -/

/-- The keyed strict entry at zero reserved words and the statement digest of the key and claims
bytes. -/
def strictKeyedAccepts (f : Fixture) : Bool :=
  let st := computeStatementDigest (ofBytes f.key.data.toList) (ofBytes f.claims.data.toList)
  verifyRootBytesStrictKeyed 0 0 0 0 0 0 0 0 st.w0 st.w1 st.w2 st.w3 st.w4 st.w5 st.w6 st.w7
    f.key f.claims f.proof

#guard fixtures.all fun f => Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk f.key

#guard fixtures.all strictKeyedAccepts

#guard fixtures.all fun f => !strictKeyedAccepts (changedPin f)

end WireBridge.MirrorFixture
