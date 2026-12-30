import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.WireBridge.AggrChildEntry
import IxCCAiur.Compression.WireBridge.TranscriptBuffers

/-! # Oracle-Parameterized Entry, Buffer, and PCS Transcript Bridges (`WireBridgeG.EntryBuffers`)

Lifts the keyed-BLAKE3 / challenger-dependent declarations of four `WireBridge` modules to an
arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn` (`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`),
reusing all hash-free definitions and lemmas directly from `WireBridge.*` and all core hash /
challenger primitives directly from `CompressWrapCoreSpecG`:

1. **Recursion entry** (`WireBridge.RecursionEntry`):
   - `verifyBatchBytesCoreG_zero_or_one`, `verifyMultiStarkProofWithFloorG_zero_or_one`,
     `verifyMultiStarkProofPureG_zero_or_one`, `verifyRootBytesWithFloorG_zero_or_one`,
   - `verifyMultiStarkProofWithFloorG_eq_one_iff`, `verifyMultiStarkProofPureG_eq_one_iff`,
   - `verifyRootBytesWithFloorG_stmt_eq_entry`, `verifyRootBytesG_stmt_eq_entry`,
   - `recursionEntryG_mirrorAccepts`, `recursionEntryG_mirrorAccepts_digests`,
     `recursionEntryG_iff_root`, `recursionEntryG_digests`, `recursionEntryPureG_digests`.
   Plain `StarkWire.blake3HashBytes` and `CompressWrapPure.computeStatementDigest` remain concrete.
   The composition with `verifyBatchBytesPinnedOf` follows directly from
   `recursionEntryG_mirrorAccepts_digests` once the oracle-parameterized batch-check bridge is
   supplied.

2. **Aggregator child entry** (`WireBridge.AggrChildEntry`):
   - `aggrVerifyChildBytesG_eq_entry`, `aggrVerifyChildBytesG_zero_or_one`,
     `aggrVerifyChildBytesG_eq_one_iff`, `aggrVerifyChildBytesG_mirrorAccepts`,
     `aggrVerifyChildBytesG_of_root`, `aggrVerifyChildBytesG_of_root_ne_zero`,
     `aggrVerifyChildBytesG_iff_root`, `aggrVerifyChildBytesG_vk_digest`.
   Plain `StarkWire.blake3HashBytes` remains concrete and `WireBridge.childVkDigest` is reused.
   Reductions from `AggregatePure.verifyChildDigestWithFloor` and into `verifyBatchBytesPinnedOf`
   compose directly with `aggrVerifyChildBytesG_of_root_ne_zero` and
   `aggrVerifyChildBytesG_mirrorAccepts` once those oracle-parameterized wrappers exist.

3. **Challenger buffer bounds** (`WireBridge.TranscriptBuffers`):
   - `v6BatchInit_eq_challengerOf`, `pcsBufferOk_eq_true_iff_G`,
   - generic challenger-size helpers (`observeSizeG`, `oneObservationSizeG`, `sampleByteSizeG`,
     `sampleBytesSizeG`, `sampleBaseSizeG`, `sampleExtSizeG`, `lookupSizeG`, `mainStateSizeG`),
   - `firstSize_le_wireG`, `firstSize_of_streamFitsG`, `firstSize_of_streamsFitG`,
   - `afterPinsG`, `shardInputG`, `shardClaimsG` (with `*_keyedDigest` equalities),
   - `pinSize_le_wireG`, `pinnedSize_of_streamsFitG`, `shardSize_le_wireG`,
     `shardSize_of_streamsFitG`, `pcsSize_of_lengthsG`, `pcsSize_of_streamsFitG`,
     `pcsBufferOk_of_streamsFitG`, `rangeSizes_of_streamsFitG`.
   All public hash-free decoder/size definitions and lemmas (`pinnedBytesOfDecode`,
   `pinnedMessage_length_le`, `claimValuesSize_of_tensorCap`, `RangeWire`, `rangeWire_of_readers`,
   and `WireBridge.pcsBufferOk`) are reused directly; private `Reads`/length helpers from
   `WireBridge.TranscriptBuffers` are mirrored locally as `private` theorems where needed by
   `shardSize_le_wireG`, `pcsSize_of_streamsFitG`, and `rangeSizes_of_streamsFitG`.

4. **Opening-proof transcript** (`WireBridge.PcsTranscript`):
   - `sampleExtNG_ok01`, `sampleExtNG_bridge`,
   - `commitPhaseLG` (with `commitPhaseLG_keyedDigest`), `commitPhaseLG_snoc`, `commitPhaseG_eq`,
   - `pcsBetasG_ok01`, `pcsBetasG_sound`, `pcsBetasG_bridge`,
   - `sampleQueryIndicesG_bridge`,
   - `pcsChallengesG` (with `pcsChallengesG_keyedDigest`),
   - oracle-parameterized accessors on `WireBridge.PcsArgs` (`pcsAcceptsG`, `pcsColResG`,
     `pcsOpenResG`, `pcsBetaResG`, `pcsInp2G`, `pcsQpwResG`, `pcsIndicesG`, with `*_keyedDigest`
     equalities) and `pcsAcceptsG_spec`,
   - `pcsChallengesG_bridge`.
   `CompressWrapCoreSpecG.{pcsCheckWitnessG_ok01, pcsCheckWitnessG_sound, pcsCheckWitnessG_bridge}`
   and all hash-free helpers from `WireBridge.PcsTranscript` and `WireBridge.PcsBridge` are reused
   directly.

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero `partial`/`unsafe`;
standard axioms `[propext, Classical.choice, Quot.sound]` only.
-/

set_option autoImplicit false

namespace WireBridgeG.EntryBuffers

open StarkWire CompressWrapPure CompressWrapSpec RecursionEntryPure
open CompressWrapPureG CompressWrapCoreSpecG
open WireBridge WireBridge.TranscriptBuffers
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Wire.Decoder
open Cryptix.CertiFRI.P3.Encoding
open Ix.Cert.MultiStarkRefinement (packDigest8V05)

/-! ## Section 1: Recursion Entry (`WireBridge.RecursionEntry`) -/

theorem verifyBatchBytesCoreG_zero_or_one (G : ByteOracleFn) (ef : Nat) (kb cb pb : ByteList) :
    verifyBatchBytesCoreG G ef kb cb pb = 0 ∨ verifyBatchBytesCoreG G ef kb cb pb = 1 := by
  unfold verifyBatchBytesCoreG
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact assertSameClaims_zero_or_one _ _

theorem verifyMultiStarkProofWithFloorG_zero_or_one (G : ByteOracleFn) (ef : Nat)
    (sd cd : Digest32Words) (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 0 ∨
      verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloorG
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact verifyBatchBytesCoreG_zero_or_one G ef kb cb pb

theorem verifyMultiStarkProofPureG_zero_or_one (G : ByteOracleFn) (sd cd : Digest32Words)
    (kb cb pb : ByteList) :
    verifyMultiStarkProofPureG G sd cd kb cb pb = 0 ∨
      verifyMultiStarkProofPureG G sd cd kb cb pb = 1 :=
  verifyMultiStarkProofWithFloorG_zero_or_one G 1 sd cd kb cb pb

theorem verifyRootBytesWithFloorG_zero_or_one (G : ByteOracleFn) (ef : Nat)
    (r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat) (kb cb pb : ByteList) :
    verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb = 0 ∨
      verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 kb cb pb = 1 := by
  unfold verifyRootBytesWithFloorG
  dsimp only
  split
  · exact Or.inl rfl
  split
  · exact Or.inl rfl
  exact verifyBatchBytesCoreG_zero_or_one G ef kb cb pb

/-- The oracle-parameterized recursion entry accepts iff both digests are the concrete packed
BLAKE3 digests of their bytes and `verifyBatchBytesCoreG G` accepts. -/
theorem verifyMultiStarkProofWithFloorG_eq_one_iff (G : ByteOracleFn) {ef : Nat}
    {sd cd : Digest32Words} {kb cb pb : ByteList} :
    verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCoreG G ef kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloorG
  constructor
  · intro h
    split at h
    · exact absurd h (by decide)
    · rename_i h1
      split at h
      · exact absurd h (by decide)
      · rename_i h2
        simp only [beq_iff_eq] at h1 h2
        refine ⟨(digestWordsEqNat_eq_one_iff _ _).1 ?_, (digestWordsEqNat_eq_one_iff _ _).1 ?_, h⟩
        · exact (digestWordsEqNat_zero_or_one _ _).resolve_left h1
        · exact (digestWordsEqNat_zero_or_one _ _).resolve_left h2
  · rintro ⟨rfl, rfl, h⟩
    simp only [digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte, h]

theorem verifyMultiStarkProofPureG_eq_one_iff (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteList} :
    verifyMultiStarkProofPureG G sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCoreG G 1 kb cb pb = 1 :=
  verifyMultiStarkProofWithFloorG_eq_one_iff G

/-- `verifyRootBytesWithFloorG G` with zero reserved words and the concrete statement digest
`computeStatementDigest kb cb` equals `verifyMultiStarkProofWithFloorG G` at the concrete packed
BLAKE3 digests of `kb` and `cb`. -/
theorem verifyRootBytesWithFloorG_stmt_eq_entry (G : ByteOracleFn) (ef : Nat)
    (kb cb pb : ByteList) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb =
    verifyMultiStarkProofWithFloorG G ef (packDigest (blake3HashBytes kb))
      (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold verifyRootBytesWithFloorG verifyMultiStarkProofWithFloorG verifyBatchBytesCoreG
  simp only [bne_self_eq_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte,
    digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq]

/-- Production-floor specialization (`enforceFloor = 1`) of
`verifyRootBytesWithFloorG_stmt_eq_entry`. -/
theorem verifyRootBytesG_stmt_eq_entry (G : ByteOracleFn) (kb cb pb : ByteList) :
    verifyRootBytesG G 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb =
    verifyMultiStarkProofPureG G (packDigest (blake3HashBytes kb))
      (packDigest (blake3HashBytes cb)) kb cb pb :=
  verifyRootBytesWithFloorG_stmt_eq_entry G 1 kb cb pb

/-- An accepting run of `verifyMultiStarkProofWithFloorG G` is an accepting run of
`verifyRootBytesWithFloorG G` with zero reserved words at `computeStatementDigest kb cb`. -/
theorem recursionEntryG_mirrorAccepts (G : ByteOracleFn) {ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteList}
    (hacc : verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  obtain ⟨rfl, rfl, -⟩ := (verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  rw [verifyRootBytesWithFloorG_stmt_eq_entry]
  exact hacc

/-- Bundles root-verifier acceptance with the two concrete packed BLAKE3 digest equalities for an
accepting `verifyMultiStarkProofWithFloorG G` run. -/
theorem recursionEntryG_mirrorAccepts_digests (G : ByteOracleFn) {ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteList}
    (hacc : verifyMultiStarkProofWithFloorG G ef sd cd kb cb pb = 1) :
    verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
        (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
        (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
        (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
        (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 ∧
      packDigest (blake3HashBytes kb) = sd ∧
      packDigest (blake3HashBytes cb) = cd := by
  obtain ⟨hs, hcl, -⟩ := (verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  exact ⟨recursionEntryG_mirrorAccepts G hacc, hs, hcl⟩

/-- `verifyMultiStarkProofWithFloorG G` at the packed BLAKE3 digests of `kb` and `cb` accepts iff
`verifyRootBytesWithFloorG G` accepts with zero reserved words at `computeStatementDigest kb cb`. -/
theorem recursionEntryG_iff_root (G : ByteOracleFn) (ef : Nat) (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloorG G ef (packDigest (blake3HashBytes kb))
        (packDigest (blake3HashBytes cb)) kb cb pb = 1 ↔
      verifyRootBytesWithFloorG G ef 0 0 0 0 0 0 0 0
        (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
        (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
        (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
        (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [verifyRootBytesWithFloorG_stmt_eq_entry]

/-- The public inputs of an accepting `verifyMultiStarkProofWithFloorG G` run are
`packDigest8V05 (AddressV05.blake3Pure kb)` and `packDigest8V05 (AddressV05.blake3Pure cb)`. -/
theorem recursionEntryG_digests (G : ByteOracleFn) {ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteArray}
    (hacc : verifyMultiStarkProofWithFloorG G ef sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hks : kb.size < 2 ^ 64) (hcs : cb.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure kb) = digest8OfWords sd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = digest8OfWords cd := by
  obtain ⟨rfl, rfl, -⟩ := (verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc
  exact ⟨packDigest8_blake3Pure_eq kb hks, packDigest8_blake3Pure_eq cb hcs⟩

theorem recursionEntryPureG_digests (G : ByteOracleFn) {sd cd : Digest32Words}
    {kb cb pb : ByteArray}
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hks : kb.size < 2 ^ 64) (hcs : cb.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure kb) = digest8OfWords sd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = digest8OfWords cd :=
  recursionEntryG_digests G hacc hks hcs

/-! ## Section 2: Aggregator Child Entry (`WireBridge.AggrChildEntry`) -/

/-- `aggrVerifyChildBytesG G` equals `verifyMultiStarkProofPureG G` at `childVkDigest` and the
concrete packed BLAKE3 digest of `cb`. -/
theorem aggrVerifyChildBytesG_eq_entry (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words) (kb cb pb : ByteList) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb =
      verifyMultiStarkProofPureG G (childVkDigest kind ixvmVkDigest selfVkDigest)
        (packDigest (blake3HashBytes cb)) kb cb pb := by
  unfold aggrVerifyChildBytesG verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG
    childVkDigest
  simp only [digestWordsEqNat_self, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte]

theorem aggrVerifyChildBytesG_zero_or_one (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words) (kb cb pb : ByteList) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 0 ∨
      aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 := by
  rw [aggrVerifyChildBytesG_eq_entry]
  exact verifyMultiStarkProofPureG_zero_or_one G _ _ kb cb pb

theorem aggrVerifyChildBytesG_eq_one_iff (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList} :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest ∧
        verifyBatchBytesCoreG G 1 kb cb pb = 1 := by
  rw [aggrVerifyChildBytesG_eq_entry, verifyMultiStarkProofPureG_eq_one_iff]
  simp only [true_and]

/-- An accepting `aggrVerifyChildBytesG G` run proves the concrete key-digest pin and gives an
accepting `verifyRootBytesWithFloorG G 1` run at `computeStatementDigest kb cb`. -/
theorem aggrVerifyChildBytesG_mirrorAccepts (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1) :
    packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest ∧
      verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
        (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
        (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
        (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
        (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 := by
  rw [aggrVerifyChildBytesG_eq_entry] at hacc
  exact ⟨((verifyMultiStarkProofWithFloorG_eq_one_iff G).1 hacc).1,
    recursionEntryG_mirrorAccepts G hacc⟩

/-- Conversely, a key-digest pin together with an accepting `verifyRootBytesWithFloorG G 1` run at
`computeStatementDigest kb cb` gives an accepting `aggrVerifyChildBytesG G` run. -/
theorem aggrVerifyChildBytesG_of_root (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList}
    (hpin : packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest)
    (hroot : verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 := by
  rw [verifyRootBytesWithFloorG_stmt_eq_entry] at hroot
  rw [aggrVerifyChildBytesG_eq_entry, ← hpin]
  exact hroot

theorem aggrVerifyChildBytesG_of_root_ne_zero (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteList}
    (hpin : packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest)
    (hroot : verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
      (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
      (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
      (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
      (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb ≠ 0) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 :=
  aggrVerifyChildBytesG_of_root G hpin
    ((verifyRootBytesWithFloorG_zero_or_one G 1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      kb cb pb).resolve_left hroot)

theorem aggrVerifyChildBytesG_iff_root (G : ByteOracleFn) (kind : Nat)
    (ixvmVkDigest selfVkDigest : Digest32Words) (kb cb pb : ByteList) :
    aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = childVkDigest kind ixvmVkDigest selfVkDigest ∧
        verifyRootBytesWithFloorG G 1 0 0 0 0 0 0 0 0
          (computeStatementDigest kb cb).w0 (computeStatementDigest kb cb).w1
          (computeStatementDigest kb cb).w2 (computeStatementDigest kb cb).w3
          (computeStatementDigest kb cb).w4 (computeStatementDigest kb cb).w5
          (computeStatementDigest kb cb).w6 (computeStatementDigest kb cb).w7 kb cb pb = 1 :=
  ⟨aggrVerifyChildBytesG_mirrorAccepts G, fun h => aggrVerifyChildBytesG_of_root G h.1 h.2⟩

theorem aggrVerifyChildBytesG_vk_digest (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray}
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hks : kb.size < 2 ^ 64) :
    packDigest8V05 (AddressV05.blake3Pure kb) =
      digest8OfWords (childVkDigest kind ixvmVkDigest selfVkDigest) := by
  have hpin := (aggrVerifyChildBytesG_mirrorAccepts G hacc).1
  rw [← hpin]
  exact packDigest8_blake3Pure_eq kb hks

/-! ## Section 3: Challenger Buffer Bounds (`WireBridge.TranscriptBuffers`) -/

/-- `v6BatchInit` performs observations only, so it uses the same state under every oracle `G`. -/
theorem v6BatchInit_eq_challengerOf (G : ByteOracleFn) (k : Key) :
    (ByteOracle.challengerOf .v6Batch G).observeAll (Cryptix.CertiFRI.P3.ChallengerState.new (v6Seed k.params))
      [observeNat 3, observeNat 2, .digest k.vkDigest] = v6BatchInit k := by
  rw [challengerOf_observeAll_eq G]
  rfl

/-- `WireBridge.pcsBufferOk` depends only on `observeAll`, so it expresses the exact same bound for
`ByteOracle.challengerOf .v6Batch G`. -/
theorem pcsBufferOk_eq_true_iff_G (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    pcsBufferOk s params claims proof = true ↔
      ((ByteOracle.challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
          ≤ 1024 * 2 ^ 64 := by
  unfold pcsBufferOk
  rw [challengerOf_observeAll_eq G, decide_eq_true_eq]

theorem observeSizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (obs : List (Observation Goldilocks GoldilocksExt3 Digest)) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll s obs).input.size ≤
      s.input.size + 32 * obs.length := by
  rw [challengerOf_observeAll_eq G]
  induction obs generalizing s with
  | nil => simp [Challenger.observeAll]
  | cons o os ih =>
    change (challenger3V6Batch.observeAll (s.observe3 o) os).input.size ≤ _
    have h := ih (s.observe3 o)
    have hsize : (s.observe3 o).input.size = s.input.size + obs3Width o := by
      rw [observe3_eq, Cryptix.CertiFRI.P3.ChallengerState.observeBytes, ByteArray.size_append,
        obs3Bytes_size]
    rw [hsize] at h
    have ho : obs3Width o ≤ 32 := by cases o <;> simp [obs3Width]
    simp only [List.length_cons]
    omega

theorem oneObservationSizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (o : Observation Goldilocks GoldilocksExt3 Digest) :
    ((ByteOracle.challengerOf .v6Batch G).observe s o).input.size ≤ s.input.size + 32 := by
  have h := observeSizeG G s [o]
  simpa only [Challenger.observeAll, List.foldl_cons, List.foldl_nil,
    List.length_singleton, Nat.mul_one] using h

theorem sampleByteSizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat}
    (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (s.sampleByte (ByteOracle.transcriptOf .v6Batch G)).2.input.size ≤ m := by
  unfold Cryptix.CertiFRI.P3.ChallengerState.sampleByte
  split
  · exact hs
  · dsimp only
    split <;> simpa only [ByteOracle.transcriptOf, digest_toBytes_size] using hm

theorem sampleBytesSizeG (G : ByteOracleFn) (count : Nat) (shift acc : UInt64)
    (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat} (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (Cryptix.CertiFRI.P3.ChallengerState.sampleBytes (ByteOracle.transcriptOf .v6Batch G)
      count shift acc s).2.input.size ≤ m := by
  induction count generalizing shift acc s with
  | zero => exact hs
  | succ n ih => exact ih _ _ _ (sampleByteSizeG G s hm hs)

theorem sampleBaseSizeG (G : ByteOracleFn) (fuel : Nat)
    {s t : Cryptix.CertiFRI.P3.ChallengerState} {x : Goldilocks} {m : Nat}
    (hm : 32 ≤ m) (hs : s.input.size ≤ m)
    (h : Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith (ByteOracle.transcriptOf .v6Batch G)
      fuel s = some (x, t)) :
    t.input.size ≤ m := by
  induction fuel generalizing s with
  | zero => contradiction
  | succ f ih =>
    simp only [Cryptix.CertiFRI.P3.ChallengerState.sampleBaseWith] at h
    split at h
    · contradiction
    · split at h
      · cases h
        exact sampleBytesSizeG G 8 0 0 _ hm hs
      · exact ih (sampleBytesSizeG G 8 0 0 _ hm hs) h

theorem sampleExtSizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat}
    (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    ((ByteOracle.challengerOf .v6Batch G).sampleExt s).2.input.size ≤ m := by
  change (Cryptix.CertiFRI.P3.ChallengerState.sampleExt3 (ByteOracle.transcriptOf .v6Batch G)
    s).2.input.size ≤ m
  unfold Cryptix.CertiFRI.P3.ChallengerState.sampleExt3
  split
  · rename_i res h
    rcases res with ⟨x, t⟩
    simp only [Cryptix.CertiFRI.P3.ChallengerState.sampleExt3?] at h
    split at h
    · contradiction
    · next a s1 h1 =>
      have h1s := sampleBaseSizeG G Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel hm hs h1
      split at h
      · contradiction
      · next b s2 h2 =>
        have h2s := sampleBaseSizeG G Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel hm h1s h2
        split at h
        · contradiction
        · next c s3 h3 =>
          cases h
          exact sampleBaseSizeG G Cryptix.CertiFRI.P3.ChallengerState.rejectionFuel hm h2s h3
  · exact hs

theorem lookupSizeG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat}
    (hm : 32 ≤ m) (hs : s.input.size ≤ m) :
    (lookupChallenges (ByteOracle.challengerOf .v6Batch G) s).2.2.input.size ≤ m + 64 := by
  let C := ByteOracle.challengerOf .v6Batch G
  let b := C.sampleExt s
  let sb := C.observe b.2 (.ext b.1)
  let g := C.sampleExt sb
  have hb : b.2.input.size ≤ m := sampleExtSizeG G s hm hs
  have hsb : sb.input.size ≤ m + 32 := (oneObservationSizeG G b.2 (.ext b.1)).trans (by omega)
  have hg : g.2.input.size ≤ m + 32 := sampleExtSizeG G _ (by omega) hsb
  exact (oneObservationSizeG G g.2 (.ext g.1)).trans (by omega)

theorem mainStateSizeG (G : ByteOracleFn) (p : Wire.ShardProof)
    (s : Cryptix.CertiFRI.P3.ChallengerState) {m : Nat} (hm : 32 ≤ m)
    (hs : ((ByteOracle.challengerOf .v6Batch G).observeAll s (secondMessage p)).input.size ≤ m) :
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) s p).state.input.size ≤ m + 32 := by
  let C := ByteOracle.challengerOf .v6Batch G
  let alpha := C.sampleExt (C.observeAll s (secondMessage p))
  have halpha : alpha.2.input.size ≤ m := sampleExtSizeG G _ hm hs
  apply sampleExtSizeG G _ (by omega)
  exact (oneObservationSizeG G alpha.2 (.digest p.quotientCommit)).trans (by omega)

theorem firstSize_le_wireG (G : ByteOracleFn) {kb b : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {p : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : decodeBatchPinned b = some p) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage S p.batch.preamble)).input.size ≤ 270 + 224 * kb.size + 32 * b.size := by
  rw [challengerOf_observeAll_eq G]
  exact firstSize_le_wire hk hs hp

theorem firstSize_of_streamFitsG (G : ByteOracleFn) {kb b : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {p : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : decodeBatchPinned b = some p)
    (hvk : VerifierEntries.streamFits (ofBytes kb.data.toList) VerifierEntries.streamLimit = true)
    (hpb : VerifierEntries.streamFits (ofBytes b.data.toList) VerifierEntries.streamLimit = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage S p.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 := by
  rw [challengerOf_observeAll_eq G]
  exact firstSize_of_streamFits hk hs hp hvk hpb

theorem firstSize_of_streamsFitG (G : ByteOracleFn) {kb b : ByteArray}
    {claims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest} {p : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : decodeBatchPinned b = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims
      (ofBytes b.data.toList) = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage S p.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 := by
  rw [challengerOf_observeAll_eq G]
  exact firstSize_of_streamsFit hk hs hp hf

/-- Challenger state after absorbing the batch preamble, squeezing `z₀`, and absorbing the pinned
opening values under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev afterPinsG (G : ByteOracleFn) (k : Key) (sys : System Goldilocks Digest)
    (a : PinnedBatch) : Cryptix.CertiFRI.P3.ChallengerState :=
  let C := ByteOracle.challengerOf .v6Batch G
  let z := C.sampleExt (C.observeAll (v6BatchInit k) (batchFirstMessage sys a.batch.preamble))
  C.observeAll z.2 (pinnedMessage a.pinned)

/-- Challenger state entering shard `i` (after squeezing lookup challenges and observing `i`)
under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev shardInputG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) : Cryptix.CertiFRI.P3.ChallengerState :=
  let C := ByteOracle.challengerOf .v6Batch G
  C.observe (lookupChallenges C (afterPinsG G k S a)).2.2 (observeNat i)

/-- Opening claims of shard `i` with proof `P` under pinning for
`ByteOracle.challengerOf .v6Batch G`. -/
abbrev shardClaimsG (G : ByteOracleFn) (k : Key) (S : System Goldilocks Digest)
    (a : PinnedBatch) (i : Nat) (P : Wire.ShardProof) : PcsClaims :=
  let C := ByteOracle.challengerOf .v6Batch G
  openingClaimsPinned S P (mainChallenges C (shardInputG G k S a i) P).zeta
    (C.sampleExt (C.observeAll (v6BatchInit k) (batchFirstMessage S a.batch.preamble))).1
    (a.pinned.getD i #[])

theorem afterPinsG_keyedDigest (k : Key) (sys : System Goldilocks Digest) (a : PinnedBatch) :
    afterPinsG keyedDigest k sys a = afterPins k sys a := rfl

theorem shardInputG_keyedDigest (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) :
    shardInputG keyedDigest k S a i = shardInput k S a i := rfl

theorem shardClaimsG_keyedDigest (k : Key) (S : System Goldilocks Digest) (a : PinnedBatch)
    (i : Nat) (P : Wire.ShardProof) :
    shardClaimsG keyedDigest k S a i P = shardClaims k S a i P := rfl

theorem pinSize_le_wireG (G : ByteOracleFn) {kb b : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) :
    (afterPinsG G k S a).input.size ≤ 270 + 224 * kb.size + 64 * b.size := by
  have h1 := firstSize_le_wireG G hk hs ha
  have h2 := sampleExtSizeG G _ (by omega) h1
  have h3 := pinnedMessage_length_le ha
  apply (observeSizeG G _ (pinnedMessage a.pinned)).trans
  omega

-- Local copies of the `private` wire-length helpers in `WireBridge.TranscriptBuffers`.

private theorem wireWordLen' (k n : Nat) : (encLE k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encLE, ih]

private theorem vecLen' {α : Type} (enc : α → List UInt8) (xs : Array α) :
    (encVec enc xs).length = 8 + (xs.toList.flatMap enc).length := by
  simp [encVec, encU64, encMany, wireWordLen']

private theorem flatLen' {α β γ : Type} {f : α → List β} {g : α → List γ}
    (h : ∀ x, (f x).length ≤ (g x).length) (xs : List α) :
    (xs.flatMap f).length ≤ (xs.flatMap g).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a l ih =>
    simpa only [List.flatMap_cons, List.length_append] using Nat.add_le_add (h a) ih

private theorem cardinalLeFlat' {α β : Type} {enc : α → List β}
    (h : ∀ x, 1 ≤ (enc x).length) (xs : List α) : xs.length ≤ (xs.flatMap enc).length := by
  induction xs with
  | nil => exact le_rfl
  | cons a l ih =>
    simp only [List.length_cons, List.flatMap_cons, List.length_append]
    have := h a
    omega

private theorem shardAccCount' (p : Wire.ShardProof) :
    p.intermediateAccumulators.size ≤ (encShardProofWith encPrunedPaths p).length := by
  have hf := cardinalLeFlat' (enc := encExt3)
    (fun _ => by simp [encExt3, encFelt, encU64, wireWordLen'])
    p.intermediateAccumulators.toList
  simp only [Array.length_toList] at hf
  simp only [encShardProofWith, List.length_append, vecLen']
  omega

private theorem encodedMemberSize' {p : Wire.ShardProof} (l : List Wire.ShardProof) (h : p ∈ l) :
    (encShardProofWith encPrunedPaths p).length ≤
      (l.flatMap (encShardProofWith encPrunedPaths)).length := by
  induction l with
  | nil => contradiction
  | cons v l ih =>
    simp only [List.mem_cons] at h
    simp only [List.flatMap_cons, List.length_append]
    rcases h with rfl | h
    · omega
    · have := ih h; omega

private theorem shardWireSize' {blob : ByteArray} {a : PinnedBatch} {p : Wire.ShardProof}
    (h : decodeBatchPinned blob = some a) (hp : p ∈ a.batch.proofs) :
    (encShardProofWith encPrunedPaths p).length ≤ blob.size := by
  have hm := encodedMemberSize' a.batch.proofs.toList (by simpa using hp)
  rw [← pinnedBytesOfDecode h]
  change _ ≤ (encPinnedBatch a).toArray.size
  simp only [List.size_toArray, encPinnedBatch, encBatch, encBatchWith, List.length_append, vecLen']
  omega

private theorem finalSize' (p : Wire.ShardProof) :
    p.openingProof.finalPoly.size ≤ (encShardProofWith encPrunedPaths p).length := by
  have hf := cardinalLeFlat' (enc := encExt3)
    (fun _ => by simp [encExt3, encFelt, encU64, wireWordLen'])
    p.openingProof.finalPoly.toList
  simp only [Array.length_toList] at hf
  simp only [encShardProofWith, encFriProofWith, List.length_append, vecLen']
  omega

private theorem streamSizes' {kb b : ByteArray} {claims : StarkWire.ByteList}
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims
      (ofBytes b.data.toList) = true) :
    kb.size < 2 ^ 40 ∧ b.size < 2 ^ 40 := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have h1 := (VerifierEntries.inputFits_iff _).mp hf.1.1 |>.1
  have h2 := (VerifierEntries.inputFits_iff _).mp hf.2 |>.1
  simpa only [byteListLen_ofBytes, Array.length_toList, ByteArray.size] using And.intro h1 h2

theorem shardSize_le_wireG (G : ByteOracleFn) {kb b : ByteArray} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (shardInputG G k S a i)
        (secondMessage p)).input.size ≤ 398 + 224 * kb.size + 96 * b.size := by
  have hb := lookupSizeG G _ (by omega) (pinSize_le_wireG G hk hs ha)
  have hi := oneObservationSizeG G
    (lookupChallenges (ByteOracle.challengerOf .v6Batch G) (afterPinsG G k S a)).2.2 (observeNat i)
  have hacc := (shardAccCount' p).trans (shardWireSize' ha hp)
  apply (observeSizeG G _ (secondMessage p)).trans
  change (shardInputG G k S a i).input.size + 32 * _ ≤ _
  simp only [shardInputG, secondMessage, List.length_cons, List.length_map, Array.length_toList]
  omega

/-- The stream guards cover the second batch hash input under every oracle `G`, after the values
at the pinning point have been absorbed. -/
theorem pinnedSize_of_streamsFitG (G : ByteOracleFn) {kb b : ByteArray}
    {claims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims
      (ofBytes b.data.toList) = true) :
    (afterPinsG G k S a).input.size ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes' hf
  have h := pinSize_le_wireG G hk hs ha
  omega

/-- After the shard index, its lookup commitment, and its accumulators, the challenger buffer fits
for every decoded shard under every oracle `G`. -/
theorem shardSize_of_streamsFitG (G : ByteOracleFn) {kb b : ByteArray}
    {claims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) claims
      (ofBytes b.data.toList) = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (shardInputG G k S a i)
        (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes' hf
  have h := shardSize_le_wireG G i hk hs ha hp
  omega

/-- The PCS buffer bound follows from bounded shard and final-polynomial sizes together with
uniform-width and tensor-cap checks under every oracle `G`. -/
theorem pcsSize_of_lengthsG (G : ByteOracleFn) {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {p : Wire.ShardProof} (i n : Nat) (hn : n < 2 ^ 60)
    (hsecond : ((ByteOracle.challengerOf .v6Batch G).observeAll (shardInputG G k S a i)
        (secondMessage p)).input.size ≤ n)
    (hpoly : 24 * p.openingProof.finalPoly.size ≤ 2 ^ 60)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll
        (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardInputG G k S a i) p).state
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * p.openingProof.finalPoly.size + 8 * numRounds S.fri (claimShape claims) + 80
        ≤ 1024 * 2 ^ 64 := by
  have hstate := mainStateSizeG G p (shardInputG G k S a i) (by omega : 32 ≤ n + 32)
    (by omega : _ ≤ n + 32)
  have hcount := claimValuesSize_of_tensorCap hw ht
  have hheight : logMaxHeight S.fri.logBlowup (claimShape claims) ≤ 32 := by
    simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at ht; exact ht.1
  have hround : numRounds S.fri (claimShape claims) ≤ 32 :=
    (Nat.sub_le _ _).trans hheight
  have hobs := observeSizeG G
    (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardInputG G k S a i) p).state
    ((claimValues claims).toList.map Observation.ext)
  simp only [List.length_map, Array.length_toList] at hobs
  omega

theorem pcsSize_of_streamsFitG (G : ByteOracleFn) {kb b : ByteArray}
    {publicClaims : StarkWire.ByteList} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (claims : Array (CommitmentOpening GoldilocksExt3 Digest))
    (hw : widthsUniform claims = true)
    (ht : tensorCapOk S.fri (claimShape claims) = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll
        (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardInputG G k S a i) p).state
        ((claimValues claims).toList.map Observation.ext)).input.size
      + 24 * p.openingProof.finalPoly.size + 8 * numRounds S.fri (claimShape claims) + 80
        ≤ 1024 * 2 ^ 64 := by
  have ⟨_, _⟩ := streamSizes' hf
  have hfinal := (finalSize' p).trans (shardWireSize' ha hp)
  exact pcsSize_of_lengthsG G i (398 + 224 * kb.size + 96 * b.size) (by omega)
    (shardSize_le_wireG G i hk hs ha hp) (by omega) claims hw ht

/-- The fourth runnable buffer check for the pinned shard verifier under every oracle `G`. -/
theorem pcsBufferOk_of_streamsFitG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb b : ByteArray} {publicClaims : StarkWire.ByteList} {k : Key}
    {S : System Goldilocks Digest} {a : PinnedBatch} {p : Wire.ShardProof} {i : Nat}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned b = some a) (hp : a.batch.proofs[i]? = some p)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) publicClaims
      (ofBytes b.data.toList) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i p)) = true) :
    pcsBufferOk
      (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardInputG G k S a i) p).state
      S.fri (shardClaimsG G k S a i p) p.openingProof = true := by
  rw [pcsBufferOk_eq_true_iff_G G]
  exact pcsSize_of_streamsFitG G i hk hs ha (Array.mem_of_getElem? hp) hf _
    (Exec.Stark.widthsUniform_openingClaimsPinnedWith S p hshape hfixed _ _ _ hpins) ht

-- Local copies of the `private` decoder `Reads` helpers needed only for `rangeSizes_of_streamsFitG`.

private theorem vecReads' {α : Type} {p : Decoder α} {enc : α → List UInt8} (hp : Reads p enc) :
    Reads (vec p) (encVec enc) := by
  intro bs xs s h
  obtain ⟨n, mid, hn, hs⟩ := bind_eq_some_inv h
  obtain ⟨hsz, he⟩ := many_reads hp hs
  obtain ⟨_, hc⟩ := u64_reads hn
  rw [encVec, hsz, List.append_assoc, he, hc]

private theorem boolReads' : Reads Wire.bool encBool := by
  intro bs x s h
  obtain ⟨n, mid, hn, hr⟩ := bind_eq_some_inv h
  obtain ⟨_, he⟩ := u8_reads hn
  split at hr
  · rename_i h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hr)
    simpa [h0, encBool] using he
  · split at hr
    · rename_i h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hr)
      simpa [h1, encBool] using he
    · exact (fail_ne_some hr).elim

private theorem capReads' : Reads cap1 encCap1 := by
  intro bs d s h
  obtain ⟨n, mid, hn, hd⟩ := bind_eq_some_inv h
  split at hd
  · rename_i h1
    have e := digest_reads hd
    have hcount := (u64_reads hn).2
    rw [encCap1, List.append_assoc, e, ← h1, hcount]
  · exact (fail_ne_some hd).elim

private theorem headerReads' : Reads Wire.shardHeader encShardHeader := by
  intro bs x s h
  obtain ⟨act, b1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨root, b2, hr, h⟩ := bind_eq_some_inv h
  obtain ⟨lds, b3, hl, h⟩ := bind_eq_some_inv h
  obtain ⟨cs, b4, hc, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  have e1 := vecReads' boolReads' ha
  have e2 := capReads' hr
  have e3 := vecReads' (p := u8) (enc := encU8) (fun h => (u8_reads h).2) hl
  have e4 := vecReads' (vecReads' felt_reads) hc
  simp only [encShardHeader, List.append_assoc, e4, e3, e2, e1]

private theorem messageReads' : Reads Wire.batchMessage encBatchMessage := by
  intro bs x s h
  obtain ⟨args, b1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨mult, b2, hm, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encBatchMessage, List.append_assoc, felt_reads hm, vecReads' felt_reads ha]

private theorem extReads' : Reads ext3 encExt3 := by
  intro bs x s h
  obtain ⟨a, s1, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨b, s2, hb, h⟩ := bind_eq_some_inv h
  obtain ⟨c, _, hc, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encExt3, List.append_assoc, felt_reads hc, felt_reads hb, felt_reads ha]

private theorem prunedReads' : Reads prunedPaths encPrunedPaths := by
  intro bs x s h
  obtain ⟨xs, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  exact vecReads' digest_reads hv

private theorem batchOpeningReads' :
    Reads batchOpening (encBatchOpeningWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨v, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨p, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encBatchOpeningWith, List.append_assoc, prunedReads' hp,
    vecReads' (vecReads' (vecReads' felt_reads)) hv]

private theorem commitStepReads' :
    Reads commitPhaseStep (encCommitPhaseStepWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨n, _, hn, h⟩ := bind_eq_some_inv h
  obtain ⟨v, _, hv, h⟩ := bind_eq_some_inv h
  obtain ⟨p, _, hp, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encCommitPhaseStepWith, List.append_assoc, prunedReads' hp,
    vecReads' (vecReads' extReads') hv, (u8_reads hn).2]

private theorem friReads' : Reads friProof (encFriProofWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨commits, _, h1, h⟩ := bind_eq_some_inv h
  obtain ⟨pow, _, h2, h⟩ := bind_eq_some_inv h
  obtain ⟨inputs, _, h3, h⟩ := bind_eq_some_inv h
  obtain ⟨steps, _, h4, h⟩ := bind_eq_some_inv h
  obtain ⟨fin, _, h5, h⟩ := bind_eq_some_inv h
  obtain ⟨q, _, h6, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encFriProofWith, List.append_assoc, felt_reads h6, vecReads' extReads' h5,
    vecReads' commitStepReads' h4, vecReads' batchOpeningReads' h3, vecReads' felt_reads h2,
    vecReads' capReads' h1]

private theorem roundReads' : Reads openedRound encOpenedRound :=
  vecReads' (vecReads' (vecReads' extReads'))

private theorem prepReads' : Reads preprocessedRound encPreprocessedRound := by
  intro bs x s h
  obtain ⟨v, mid, hov, hv⟩ := bind_eq_some_inv h
  obtain ⟨tag, m1, htag, h⟩ := bind_eq_some_inv hov
  have he := (u8_reads htag).2
  split at h
  · rename_i hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hv)
    simpa [hz, encPreprocessedRound] using he
  · split at h
    · rename_i ho
      obtain ⟨r, m2, hr, h⟩ := bind_eq_some_inv h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
      change (if r.size = 0 then Decoder.fail else pure r) _ = some (x, s) at hv
      split at hv
      · exact (fail_ne_some hv).elim
      · rename_i hn
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv hv)
        simp [encPreprocessedRound, Array.isEmpty, hn, List.append_assoc, roundReads' hr, ← ho, he]
    · exact (fail_ne_some h).elim

private theorem shardReads' : Reads Wire.shardProof (encShardProofWith encPrunedPaths) := by
  intro bs x s h
  obtain ⟨active, _, ha, h⟩ := bind_eq_some_inv h
  obtain ⟨st1, _, h1, h⟩ := bind_eq_some_inv h
  obtain ⟨st2, _, h2, h⟩ := bind_eq_some_inv h
  obtain ⟨quot, _, hq, h⟩ := bind_eq_some_inv h
  obtain ⟨acc, _, he, h⟩ := bind_eq_some_inv h
  obtain ⟨degs, _, hd, h⟩ := bind_eq_some_inv h
  obtain ⟨opening, _, hf, h⟩ := bind_eq_some_inv h
  obtain ⟨oq, _, hoq, h⟩ := bind_eq_some_inv h
  obtain ⟨op, _, hop, h⟩ := bind_eq_some_inv h
  obtain ⟨o1, _, ho1, h⟩ := bind_eq_some_inv h
  obtain ⟨o2, _, ho2, h⟩ := bind_eq_some_inv h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_eq_some_inv h)
  simp only [encShardProofWith, List.append_assoc, roundReads' ho2, roundReads' ho1, prepReads' hop,
    roundReads' hoq, friReads' hf,
    vecReads' (p := u8) (enc := encU8) (fun h => (u8_reads h).2) hd,
    vecReads' extReads' he, capReads' hq, capReads' h2, capReads' h1, vecReads' boolReads' ha]

private theorem claimsLen' (cs : Array (Array Goldilocks)) :
    (claimsMessage cs : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
      (encVec (encVec encFelt) cs).length := by
  have hc (as : Array Goldilocks) :
      (observeNat as.size :: as.toList.map Observation.base :
        List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
        (encVec encFelt as).length := by
    have h := cardinalLeFlat' (enc := encFelt)
      (fun _ => by simp [encFelt, encU64, wireWordLen']) as.toList
    simp only [List.length_cons, List.length_map, vecLen']
    omega
  have := flatLen' hc cs.toList
  simp only [claimsMessage, List.length_cons, vecLen']
  omega

private theorem headerLength' (h : Stark.ShardHeader Goldilocks Digest) :
    (headerObs h).length ≤ (encShardHeader h).length := by
  have ha := cardinalLeFlat' (enc := encBool)
    (fun _ => by simp [encBool, encU8, wireWordLen']) h.active.toList
  have hd := cardinalLeFlat' (enc := encU8)
    (fun _ => by simp [encU8, wireWordLen']) h.logDegrees.toList
  have hc := claimsLen' h.claims
  simp only [headerObs, activeMessage, List.length_append, List.length_map,
    List.length_cons, List.length_nil, encShardHeader, vecLen'] at hc ⊢
  omega

private theorem messageLength' (m : Stark.BatchMessage Goldilocks) :
    (messageObs m).length ≤ (encBatchMessage m).length := by
  have := cardinalLeFlat' (enc := encFelt)
    (fun _ => by simp [encFelt, encU64, wireWordLen']) m.args.toList
  simp only [messageObs, encBatchMessage, vecLen', List.length_cons, List.length_map,
    List.length_nil, List.length_append, encFelt, encU64, wireWordLen']
  omega

private theorem pinCount' (pins : Array (Array (Array GoldilocksExt3))) :
    (pinnedMessage pins : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
      (encOpenedRound pins).length := by
  have he (_ : GoldilocksExt3) : 1 ≤ (encExt3 ‹_›).length := by
    simp [encExt3, encFelt, encU64, wireWordLen']
  have hrow (r : Array GoldilocksExt3) :
      (r.toList.map Observation.ext :
        List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
        (encVec encExt3 r).length := by
    have := cardinalLeFlat' he r.toList
    simp only [List.length_map, vecLen']
    omega
  have hshard (s : Array (Array GoldilocksExt3)) :
      (s.toList.flatMap fun r => r.toList.map Observation.ext :
        List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤
        (encVec (encVec encExt3) s).length := by
    have := flatLen' hrow s.toList
    simp only [vecLen']; omega
  have := flatLen' hshard pins.toList
  simp only [pinnedMessage, encOpenedRound, vecLen']
  omega

private theorem circuitLength' {kb : ByteArray} {k : Key} (hd : decodeKey kb = some k) :
    k.circuits.size ≤ kb.size := by
  have hn (c : KeyCircuit) : 1 ≤ (encKeyCircuit c).length := by
    simp only [encKeyCircuit, List.length_append, encU16, wireWordLen']
    omega
  have h := cardinalLeFlat' hn k.circuits.toList
  rw [← encodeKey_of_decodeKey hd]
  change _ ≤ (encKey k).toArray.size
  simp only [List.size_toArray, encKey, List.length_append, encMany, Array.length_toList] at h ⊢
  omega

private theorem seedSize' (p : KeyParams) : (v6Seed p).size ≤ 110 := by
  have htag : "multi-stark/v6".toUTF8.size = 14 := by decide
  unfold v6Seed
  rw [ByteArray.size_append, htag]
  cases hp : p.stage1Pinning <;>
    simp [ByteArray.size, List.length_append, encU64, wireWordLen']

private theorem initSize' (G : ByteOracleFn) (k : Key) : (v6BatchInit k).input.size ≤ 206 := by
  have h := observeSizeG G (Cryptix.CertiFRI.P3.ChallengerState.new (v6Seed k.params))
    ([observeNat 3, observeNat 2, .digest k.vkDigest] :
      List (Observation Goldilocks GoldilocksExt3 Digest))
  rw [v6BatchInit_eq_challengerOf G] at h
  change _ ≤ (v6Seed k.params).size + 32 * 3 at h
  have := seedSize' k.params
  exact h.trans (by omega)

private theorem shapeLength' (S : System Goldilocks Digest) :
    (shapeMessage S : List (Observation Goldilocks GoldilocksExt3 Digest)).length =
      1 + 7 * S.circuits.size := by
  simp [shapeMessage, List.length_flatMap, Nat.add_comm, Nat.mul_comm]

theorem firstSize_of_obsG (G : ByteOracleFn) {kb : ByteArray} {n : Nat} {k : Key}
    {S : System Goldilocks Digest} {p : PinnedBatch}
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hp : (preambleObs p.batch.preamble).length ≤ n) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage S p.batch.preamble)).input.size ≤ 270 + 224 * kb.size + 32 * n := by
  have hcircs : S.circuits.size = k.circuits.size := by
    rw [(pinnedSystem_spec hs).1, Array.size_map]
  have hfix : (fixedMessage S : List (Observation Goldilocks GoldilocksExt3 Digest)).length ≤ 1 := by
    unfold fixedMessage; split <;> simp
  have hmsg := batchFirstMessage_eq S p.batch.preamble
  apply (observeSizeG G (v6BatchInit k) (batchFirstMessage S p.batch.preamble)).trans
  simp only [hmsg, List.length_append, shapeLength', hcircs]
  have := circuitLength' hk
  have := initSize' G k
  omega

/-- Four runnable buffer bounds from the three separately guarded range streams under every
oracle `G`. -/
theorem rangeSizes_of_streamsFitG (G : ByteOracleFn) {qlog : Circuit Goldilocks → Nat}
    {kb : ByteArray} {preBytes shardBytes : List UInt8} {k : Key} {S : System Goldilocks Digest}
    {a : PinnedBatch} {p : Wire.ShardProof} (i : Nat)
    (hk : decodeKey kb = some k) (hs : k.toPinnedSystem = some S)
    (hr : RangeWire preBytes shardBytes a) (hp : p ∈ a.batch.proofs)
    (hf : VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes preBytes)
      (ofBytes shardBytes) = true)
    (hshape : shapeOkWith qlog S p = true) (hfixed : S.FixedOk)
    (hpins : shardPinsOk S p.active (a.pinned.getD i #[]) = true)
    (ht : tensorCapOk S.fri (claimShape (shardClaimsG G k S a i p)) = true) :
    ((ByteOracle.challengerOf .v6Batch G).observeAll (v6BatchInit k)
        (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
      (afterPinsG G k S a).input.size ≤ 1024 * 2 ^ 64 ∧
      ((ByteOracle.challengerOf .v6Batch G).observeAll (shardInputG G k S a i)
        (secondMessage p)).input.size ≤ 1024 * 2 ^ 64 ∧
      pcsBufferOk
        (mainChallenges (ByteOracle.challengerOf .v6Batch G) (shardInputG G k S a i) p).state
        S.fri (shardClaimsG G k S a i p) p.openingProof = true := by
  obtain ⟨mid, tail, hh, hm, hrnd⟩ := hr.preamble
  have h1 := congrArg List.length (vecReads' headerReads' hh)
  have h2 := congrArg List.length (vecReads' messageReads' hm)
  have h3 := congrArg List.length (roundReads' hrnd)
  have h4 := congrArg List.length (vecReads' shardReads' hr.shards)
  have h5 := encodedMemberSize' a.batch.proofs.toList (by simpa using hp)
  have ph := flatLen' headerLength' a.batch.preamble.headers.toList
  have pm := flatLen' messageLength' a.batch.preamble.messages.toList
  have pn := pinCount' a.pinned
  simp only [List.length_append, List.length_nil, Nat.add_zero, vecLen'] at h1 h2 h4
  simp only [List.length_append, List.length_nil, Nat.add_zero] at h3
  have hobs : (preambleObs a.batch.preamble).length ≤ preBytes.length := by
    simp only [preambleObs, List.length_append, List.length_cons]
    omega
  have hfirst := firstSize_of_obsG G hk hs hobs
  have hpin : (afterPinsG G k S a).input.size ≤ 270 + 224 * kb.size + 64 * preBytes.length := by
    have := sampleExtSizeG G _ (by omega) hfirst
    apply (observeSizeG G _ (pinnedMessage a.pinned)).trans
    omega
  have shrBound : (encShardProofWith encPrunedPaths p).length ≤ shardBytes.length := by omega
  let n := 398 + 224 * kb.size + 64 * preBytes.length + 32 * shardBytes.length
  have hsecond : ((ByteOracle.challengerOf .v6Batch G).observeAll (shardInputG G k S a i)
      (secondMessage p)).input.size ≤ n := by
    have := lookupSizeG G _ (by omega) hpin
    have := oneObservationSizeG G
      (lookupChallenges (ByteOracle.challengerOf .v6Batch G) (afterPinsG G k S a)).2.2
      (observeNat i)
    have := (shardAccCount' p).trans shrBound
    apply (observeSizeG G _ (secondMessage p)).trans
    change (shardInputG G k S a i).input.size + 32 * _ ≤ _
    simp only [shardInputG, secondMessage, List.length_cons, List.length_map, Array.length_toList]
    dsimp [n]
    omega
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true] at hf
  have hv := ((VerifierEntries.inputFits_iff _).mp hf.1.1).1
  have hpre := ((VerifierEntries.inputFits_iff _).mp hf.1.2).1
  have hsh := ((VerifierEntries.inputFits_iff _).mp hf.2).1
  simp only [byteListLen_ofBytes, Array.length_toList] at hv hpre hsh
  change kb.size < 2 ^ 40 at hv
  have hlim : n < 2 ^ 60 := by dsimp [n]; omega
  refine ⟨by omega, by omega, by omega, (pcsBufferOk_eq_true_iff_G G _ _ _ _).2 ?_⟩
  apply pcsSize_of_lengthsG G i n hlim hsecond _ _ _ ht
  · have := (finalSize' p).trans shrBound
    omega
  · exact Exec.Stark.widthsUniform_openingClaimsPinnedWith S p hshape hfixed _ _ _ hpins

/-! ## Section 4: Opening-Proof Transcript (`WireBridge.PcsTranscript`) -/

theorem sampleExtNG_ok01 (G : ByteOracleFn) :
    ∀ (st : CompressWrapPure.ChallengerState) (k : Nat),
      (sampleExtNG G st k).ok = 0 ∨ (sampleExtNG G st k).ok = 1
  | _, 0 => Or.inr rfl
  | st, k + 1 => by
    unfold sampleExtNG
    dsimp only
    split
    · exact Or.inl rfl
    · exact sampleExtNG_ok01 G _ k

/-- **`sampleExtNG` is `sampleExtMany` under `ByteOracle.challengerOf .v6Batch G`**: from related
states, `k` squeezes give CertiFRI's elements and related states; after a squeeze the input is a
32-byte digest. -/
theorem sampleExtNG_bridge (G : ByteOracleFn) :
    ∀ (k : Nat) (st : CompressWrapPure.ChallengerState) (s : Cryptix.CertiFRI.P3.ChallengerState),
      ChallengerRel st s →
      (st.output = .nil ∨ byteListLen st.input = 32) → (sampleExtNG G st k).ok = 1 →
      LRel ExtRel (extGlListToList (sampleExtNG G st k).vals)
          (sampleExtMany (ByteOracle.challengerOf .v6Batch G) k s).1 ∧
        ChallengerRel (sampleExtNG G st k).state
          (sampleExtMany (ByteOracle.challengerOf .v6Batch G) k s).2 ∧
        (k = 0 ∧ (sampleExtNG G st k).state = st ∨
          byteListLen (sampleExtNG G st k).state.input = 32)
  | 0, st, s, hrel, _, _ => ⟨trivial, hrel, Or.inl ⟨rfl, rfl⟩⟩
  | k + 1, st, s, hrel, hst, hok => by
    unfold sampleExtNG at hok ⊢
    dsimp only at hok ⊢
    have o1 : (chSampleExtG G st).ok = 1 := by
      rcases chSampleExtG_ok01 G st with h | h
      · simp [h] at hok
      · exact h
    have hne : ¬ (((chSampleExtG G st).ok == 0) = true) := by simp [o1]
    rw [ite_eq_right hne] at hok ⊢
    obtain ⟨e, s', he, hv, -, hr⟩ := chSampleExtG_spec G hrel o1
    have hl := chSampleExtG_len G st hst o1
    obtain ⟨ih1, ih2, ih3⟩ := sampleExtNG_bridge G k _ s' hr (Or.inr hl) hok
    have hm : sampleExtMany (ByteOracle.challengerOf .v6Batch G) (k + 1) s =
        (e :: (sampleExtMany (ByteOracle.challengerOf .v6Batch G) k s').1,
          (sampleExtMany (ByteOracle.challengerOf .v6Batch G) k s').2) := by
      simp only [sampleExtMany, he]
    rw [hm]
    refine ⟨⟨hv, ih1⟩, ih2, Or.inr ?_⟩
    rcases ih3 with ⟨-, h⟩ | h
    · rw [h]; exact hl
    · exact h

/-- CertiFRI's commit phase as a recursion on the list of rounds, first round first, driven by
`ByteOracle.challengerOf .v6Batch G`. -/
def commitPhaseLG (G : ByteOracleFn) (bits : Nat) :
    List Digest → List Goldilocks → Cryptix.CertiFRI.P3.ChallengerState →
      List GoldilocksExt3 × Bool × Cryptix.CertiFRI.P3.ChallengerState
  | c :: cs, w :: ws, s =>
    let C := ByteOracle.challengerOf .v6Batch G
    let pow := C.checkWitness (C.observe s (.digest c)) bits w
    let beta := C.sampleExt pow.2
    let rest := commitPhaseLG G bits cs ws beta.2
    (beta.1 :: rest.1, pow.1 && rest.2.1, rest.2.2)
  | _, _, s => ([], true, s)

theorem commitPhaseLG_keyedDigest (bits : Nat) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : Cryptix.CertiFRI.P3.ChallengerState),
      commitPhaseLG keyedDigest bits cs ws s = commitPhaseL bits cs ws s
  | c :: cs, w :: ws, s => by
    simp only [commitPhaseLG, commitPhaseL]
    rw [commitPhaseLG_keyedDigest bits cs ws]
    rfl
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl

theorem commitPhaseLG_snoc (G : ByteOracleFn) (bits : Nat) (c : Digest) (w : Goldilocks) :
    ∀ (cs : List Digest) (ws : List Goldilocks) (s : Cryptix.CertiFRI.P3.ChallengerState),
      cs.length = ws.length →
      commitPhaseLG G bits (cs ++ [c]) (ws ++ [w]) s =
        ((commitPhaseLG G bits cs ws s).1 ++
            [((ByteOracle.challengerOf .v6Batch G).sampleExt
              ((ByteOracle.challengerOf .v6Batch G).checkWitness
                ((ByteOracle.challengerOf .v6Batch G).observe
                  (commitPhaseLG G bits cs ws s).2.2 (.digest c)) bits w).2).1],
          (commitPhaseLG G bits cs ws s).2.1 &&
            ((ByteOracle.challengerOf .v6Batch G).checkWitness
              ((ByteOracle.challengerOf .v6Batch G).observe
                (commitPhaseLG G bits cs ws s).2.2 (.digest c)) bits w).1,
          ((ByteOracle.challengerOf .v6Batch G).sampleExt
            ((ByteOracle.challengerOf .v6Batch G).checkWitness
              ((ByteOracle.challengerOf .v6Batch G).observe
                (commitPhaseLG G bits cs ws s).2.2 (.digest c)) bits w).2).2)
  | [], [], s, _ => by simp [commitPhaseLG]
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | c' :: cs, w' :: ws, s, h => by
    simp only [List.cons_append, commitPhaseLG]
    rw [commitPhaseLG_snoc G bits c w cs ws _ (by simpa using h)]
    simp [Bool.and_assoc]

/-- The first `n` rounds of `commitPhase (ByteOracle.challengerOf .v6Batch G)` equal
`commitPhaseLG G` on the first `n` commitments and witnesses. -/
theorem commitPhaseG_eq (G : ByteOracleFn) (bits : Nat) (commits : Array Digest)
    (witnesses : Array Goldilocks) :
    ∀ (n : Nat) (s : Cryptix.CertiFRI.P3.ChallengerState), n ≤ commits.size → n ≤ witnesses.size →
      commitPhase (ByteOracle.challengerOf .v6Batch G) bits commits witnesses n s =
        ((commitPhaseLG G bits (commits.toList.take n) (witnesses.toList.take n) s).1.toArray,
          (commitPhaseLG G bits (commits.toList.take n) (witnesses.toList.take n) s).2.1,
          (commitPhaseLG G bits (commits.toList.take n) (witnesses.toList.take n) s).2.2)
  | 0, s, _, _ => by simp [commitPhase, commitPhaseLG]
  | n + 1, s, hc, hw => by
    rw [commitPhase, commitPhaseG_eq G bits commits witnesses n s (by omega) (by omega)]
    have hc' : commits.toList[n]? = some commits[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    have hw' : witnesses.toList[n]? = some witnesses[n] := by
      rw [Array.getElem?_toList, Array.getElem?_eq_getElem (by omega)]
    rw [List.take_add_one, List.take_add_one, hc', hw']
    simp only [Option.toList_some]
    rw [commitPhaseLG_snoc G bits _ _ _ _ s (by simp; omega)]
    have hgc : commits.getD n default = commits[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    have hgw : witnesses.getD n 0 = witnesses[n] := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega)]; rfl
    simp only [hgc, hgw, List.push_toArray]

theorem pcsBetasG_ok01 (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (ws : U64List) (bits : Nat),
      (pcsBetasG G input comms ws bits).ok = 0 ∨ (pcsBetasG G input comms ws bits).ok = 1
  | _, .nil, .nil, _ => Or.inr rfl
  | _, .nil, .cons _ _, _ => Or.inl rfl
  | _, .cons _ _, .nil, _ => Or.inl rfl
  | input, .cons c rest, .cons w wrest, bits => by
    unfold pcsBetasG
    dsimp only
    split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · exact pcsBetasG_ok01 G _ rest wrest bits

theorem pcsBetasG_sound (G : ByteOracleFn) :
    ∀ (input : ByteList) (comms : MerkleCapList) (witnesses : U64List) (bits : Nat),
      (pcsBetasG G input comms witnesses bits).ok = 1 →
      u64ListLen witnesses = merkleCapListLen comms ∧
        extGlListLen (pcsBetasG G input comms witnesses bits).vals = merkleCapListLen comms ∧
        PowWitnessesValid bits witnesses
  | _, .nil, .nil, _, _ => ⟨rfl, rfl, trivial⟩
  | _, .nil, .cons _ _, _, hok => by simp [pcsBetasG] at hok
  | _, .cons _ _, .nil, _, hok => by simp [pcsBetasG] at hok
  | input, .cons c crest, .cons w wrest, bits, hok => by
    unfold pcsBetasG at hok ⊢
    dsimp only at hok ⊢
    have hpw1 : (pcsCheckWitnessG G (snocCap input c) w bits).ok = 1 := by
      rcases pcsCheckWitnessG_ok01 G (snocCap input c) w bits with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [hpw1])] at hok ⊢
    have hsb1 : (chSampleExtG G (pcsCheckWitnessG G (snocCap input c) w bits).state).ok = 1 := by
      rcases chSampleExtG_ok01 G (pcsCheckWitnessG G (snocCap input c) w bits).state with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [hsb1])] at hok ⊢
    obtain ⟨hlt, h0, -⟩ := pcsCheckWitnessG_sound G hpw1
    obtain ⟨hlw, hlv, hpv⟩ := pcsBetasG_sound G _ crest wrest bits hok
    exact ⟨by simp [u64ListLen, merkleCapListLen, hlw],
      by simp [extGlListLen, merkleCapListLen, hlv],
      ⟨hlt, fun hb => (h0 hb).1, hpv⟩⟩

/-- **`pcsBetasG` is `commitPhaseLG` under `ByteOracle.challengerOf .v6Batch G`**: from related
states, with related commitments and witnesses, an accepted `pcsBetasG G` passes every grinding
check of `commitPhaseLG G`, squeezes CertiFRI's folding challenges, and ends in a related state. -/
theorem pcsBetasG_bridge (G : ByteOracleFn) (bits : Nat) (hbits : bits ≤ 32) :
    ∀ (comms : MerkleCapList) (ws : U64List) (cs : List Digest) (gs : List Goldilocks)
      (input o : ByteList) (s : Cryptix.CertiFRI.P3.ChallengerState),
      ChallengerRel { input := input, output := o } s →
      LRel CapRel (merkleCapListToList comms) cs → LRel U64Rel (u64ListToList ws) gs →
      AllValid (u64ListToList ws) →
      byteListLen input + 40 ≤ 1024 * 2 ^ 64 →
      (pcsBetasG G input comms ws bits).ok = 1 →
      (commitPhaseLG G bits cs gs s).2.1 = true ∧
        LRel ExtRel (extGlListToList (pcsBetasG G input comms ws bits).vals)
          (commitPhaseLG G bits cs gs s).1 ∧
        (∃ o', ChallengerRel { input := (pcsBetasG G input comms ws bits).state.input, output := o' }
          (commitPhaseLG G bits cs gs s).2.2) ∧
        byteListLen (pcsBetasG G input comms ws bits).state.input ≤ max (byteListLen input) 32
  | .nil, .nil, [], [], input, o, s, hrel, _, _, _, _, _ =>
    ⟨rfl, trivial, ⟨o, hrel⟩, Nat.le_max_left _ _⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetasG] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, _, hok => by simp [pcsBetasG] at hok
  | .nil, .nil, _ :: _, _, _, _, _, _, hc, _, _, _, _ => by
    simp [merkleCapListToList, LRel] at hc
  | .nil, .nil, [], _ :: _, _, _, _, _, _, hw, _, _, _ => by
    simp [u64ListToList, LRel] at hw
  | .cons _ _, .cons _ _, [], _, _, _, _, _, hc, _, _, _, _ => by
    simp [merkleCapListToList, LRel] at hc
  | .cons _ _, .cons _ _, _ :: _, [], _, _, _, _, _, hw, _, _, _ => by
    simp [u64ListToList, LRel] at hw
  | .cons c crest, .cons w wrest, d :: ds, g :: gs, input, o, s, hrel, hc, hw, hv, hsz, hok => by
    simp only [merkleCapListToList, LRel] at hc
    simp only [u64ListToList, LRel] at hw
    obtain ⟨hcd, hc⟩ := hc
    obtain ⟨hwg, hw⟩ := hw
    have hvw : ValidU64Bytes w := hv w (by simp [u64ListToList])
    have hvr : AllValid (u64ListToList wrest) := fun y hy => hv y (by simp [u64ListToList, hy])
    have hcap : capOnto c .nil = ofUInt8List (obs3Bytes (.digest d :
        Observation Goldilocks GoldilocksExt3 Digest)).data.toList := by
      rw [hcd, show (ByteList.nil) = ofUInt8List [] from rfl,
        show capOnto (.cons (digestBytesOf d) .nil) (ofUInt8List []) =
          digestBytesOnto (digestBytesOf d) (ofUInt8List []) from rfl,
        onto_digest, obs3Bytes_digest, List.append_nil]
    have hsize := rel_size hrel
    dsimp only at hsize
    have hrel1 := challengerRel_absorb hrel (obs3Bytes (.digest d :
      Observation Goldilocks GoldilocksExt3 Digest)) (by
        rw [observeBytes_size, obs3Bytes_size]; simp only [obs3Width] at *; omega)
    rw [← hcap] at hrel1
    have hobs : (ByteOracle.challengerOf .v6Batch G).observe s (.digest d) =
        s.observeBytes (obs3Bytes (.digest d)) := challengerOf_observe G s _
    unfold pcsBetasG at hok ⊢
    dsimp only at hok ⊢
    unfold snocCap at hok ⊢
    have hpw1 : (pcsCheckWitnessG G (byteListAppend input (capOnto c .nil)) w bits).ok = 1 := by
      rcases pcsCheckWitnessG_ok01 G (byteListAppend input (capOnto c .nil)) w bits with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [hpw1])] at hok ⊢
    obtain ⟨hpwT, hrelP, hout, -⟩ := pcsCheckWitnessG_bridge G hrel1 hbits hwg hvw (by
      rw [observeBytes_size, obs3Bytes_size]; simp only [obs3Width]; omega) hpw1
    rw [← hobs] at hpwT hrelP
    generalize hPW : pcsCheckWitnessG G (byteListAppend input (capOnto c .nil)) w bits = pw
      at hok ⊢ hrelP hout
    have o1 : (chSampleExtG G pw.state).ok = 1 := by
      rcases chSampleExtG_ok01 G pw.state with h | h
      · simp [h] at hok
      · exact h
    rw [ite_eq_right (by simp [o1])] at hok ⊢
    obtain ⟨e, s', he, hval, -, hrel2⟩ := chSampleExtG_spec G hrelP o1
    have hl2 := chSampleExtG_len G pw.state hout o1
    obtain ⟨t1, t2, ⟨o', t3⟩, t4⟩ := pcsBetasG_bridge G bits hbits crest wrest ds gs
      (chSampleExtG G pw.state).state.input (chSampleExtG G pw.state).state.output s' hrel2 hc hw hvr
      (by rw [hl2]; norm_num) hok
    have hstep : commitPhaseLG G bits (d :: ds) (g :: gs) s =
        (e :: (commitPhaseLG G bits ds gs s').1,
          ((ByteOracle.challengerOf .v6Batch G).checkWitness
              ((ByteOracle.challengerOf .v6Batch G).observe s (.digest d)) bits g).1 &&
            (commitPhaseLG G bits ds gs s').2.1,
          (commitPhaseLG G bits ds gs s').2.2) := by
      simp only [commitPhaseLG]
      rw [show (ByteOracle.challengerOf .v6Batch G).sampleExt
          ((ByteOracle.challengerOf .v6Batch G).checkWitness
            ((ByteOracle.challengerOf .v6Batch G).observe s (.digest d)) bits g).2 =
          (e, s') from he]
    rw [hstep]
    refine ⟨by rw [hpwT, t1]; rfl, ⟨hval, t2⟩, ⟨o', t3⟩, ?_⟩
    dsimp only
    rw [hl2] at t4
    exact le_trans t4 (by simp)

/-- From related states, `sampleQueryIndicesG G` yields the query indices of
`(ByteOracle.challengerOf .v6Batch G).sampleIndices` for `L ≤ 32`, with `L` valid bits each. -/
theorem sampleQueryIndicesG_bridge (G : ByteOracleFn) (L : Nat) (hL : L ≤ 32) :
    ∀ (n : Nat) (st : CompressWrapPure.ChallengerState) (s : Cryptix.CertiFRI.P3.ChallengerState),
      ChallengerRel st s →
      LRel (fun bits i => bitsToNum bits = i)
          (bitListListToList (sampleQueryIndicesG G st n L))
          ((ByteOracle.challengerOf .v6Batch G).sampleIndices L n s) ∧
        ValidQueryIndices L (sampleQueryIndicesG G st n L)
  | 0, _, _, _ => ⟨trivial, trivial⟩
  | n + 1, st, s, hrel => by
    obtain ⟨hlen, hv, hnum, hrel'⟩ := chSampleBitsG_eq_sampleBits G hrel hL
    obtain ⟨ih1, ih2⟩ := sampleQueryIndicesG_bridge G L hL n _ _ hrel'
    exact ⟨⟨hnum, ih1⟩, ⟨hv, hlen, ih2⟩⟩

/-- Challenges of CertiFRI's PCS run from state `s` under `ByteOracle.challengerOf .v6Batch G`. -/
abbrev pcsChallengesG (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : TensorChallenges GoldilocksExt3 :=
  transcriptFromTensor (ByteOracle.challengerOf .v6Batch G) s params (claimShape claims)
    (claimValues claims) proof

theorem pcsChallengesG_keyedDigest (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    pcsChallengesG keyedDigest s params claims proof = pcsChallenges s params claims proof := rfl

/-- Acceptance of the oracle-parameterized mirror PCS check `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsAcceptsG (G : ByteOracleFn) (a : PcsArgs) : Prop :=
  pcsFriVerifyG G a.postZetaInput a.stage1 a.stage2 a.qOpened a.prepOpt a.opening a.s1c a.s2c a.qc
    a.prepCommit a.prepIndices a.logDegrees a.zeta a.logBlowup a.logFinalPolyLen a.maxLogArity
    a.numQueries a.commitPowBits a.queryPowBits a.pinning a.z0 = 1

/-- Column challenges sampled by `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsColResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  sampleExtNG G { input := byteListAppend a.postZetaInput a.obs, output := .nil }
    (CompressWrapPure.tensorNumChallenges a.maxW)

/-- Opening challenges sampled by `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsOpenResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  sampleExtNG G (pcsColResG G a).state (CompressWrapPure.tensorNumChallenges a.maxOpen)

/-- Folding challenges sampled by `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsBetaResG (G : ByteOracleFn) (a : PcsArgs) : SampleExtNOut :=
  pcsBetasG G (pcsOpenResG G a).state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits

/-- Transcript input to `pcsCheckWitnessG G` for the query grinding witness. -/
def pcsInp2G (G : ByteOracleFn) (a : PcsArgs) : ByteList :=
  obsLogArities (byteListAppend (pcsBetaResG G a).state.input (extRowOnto a.opening.finalPoly .nil))
    a.opening.commitPhaseOpenings

/-- Query grinding witness check of `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsQpwResG (G : ByteOracleFn) (a : PcsArgs) : PowCheckOut :=
  pcsCheckWitnessG G (pcsInp2G G a) a.opening.queryPowWitness a.queryPowBits

/-- Query index bits sampled by `pcsFriVerifyG G` on `a : PcsArgs`. -/
def pcsIndicesG (G : ByteOracleFn) (a : PcsArgs) : BitListList :=
  sampleQueryIndicesG G (pcsQpwResG G a).state a.numQueries a.logGmax

theorem pcsAcceptsG_keyedDigest (a : PcsArgs) : pcsAcceptsG keyedDigest a = a.Accepts := by
  simp only [pcsAcceptsG, PcsArgs.Accepts, pcsFriVerifyG_keyedDigest]

theorem pcsColResG_keyedDigest (a : PcsArgs) : pcsColResG keyedDigest a = a.colRes := by
  simp only [pcsColResG, PcsArgs.colRes, sampleExtNG_keyedDigest]

theorem pcsOpenResG_keyedDigest (a : PcsArgs) : pcsOpenResG keyedDigest a = a.openRes := by
  simp only [pcsOpenResG, PcsArgs.openRes, pcsColResG_keyedDigest, sampleExtNG_keyedDigest]

theorem pcsBetaResG_keyedDigest (a : PcsArgs) : pcsBetaResG keyedDigest a = a.betaRes := by
  simp only [pcsBetaResG, PcsArgs.betaRes, pcsOpenResG_keyedDigest, pcsBetasG_keyedDigest]

theorem pcsInp2G_keyedDigest (a : PcsArgs) : pcsInp2G keyedDigest a = a.inp2 := by
  simp only [pcsInp2G, PcsArgs.inp2, pcsBetaResG_keyedDigest]

theorem pcsQpwResG_keyedDigest (a : PcsArgs) : pcsQpwResG keyedDigest a = a.qpwRes := by
  simp only [pcsQpwResG, PcsArgs.qpwRes, pcsInp2G_keyedDigest, pcsCheckWitnessG_keyedDigest]

theorem pcsIndicesG_keyedDigest (a : PcsArgs) : pcsIndicesG keyedDigest a = a.indices := by
  simp only [pcsIndicesG, PcsArgs.indices, pcsQpwResG_keyedDigest, sampleQueryIndicesG_keyedDigest]

/-- Every squeeze and transcript check of an accepted `pcsFriVerifyG G` run succeeds, and the
first-domain log-size, final-polynomial length, and commit-step count satisfy the checked bounds. -/
theorem pcsAcceptsG_spec (G : ByteOracleFn) {a : PcsArgs} (h : pcsAcceptsG G a) :
    (pcsColResG G a).ok = 1 ∧ (pcsOpenResG G a).ok = 1 ∧ (pcsBetaResG G a).ok = 1 ∧
      (pcsQpwResG G a).ok = 1 ∧ a.logGmax < 33 ∧
      extGlListLen a.opening.finalPoly = pow2NatExact a.logFinalPolyLen ∧
      commitStepListLen a.opening.commitPhaseOpenings =
        merkleCapListLen a.opening.commitPhaseCommits := by
  unfold pcsAcceptsG pcsFriVerifyG at h
  dsimp only at h
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t ht
    by_cases hc : c
    · rw [ite_eq_left hc] at ht; cases ht
    · rw [ite_eq_right hc] at ht; exact ht
  have hfp : extGlListLen a.opening.finalPoly = pow2NatExact a.logFinalPolyLen := by
    have h' := hstep (hstep (hstep h))
    by_contra hne
    rw [← pow2NatSmall_eq_pow2NatExact] at hne
    rw [ite_eq_left (by simpa using hne)] at h'
    cases h'
  have hcs : commitStepListLen a.opening.commitPhaseOpenings =
      merkleCapListLen a.opening.commitPhaseCommits := by
    have h' := hstep (hstep h)
    by_contra hne
    rw [ite_eq_left (by simpa using hne)] at h'
    cases h'
  have h := hstep (hstep (hstep (hstep (hstep h))))
  generalize hcolEq : sampleExtNG G _ _ = colRes at h
  have e1 : pcsColResG G a = colRes := hcolEq
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at h
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at h
  have e2 : pcsOpenResG G a = openRes := by rw [← hopenEq, ← e1]; rfl
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at h
  generalize hbetaEq : pcsBetasG G openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at h
  have e3 : pcsBetaResG G a = betaRes := by rw [← hbetaEq, ← e2]; rfl
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at h
  generalize hqpwEq : pcsCheckWitnessG G _ a.opening.queryPowWitness a.queryPowBits = qpwRes at h
  have e4 : pcsQpwResG G a = qpwRes := by rw [← hqpwEq, ← e3]; rfl
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at h
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at h
  have hgm : ¬ (sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
      (a.logBlowup + a.logFinalPolyLen) ≥ 33) := by
    intro hge
    rw [ite_eq_left hge] at h
    cases h
  refine ⟨?_, ?_, ?_, ?_, by unfold PcsArgs.logGmax; omega, hfp, hcs⟩
  · exact (sampleExtNG_ok01 G _ _).resolve_left (show ¬ (pcsColResG G a).ok = 0 by rw [e1]; exact hcol0)
  · exact (sampleExtNG_ok01 G _ _).resolve_left (show ¬ (pcsOpenResG G a).ok = 0 by rw [e2]; exact hopen0)
  · exact (pcsBetasG_ok01 G _ _ _ _).resolve_left (show ¬ (pcsBetaResG G a).ok = 0 by rw [e3]; exact hbeta0)
  · exact (pcsCheckWitnessG_ok01 G _ _ _).resolve_left
      (show ¬ (pcsQpwResG G a).ok = 0 by rw [e4]; exact hqpw0)

/-- **Opening-proof transcript bridge for an arbitrary byte oracle `G`.** From related states
after `ζ`, with matching absorbed values, challenge counts, round count, first-domain bits,
grinding bits, query count, binary folding schedule, valid witness bytes, and challenger buffer
bound, an accepted `pcsFriVerifyG G` run reproduces `pcsChallengesG G`: every proof-of-work check
passes, the column, opening, and folding challenges match the mirror's (`ExtRel`), and the query
indices equal the values of the mirror's index bits. -/
theorem pcsChallengesG_bridge (G : ByteOracleFn) {a : PcsArgs} (hacc : pcsAcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hobs : a.obs = ofUInt8List
      (obs3ListBytes ((claimValues claims).toList.map Observation.ext)).data.toList)
    (hne : (claimValues claims).size ≠ 0)
    (hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    (hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)))
    (hR : numRounds params (claimShape claims) = merkleCapListLen a.opening.commitPhaseCommits)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hnq : params.numQueries = a.numQueries)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hla : ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings, st.logArity = 1)
    (hvw : AllValid (u64ListToList a.opening.commitPowWitnesses))
    (hvq : ValidU64Bytes a.opening.queryPowWitness)
    (hsz : ((ByteOracle.challengerOf .v6Batch G).observeAll s
          ((claimValues claims).toList.map Observation.ext)).input.size
        + 24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) + 80
          ≤ 1024 * 2 ^ 64) :
    (pcsChallengesG G s params claims proof).powOk = true ∧
      LRel ExtRel (extGlListToList (pcsColResG G a).vals)
        (pcsChallengesG G s params claims proof).schedule.colChallenges.toList ∧
      LRel ExtRel (extGlListToList (pcsOpenResG G a).vals)
        (pcsChallengesG G s params claims proof).schedule.openChallenges.toList ∧
      LRel ExtRel (extGlListToList (pcsBetaResG G a).vals)
        (pcsChallengesG G s params claims proof).betas.toList ∧
      LRel (fun bits i => bitsToNum bits = i) (bitListListToList (pcsIndicesG G a))
        (pcsChallengesG G s params claims proof).indices.toList ∧
      ValidQueryIndices a.logGmax (pcsIndicesG G a) := by
  obtain ⟨hc1, ho1, hb1, hq1, hg33, hfpl, hcs⟩ := pcsAcceptsG_spec G hacc
  obtain ⟨hFc, hFw, -, -, hFfp, hFq⟩ := hF
  have hvne : (claimValues claims).toList.map Observation.ext ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    intro h
    apply hne
    have := congrArg List.length h
    simpa using this
  set C := ByteOracle.challengerOf .v6Batch G
  set s1 := C.observeAll s ((claimValues claims).toList.map Observation.ext) with hs1
  have hs1' : s1 = s.observeBytes (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) := challengerOf_observeAll_ne_nil G s _ hvne
  have hrel1 : ChallengerRel { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 := by
    have := challengerRel_absorb hrel (obs3ListBytes ((claimValues claims).toList.map
      Observation.ext)) (by rw [← hs1']; omega)
    rw [← hs1', ← hobs] at this
    exact this
  have hsz1 := rel_size hrel1
  dsimp only at hsz1
  obtain ⟨hcolV, hrelC, hcolL⟩ := sampleExtNG_bridge G (CompressWrapPure.tensorNumChallenges a.maxW)
    { input := byteListAppend a.postZetaInput a.obs, output := .nil } s1 hrel1 (Or.inl rfl) hc1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxW) s1 =
    sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims))) s1
    by rw [hkc]] at hcolV hrelC
  set s1c := (sampleExtMany C (Fri.tensorNumChallenges (maxWidth (claimShape claims)))
    s1).2 with hs1c
  have hcolO : (pcsColResG G a).state.output = .nil ∨
      byteListLen (pcsColResG G a).state.input = 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · left; exact (congrArg CompressWrapPure.ChallengerState.output h).trans rfl
    · right; exact h
  have hcolLen : byteListLen (pcsColResG G a).state.input ≤ s1.input.size + 32 := by
    rcases hcolL with ⟨-, h⟩ | h
    · have : (pcsColResG G a).state.input = byteListAppend a.postZetaInput a.obs :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this, ← hsz1]; omega
    · have : byteListLen (pcsColResG G a).state.input = 32 := h
      omega
  obtain ⟨hopV, hrelO, hopL⟩ := sampleExtNG_bridge G (CompressWrapPure.tensorNumChallenges a.maxOpen)
    (pcsColResG G a).state s1c hrelC hcolO ho1
  rw [show sampleExtMany C (CompressWrapPure.tensorNumChallenges a.maxOpen) s1c =
    sampleExtMany C
      (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c
    by rw [hko]] at hopV hrelO
  set s2 := (sampleExtMany C
    (Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims))) s1c).2
    with hs2
  have hopLen : byteListLen (pcsOpenResG G a).state.input ≤ s1.input.size + 32 := by
    rcases hopL with ⟨-, h⟩ | h
    · have : (pcsOpenResG G a).state.input = (pcsColResG G a).state.input :=
        congrArg CompressWrapPure.ChallengerState.input h
      rw [this]; exact hcolLen
    · have : byteListLen (pcsOpenResG G a).state.input = 32 := h
      omega
  obtain ⟨hbT, hbV, ⟨o2, hrelB⟩, hbL⟩ := pcsBetasG_bridge G a.commitPowBits hcb32
    a.opening.commitPhaseCommits a.opening.commitPowWitnesses proof.commitPhaseCommits.toList
    proof.commitPowWitnesses.toList (pcsOpenResG G a).state.input (pcsOpenResG G a).state.output s2
    hrelO hFc hFw hvw (by omega) hb1
  have hcsz : proof.commitPhaseCommits.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFc.length_eq, len_merkleCapListToList]
  have hwsz : proof.commitPowWitnesses.size = merkleCapListLen a.opening.commitPhaseCommits := by
    rw [← Array.length_toList, ← hFw.length_eq, ← u64ListLen_eq,
      (pcsBetasG_sound G _ _ _ _ hb1).1]
  have hcp := commitPhaseG_eq G a.commitPowBits proof.commitPhaseCommits proof.commitPowWitnesses
    (numRounds params (claimShape claims)) s2 (by omega) (by omega)
  rw [List.take_of_length_le (by simp; omega), List.take_of_length_le (by simp; omega)] at hcp
  set cpL := commitPhaseLG G a.commitPowBits proof.commitPhaseCommits.toList
    proof.commitPowWitnesses.toList s2 with hcpL
  have hfpne : proof.finalPoly.size ≠ 0 := by
    have := hFfp.length_eq
    rw [len_extGlListToList, hfpl, Array.length_toList] at this
    have := pow2NatExact_pos a.logFinalPolyLen
    omega
  have hfmne : finalMessage (numRounds params (claimShape claims)) proof.finalPoly ≠
      ([] : List (Observation Goldilocks GoldilocksExt3 Digest)) := by
    unfold finalMessage
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_map, List.length_replicate, Array.length_toList,
      List.length_nil] at this
    omega
  set s3 := C.observeAll cpL.2.2
    (finalMessage (numRounds params (claimShape claims)) proof.finalPoly) with hs3
  have hs3' : s3 = cpL.2.2.observeBytes (obs3ListBytes
      (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)) :=
    challengerOf_observeAll_ne_nil G _ _ hfmne
  have hfmLen : (obs3ListBytes (finalMessage (numRounds params (claimShape claims))
      proof.finalPoly : List (Observation Goldilocks GoldilocksExt3 Digest))).size =
      24 * proof.finalPoly.size + 8 * numRounds params (claimShape claims) := by
    rw [ByteArray.size, ← Array.length_toList, finalMessage_bytes, List.length_append,
      flatMap_extBytes_length, replicate_ones_length, Array.length_toList]
  have hBsz := rel_size hrelB
  dsimp only at hBsz
  have hrel3 : ChallengerRel { input := pcsInp2G G a, output := .nil } s3 := by
    have := challengerRel_absorb hrelB (obs3ListBytes
      (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)) (by
        rw [observeBytes_size, hfmLen, hBsz]
        have : max (byteListLen (pcsOpenResG G a).state.input) 32 ≤ s1.input.size + 32 := by omega
        omega)
    rw [← hs3'] at this
    have hinp : pcsInp2G G a = byteListAppend (pcsBetaResG G a).state.input
        (ofUInt8List (obs3ListBytes
          (finalMessage (numRounds params (claimShape claims)) proof.finalPoly)).data.toList) := by
      unfold pcsInp2G
      rw [obsLogArities_ones _ _ hla, show (ByteList.nil) = ofUInt8List [] from rfl,
        onto_extRow _ _ _ hFfp, byteListAppend_assoc, ← ofUInt8List_append, finalMessage_bytes,
        List.append_nil, hcs, hR]
    rw [hinp]
    exact this
  obtain ⟨hpowT, hrelQ, -, -⟩ := pcsCheckWitnessG_bridge G hrel3 hqb32 hFq hvq (by
    rw [hs3', observeBytes_size, hfmLen, hBsz]
    have : max (byteListLen (pcsOpenResG G a).state.input) 32 ≤ s1.input.size + 32 := by omega
    omega) hq1
  set pow := C.checkWitness s3 a.queryPowBits proof.queryPowWitness with hpow
  obtain ⟨hidx, hvalid⟩ := sampleQueryIndicesG_bridge G a.logGmax (by omega) a.numQueries
    (pcsQpwResG G a).state pow.2 hrelQ
  have hch : pcsChallengesG G s params claims proof =
      { schedule := (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
          (maxOpeningsPerHeight params.logBlowup (claimShape claims))).1
        betas := (commitPhase C params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses (numRounds params (claimShape claims))
          (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
            (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).1
        powOk := (commitPhase C params.commitPowBits proof.commitPhaseCommits
          proof.commitPowWitnesses (numRounds params (claimShape claims))
          (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
            (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.1 &&
          (C.checkWitness (C.observeAll
            (commitPhase C params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses (numRounds params (claimShape claims))
              (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
                (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.2
            (finalMessage (numRounds params (claimShape claims)) proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).1
        indices := (C.sampleIndices
          (logMaxHeight params.logBlowup (claimShape claims)) params.numQueries
          (C.checkWitness (C.observeAll
            (commitPhase C params.commitPowBits proof.commitPhaseCommits
              proof.commitPowWitnesses (numRounds params (claimShape claims))
              (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
                (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2).2.2
            (finalMessage (numRounds params (claimShape claims)) proof.finalPoly))
            params.queryPowBits proof.queryPowWitness).2).toArray } := rfl
  have hsch2 : (TensorSchedule.sample C s1 (maxWidth (claimShape claims))
      (maxOpeningsPerHeight params.logBlowup (claimShape claims))).2 = s2 := rfl
  rw [hch, hsch2, hcb, hqb, hnq, hn, hcp]
  refine ⟨?_, hcolV, hopV, hbV, ?_, hvalid⟩
  · show (cpL.2.1 && (C.checkWitness s3 a.queryPowBits proof.queryPowWitness).1) = true
    rw [hbT, hpowT]; rfl
  · show LRel _ (bitListListToList (pcsIndicesG G a))
      (C.sampleIndices a.logGmax a.numQueries pow.2).toArray.toList
    rw [List.toList_toArray]
    exact hidx

/-! ## Section 5: Axiom Checks -/

/-- info: 'WireBridgeG.EntryBuffers.verifyRootBytesWithFloorG_stmt_eq_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verifyRootBytesWithFloorG_stmt_eq_entry

/-- info: 'WireBridgeG.EntryBuffers.recursionEntryG_digests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionEntryG_digests

/-- info: 'WireBridgeG.EntryBuffers.aggrVerifyChildBytesG_mirrorAccepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrVerifyChildBytesG_mirrorAccepts

/-- info: 'WireBridgeG.EntryBuffers.shardSize_of_streamsFitG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms shardSize_of_streamsFitG

/-- info: 'WireBridgeG.EntryBuffers.pcsBufferOk_of_streamsFitG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsBufferOk_of_streamsFitG

/-- info: 'WireBridgeG.EntryBuffers.rangeSizes_of_streamsFitG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rangeSizes_of_streamsFitG

/-- info: 'WireBridgeG.EntryBuffers.pcsChallengesG_bridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsChallengesG_bridge

end WireBridgeG.EntryBuffers
