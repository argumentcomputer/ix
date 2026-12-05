import IxCCAiur.Compression.Refine.Outer.Transfer
import IxCCAiur.Compression.Refine.Outer.Mirror
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAssembly
import IxCCAiur.Compression.Refine.Aggr.ShapesHash
import IxCCAiur.Compression.Refine.SysDes.System
import IxCCAiur.Compression.Refine.SysDes.Claims
import Ix.Cert.ProgramBridge.OuterZkSourceSound

/-! # Unconditional closure of H-2 (`RecursionMirrorH2` / `RecursionEntryH2`) (`Refine.Outer.EntryH2`)

Connects the deployed recursive verifier entry `MultiStark::verify_multi_stark_proof(a, b)`
(`MultiStarkSource.Recursion.source`) end-to-end to the pure mirror
(`RecursionEntryPure.verifyMultiStarkProofPure` and its fuel-parameterized lenient counterpart
`verifyMultiStarkProofPureF`) with **zero open leaves**:

* `verify_multi_stark_proof_refinesF`: refines any observed execution of
  `MultiStark::verify_multi_stark_proof [a, b]` under `FieldArgsBoundedOn (· ∈ retainedNamesRec)`
  and `SampleBound fuel calls`:
  1. recovers concrete system bytes `kb` and claims bytes `cb` (each `≤ 8 * 2 ^ 39 + 7 < 2 ^ 64`)
     with `packDigest8 (Address.blake3Pure kb) = a` and `packDigest8 (Address.blake3Pure cb) = b`;
  2. proves `(readSystem kb).ok = 1`, `(readClaimsLax cb).ok = 1`, and `(readClaimsLax cb).rest = .nil`;
  3. whenever `cb.size < 2 ^ 35` (the mirror's `< 2 ^ 32` count domain), constructs a canonical
     proof `pb : ByteArray` accepted by `verifyMultiStarkProofPureF fuel sd cd kb cb pb = 1`.
* `recursionMirrorH2_lenient`: **unconditional** inhabitant of
  `Ix.Cert.ProgramBridge.RecursionMirrorH2 (· ∈ retainedNamesRec) RecursionEntryMirrorLenient`
  (discharging `SampleBound` unconditionally via `sampleBound_of_length calls`).
* `recursionMirrorH2_of_retainedOkB`: lifts `retainedOkB retainedNamesRec cert = true` to
  `RecursionMirrorH2 cert.compiled.Retained RecursionEntryMirrorLenient`.
* `outerSource_recursionEntry_lenient` & `outerSource_recursionEntry_knownClaims`: applies H-2 to
  `OuterSourceHolds L pre`; for any known verifier-side claims bytes `cb₀` (`cb₀.size < 2 ^ 35`),
  concludes **either** full lenient mirror acceptance `verifyMultiStarkProofPureF fuel sd cd kb cb₀ pb = 1`
  **or** a concrete 256-bit BLAKE3 collision `cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀`.
* `outerVerify_source_sound_closed`, `outerVerify_zk_source_sound_closed`,
  `outerVerify_zk_source_sound_bits_123_7_closed`, `outerVerify_zk_source_sound_bits_123_closed`:
  end-to-end transparent and hiding outer soundness theorems directly to `OuterMirrorLenientHolds`
  with **zero** external `hMirror : RecursionMirrorH2` hypothesis.
* `verify_multi_stark_proof_strict64` & `recursionEntryH2_of_strict64`: strict fuel-64
  specialization into `Refine.Outer.RecursionEntryMirror` (`verifyMultiStarkProofPure = 1`).

## Circuit-vs-mirror boundary notes

Two minor, explicit differences exist between the deployed circuit and the strict pure mirror:
1. **Transcript sampler fuel**: deployed `Transcript::ch_sample_field` uses an unbounded rejection
   loop, whereas `CompressWrapPure.chSampleGl` caps rejections at `64`. `verifyMultiStarkProofPureF`
   matches the deployed circuit unconditionally at `fuel = calls.length + 1` (or at the uniform
   constant `circuitFuel = 2 ^ 39` under `ClaimTable`), and coincides definitionally with
   `verifyMultiStarkProofPure` at `fuel = 64` (`verifyMultiStarkProofPureF_64`).
2. **Claims count range**: deployed `ProofDeserialize::read_count` accepts 7-byte counts `< 2 ^ 56`,
   whereas `StarkWire.readClaims` enforces `< 2 ^ 32`. When `cb.size < 2 ^ 35` (which holds
   automatically for any known claims `cb₀` up to a 256-bit BLAKE3 collision,
   `outerSource_recursionEntry_knownClaims`), the two decoders coincide (`readClaims_of_lax`). -/

set_option autoImplicit false

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RecursionEntryPure WireBridge Refine.Lenient
open Refine.StarkVerifier
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStarkRefinement (packDigest8 packDigest8_inj address_blake3Pure_size)
open CertiFri CertiFri.P3 CertiFri.Stark CertiFri.P3.Wire
open CertiFri.Oracle CertiFri.Oracle.OracleComp CertiFri.Exec CertiFri.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open VerifyBytesZkSingleSound VerifyBytesZkSingleImported VerifyBytesZkSingleKeyed
  VerifyBytesZkKeyed CompactZkTransfer
open MultiStark (F)
open MultiStarkSource.Aggregate.Sample (stream_mono)

/-! ## Lenient recursion entry mirror -/

/-- Fuel-parameterized mirror of `MultiStark::verify_multi_stark_proof` with a configurable
security-floor toggle. Coincides with `RecursionEntryPure.verifyMultiStarkProofWithFloor` at
`fuel = 64`. -/
def verifyMultiStarkProofWithFloorF (fuel enforceFloor : Nat)
    (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  if digestWordsEqNat (packDigest (blake3HashBytes sysBytes)) systemDigest == 0 then 0
  else if digestWordsEqNat (packDigest (blake3HashBytes claimsBytes)) claimsDigest == 0 then 0
  else verifyBatchBytesCoreF fuel enforceFloor sysBytes claimsBytes proofBytes

/-- Fuel-parameterized mirror of `MultiStark::verify_multi_stark_proof` under the production
security floor (`enforceFloor = 1`). -/
abbrev verifyMultiStarkProofPureF (fuel : Nat) (systemDigest claimsDigest : Digest32Words)
    (sysBytes claimsBytes proofBytes : ByteList) : Nat :=
  verifyMultiStarkProofWithFloorF fuel 1 systemDigest claimsDigest sysBytes claimsBytes proofBytes

theorem verifyMultiStarkProofWithFloorF_64 (ef : Nat) (sd cd : Digest32Words)
    (kb cb pb : ByteList) :
    verifyMultiStarkProofWithFloorF 64 ef sd cd kb cb pb =
      verifyMultiStarkProofWithFloor ef sd cd kb cb pb := by
  unfold verifyMultiStarkProofWithFloorF verifyMultiStarkProofWithFloor
  rw [verifyBatchBytesCoreF_64]

theorem verifyMultiStarkProofPureF_64 (sd cd : Digest32Words) (kb cb pb : ByteList) :
    verifyMultiStarkProofPureF 64 sd cd kb cb pb =
      verifyMultiStarkProofPure sd cd kb cb pb :=
  verifyMultiStarkProofWithFloorF_64 1 sd cd kb cb pb

theorem verifyMultiStarkProofWithFloorF_eq_one_iff {fuel ef : Nat} {sd cd : Digest32Words}
    {kb cb pb : ByteList} :
    verifyMultiStarkProofWithFloorF fuel ef sd cd kb cb pb = 1 ↔
      packDigest (blake3HashBytes kb) = sd ∧ packDigest (blake3HashBytes cb) = cd ∧
        verifyBatchBytesCoreF fuel ef kb cb pb = 1 := by
  unfold verifyMultiStarkProofWithFloorF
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

/-! ## Digest and nil-stream helpers -/

private theorem digest8OfWords_of_digestWV_eq {a : Digest8} {w : Digest32Words}
    (h : IxVM.Refinement.digestValue a = Refine.Aggregation.digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digestValue, Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ,
    List.ofFn_zero, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i
  · simpa [digest8OfWords, digest32WordsToList] using h0.symm
  · simpa [digest8OfWords, digest32WordsToList] using h1.symm
  · simpa [digest8OfWords, digest32WordsToList] using h2.symm
  · simpa [digest8OfWords, digest32WordsToList] using h3.symm
  · simpa [digest8OfWords, digest32WordsToList] using h4.symm
  · simpa [digest8OfWords, digest32WordsToList] using h5.symm
  · simpa [digest8OfWords, digest32WordsToList] using h6.symm
  · simpa [digest8OfWords, digest32WordsToList] using h7.symm

private theorem repBytes_nil_of_load_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem byteArray_of_list_size (l : List UInt8) :
    (⟨l.toArray⟩ : ByteArray).size = l.length := by
  simp [ByteArray.size]

private theorem byteArray_of_list_toList (l : List UInt8) :
    (⟨l.toArray⟩ : ByteArray).data.toList = l := by
  simp

/-! ## Core refinement of `MultiStark::verify_multi_stark_proof` -/

/-- **Core refinement of `MultiStark::verify_multi_stark_proof` at arbitrary sampler fuel `fuel`**:
any observed execution on `[a, b]` under `FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)`
and `SampleBound fuel calls` recovers concrete system bytes `kb` and claims bytes `cb` (each of
length `≤ 8 * callBound + 7 < 2 ^ 64`) hashing to `a` and `b`, accepted by `readSystem` and
`readClaimsLax` with empty remainders, and whenever `cb.size < 2 ^ 35`, produces a canonical proof
`pb : ByteArray` accepted by `verifyMultiStarkProofPureF fuel sd cd kb cb pb = 1`. -/
theorem verify_multi_stark_proof_refinesF {fuel : Nat} {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn recursionSource.world recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8 (Address.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
      (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
      (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
      (cb.size < 2 ^ 35 →
        ∃ pb : ByteArray,
          verifyMultiStarkProofPureF fuel sd cd
            (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1) := by
  obtain ⟨_, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, m1, m2, m3, m4, m5, m6, m7, m8, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    evRbs1, evH1, evP1, evSys, hldS, evRbs2, evH2, evP2, evCl, hldC, evBat,
    hsub1, hsub5, hsub8, hsub9⟩ := verify_multi_stark_proof_obs ob
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  -- 1. System bytes stream and BLAKE3 digest
  obtain ⟨e1, kl, hklLen, hstK⟩ := read_byte_stream_bounded evRbs1 (hfb.mono hsub1)
  have hkl64 : kl.length < 2 ^ 64 := lt_of_le_of_lt hklLen (by decide)
  obtain ⟨e2, hsdEq⟩ := Refine.Aggregation.pack_hash_spec hstK hkl64 evH1.erase evP1.erase
  let kb : ByteArray := ⟨kl.toArray⟩
  let sd : Digest32Words := packDigest (blake3HashBytes (ofBytes kl))
  have hkbSize : kb.size ≤ 8 * Refine.callBound + 7 := by rw [byteArray_of_list_size]; exact hklLen
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkbSize (by decide)
  have hsdA : digest8OfWords sd = a := digest8OfWords_of_digestWV_eq hsdEq
  have hkbDig : packDigest8 (Address.blake3Pure kb) = a := by
    rw [packDigest8_blake3Pure_eq kb hkb64, byteArray_of_list_toList]; exact hsdA
  -- 2. `SystemDeserialize::read_system` with empty remainder
  have hkbRep : RepBytes m3 (ofBytes kl) sbytes := ⟨kl, rfl, stream_mono e2 hstK⟩
  obtain ⟨e3, sysV', srest', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines evSys.erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  have hrbSnil : rbS = .nil := repBytes_nil_of_load_nil hrbS hldS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil hrbSnil
  -- 3. Claims bytes stream and BLAKE3 digest
  obtain ⟨e4, cl, hclLen, hstC⟩ := read_byte_stream_bounded evRbs2 (hfb.mono hsub5)
  have hcl64 : cl.length < 2 ^ 64 := lt_of_le_of_lt hclLen (by decide)
  obtain ⟨e5, hcdEq⟩ := Refine.Aggregation.pack_hash_spec hstC hcl64 evH2.erase evP2.erase
  let cb : ByteArray := ⟨cl.toArray⟩
  let cd : Digest32Words := packDigest (blake3HashBytes (ofBytes cl))
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by rw [byteArray_of_list_size]; exact hclLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hcdB : digest8OfWords cd = b := digest8OfWords_of_digestWV_eq hcdEq
  have hcbDig : packDigest8 (Address.blake3Pure cb) = b := by
    rw [packDigest8_blake3Pure_eq cb hcb64, byteArray_of_list_toList]; exact hcdB
  -- 4. `StarkVerifier::read_claims` (lax) with empty remainder
  have hcbRep : RepBytes m7 (ofBytes cl) cbytes := ⟨cl, rfl, stream_mono e5 hstC⟩
  obtain ⟨e6, hClLaxOk, claimsV', crest', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax evCl hcbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cl)).rest = .nil :=
    repBytes_nil_of_load_nil hrbC hldC
  -- 5. Thread `hSysRep` to `m8` and discharge `verify_batch_at` whenever `cb.size < 2 ^ 35`
  have e48 : Heap.Extends m4 m8 := (e4.trans e5).trans e6
  refine ⟨kb, cb, sd, cd, hkbSize, hcbSize,
    by rw [byteArray_of_list_toList], hkbDig, hsdA,
    by rw [byteArray_of_list_toList], hcbDig, hcdB,
    by rw [byteArray_of_list_toList]; exact hSysOk,
    by rw [byteArray_of_list_toList]; exact hClLaxOk,
    by rw [byteArray_of_list_toList]; exact hClLaxRest, ?_⟩
  intro hcb35
  have hcl35 : cl.length < 2 ^ 35 := by rwa [byteArray_of_list_size] at hcb35
  have hClEq : readClaims (ofBytes cl) = Refine.SysDes.readClaimsLax (ofBytes cl) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cl)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : RepU64ListList m8 (readClaims (ofBytes cl)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : ClaimsTotalOk (readClaims (ofBytes cl)).val (2 ^ 32) := by
    rw [hClEq]; exact claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcore⟩ := verify_batch_at_coreF (fuel := fuel) hSysOk hClOk
    (Refine.repSys_mono e48 hSysRep) hClRep hClTotal evBat
    (hfb.mono hsub9) (hsamp.mono fun c hc => hsub9 hc)
  refine ⟨pb, ?_⟩
  rw [byteArray_of_list_toList, byteArray_of_list_toList, verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨rfl, rfl, hcore⟩

/-! ## Unconditional `RecursionMirrorH2` closure -/

/-- **Unconditional lenient mirror statement of `MultiStark::verify_multi_stark_proof`**:
concrete system bytes `kb` and claims bytes `cb` (each `< 2 ^ 64`) hash via BLAKE3 to `a` and `b`,
decode canonically under `readSystem` and `readClaimsLax`, and whenever `cb.size < 2 ^ 35` have a
lenient fuel `fuel` and canonical proof `pb` accepted by `verifyMultiStarkProofPureF fuel`. -/
def RecursionEntryMirrorLenient (a b : Digest8) : Prop :=
  ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
    kb.size < 2 ^ 64 ∧ cb.size < 2 ^ 64 ∧
    packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
    packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    packDigest8 (Address.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
    (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).ok = 1 ∧
    (Refine.SysDes.readClaimsLax (ofBytes cb.data.toList)).rest = .nil ∧
    (cb.size < 2 ^ 35 →
      ∃ (fuel : Nat) (pb : ByteArray),
        verifyMultiStarkProofPureF fuel sd cd
          (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)

/-- **Unconditional closure of H-2 (`RecursionMirrorH2`) on `retainedNamesRec`**:
zero external hypotheses, zero open leaves. -/
theorem recursionMirrorH2_lenient :
    RecursionMirrorH2 (· ∈ retainedNamesRec) RecursionEntryMirrorLenient := by
  refine ⟨fun a b value heap calls ob hb => ?_⟩
  obtain ⟨kb, cb, sd, cd, hkb, hcb, hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, hacc⟩ :=
    verify_multi_stark_proof_refinesF ob hb (sampleBound_of_length calls)
  exact ⟨kb, cb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Lifting H-2 to any certified compilation passing `retainedOkB retainedNamesRec`**:
discharges `RecursionMirrorH2 cert.compiled.Retained RecursionEntryMirrorLenient` from the runnable
retention check `retainedOkB`. -/
theorem recursionMirrorH2_of_retainedOkB {id : String → Except String Nat}
    {cert : CompiledCertOf recursionSource recursionEntry id}
    (hret : retainedOkB retainedNamesRec cert = true) :
    RecursionMirrorH2 cert.compiled.Retained RecursionEntryMirrorLenient := by
  refine ⟨fun a b value heap calls ob hb => ?_⟩
  exact recursionMirrorH2_lenient.refines a b value heap calls ob
    (fun name hn j => hb name (retainedOkB_spec hret name hn) j)

/-- **Closed `OuterSourceHolds → RecursionEntryMirrorLenient`** with zero external `hMirror`
hypothesis (only the runnable check `retainedOkB retainedNamesRec L.cert = true`). -/
theorem outerSource_recursionEntry_lenient {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)]) :
    RecursionEntryMirrorLenient a b :=
  outerSource_mirror (recursionMirrorH2_of_retainedOkB hret) h hclaims

/-- **Known-claims dichotomy (256-bit BLAKE3 collision escape)**: when the verifier's known claims
bytes `cb₀` satisfy `cb₀.size < 2 ^ 35` and hash to `b`, `RecursionEntryMirrorLenient a b` gives
EITHER full lenient mirror acceptance `verifyMultiStarkProofPureF fuel sd cd kb cb₀ pb = 1` OR a
concrete 256-bit BLAKE3 collision with `cb₀`. -/
theorem knownClaims_of_lenient {a b : Digest8} (h : RecursionEntryMirrorLenient a b)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb64, -, -, hka, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ := h
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨fuel, pb, hp⟩ := hacc hcb₀
    exact .inl ⟨kb, pb, fuel, sd, cd, hkb64, hka, hsda, hcdb, hp⟩
  · refine .inr ⟨cb, heq, ?_⟩
    exact packDigest8_inj (address_blake3Pure_size cb) (address_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)

/-- **`OuterSourceHolds` with known claims `cb₀` (`cb₀.size < 2 ^ 35`)**: produces either full
lenient mirror acceptance on `cb₀` or a concrete 256-bit BLAKE3 collision with `cb₀`. -/
theorem outerSource_recursionEntry_knownClaims {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) :=
  knownClaims_of_lenient (outerSource_recursionEntry_lenient hret h hclaims) cb₀ hcb₀ hb₀

/-! ## Closed end-to-end outer soundness theorems (zero `hMirror` hypothesis!) -/

/-- The mirror statement of an outer preamble: every two digests `a, b` whose claim the preamble
carries satisfy `RecursionEntryMirrorLenient a b`. -/
def OuterMirrorLenientHolds (pre : BatchPreamble Goldilocks Digest) : Prop :=
  ∀ a b : Digest8,
    batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)] →
    RecursionEntryMirrorLenient a b

theorem outerMirrorLenientHolds_of_source {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) :
    OuterMirrorLenientHolds pre :=
  fun _ _ hc => outerSource_recursionEntry_lenient hret h hc

/-- **Closed transparent outer soundness (`ix verify` → `OuterMirrorLenientHolds`)**:
end-to-end probabilistic soundness from CertiFRI's compact single-proof verifier directly to
`RecursionEntryMirrorLenient` with **zero** external `hMirror` hypothesis. -/
theorem outerVerify_source_sound_closed {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {key : Key} {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec L.cert = true)
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.wireOk = true)
    (hroot : key.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T])
    (hkc : Pf.keyChecksOneShardImported pre (encodeKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries Pf.bounds.shards
    let NT := fixedRootQueries starkModel sys T
    let SQ := Pf.bounds.shards * shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterMirrorLenientHolds
                (compactSingleOf (keyWith key default).compactShape (output out.1.2).1
                  (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversary key sys T adv)
              fun p => (p.1, compactSingleOf (keyWith key default).compactShape (output p.2).1
                (output p.2).2)) [] ≤
            tightBound 1 NT N SQ Q W := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_source_sound hP hpre L hsys hck hw hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q W hQ hW output =>
    le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q W hQ hW output)⟩
  exact ⟨hE.1, fun hs => hE.2 (outerMirrorLenientHolds_of_source hret hs)⟩

/-- **Closed hiding outer soundness (`ix verify` → `OuterMirrorLenientHolds`, exact bound)**:
end-to-end probabilistic soundness from CertiFRI's compact hiding verifier directly to
`RecursionEntryMirrorLenient` with **zero** external `hMirror` hypothesis. -/
theorem outerVerify_zk_source_sound_closed {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec L.cert = true)
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    let SQ := shardQueriesPrunedSponge sys Pf.bounds.toBounds 32
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterMirrorLenientHolds
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            ((5 * ((NT + Q) + (NT + N)) + SQ : ℕ) : ℝ) * ((3 / 4 : ℝ) / 2 ^ 128) +
              3 * ((12 * ((NT + Q) + (NT + N)) + SQ + NT : ℕ) : ℝ) ^ 2 / 2 ^ 257 +
              hybridLoss 12 (NT + N) (NT + Q) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_source_sound hP hpre L hsys hck hw hrw hml hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q hQ output =>
    le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)⟩
  exact ⟨hE.1, fun hs => hE.2 (outerMirrorLenientHolds_of_source hret hs)⟩

/-- **Closed 123.7-bit hiding outer soundness (`ix verify` → `OuterMirrorLenientHolds`)**. -/
theorem outerVerify_zk_source_sound_bits_123_7_closed {profile : String} {Pf : Profile}
    {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec L.cert = true)
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterMirrorLenientHolds
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_source_sound_bits_123_7 hP hpre L hsys hck hw hrw hml hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q hQ output =>
    le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)⟩
  exact ⟨hE.1, fun hs => hE.2 (outerMirrorLenientHolds_of_source hret hs)⟩

/-- **Closed 123-bit integer-power hiding outer soundness (`ix verify` → `OuterMirrorLenientHolds`)**. -/
theorem outerVerify_zk_source_sound_bits_123_closed {profile : String} {Pf : Profile}
    {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {key : ZkKey} {sys : System Goldilocks Digest} {T : FixedKeygen.FixedTrace Goldilocks}
    (L : OuterLink recursionSource recursionEntry key.key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec L.cert = true)
    (hsys : key.toSystem = some sys) (hck : key.check = true) (hw : key.key.wireOk = true)
    (hrw : key.randomizerWidth < 65536) (hml : key.minLogDegree < 65536)
    (hroot : key.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sys T])
    (hkc : Pf.zkKeyChecksSingleImported pre (encodeZkKey key) T false true = true) :
    let N := ByteQueries.byteBatchQueries sys.fri.numQueries 1
    let NT := fixedRootQueriesZk starkModel sys T
    ∃ verifyM, ComputesByteVerifier (fixedSingleCheckZkOf Pf key sys T) (NT + N) verifyM ∧
      ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ vk, (adv vk).QueryBound Q) →
        ∀ output : A → ByteArray × ByteArray,
          prob (fun out l =>
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
                Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith key out.1.1))
                  (output out.1.2).1 (output out.1.2).2 = true) ∧
              ¬ OuterMirrorLenientHolds
                (compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                  (output out.1.2).1 (output out.1.2).2).preamble)
            (byteExperiment verifyM (keyedAdversaryZk key sys T adv)
              fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith key default).compactShape
                (output p.2).1 (output p.2).2)) [] ≤
            (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123 : ℝ) := by
  obtain ⟨verifyM, hcomp, hbound⟩ :=
    outerVerify_zk_source_sound_bits_123 hP hpre L hsys hck hw hrw hml hroot hkc
  refine ⟨verifyM, hcomp, fun A adv Q hQ output =>
    le_trans (prob_mono (fun out l hE => ?_) _ _) (hbound A adv Q hQ output)⟩
  exact ⟨hE.1, fun hs => hE.2 (outerMirrorLenientHolds_of_source hret hs)⟩

/-! ## Strict fuel-64 specialization (`Refine.Outer.RecursionEntryMirror` / `RecursionEntryH2`) -/

/-- **Strict fuel-64 mirror refinement (`RecursionEntryMirror`) with known claims `cb₀`**:
under `SampleBound 64 calls` and known verifier claims `cb₀` (`cb₀.size < 2 ^ 35`), every observed
execution of `MultiStark::verify_multi_stark_proof [a, b]` yields EITHER `RecursionEntryMirror a b`
(`verifyMultiStarkProofPure = 1`) OR a concrete 256-bit BLAKE3 collision with `cb₀`. -/
theorem verify_multi_stark_proof_strict64 {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn recursionSource.world recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    RecursionEntryMirror a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb, hcb, -, -, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ :=
    verify_multi_stark_proof_refinesF ob hb h64
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hp⟩ := hacc hcb₀
    rw [verifyMultiStarkProofPureF_64] at hp
    exact .inl ⟨kb, cb, pb, sd, cd, lt_of_le_of_lt hkb (by decide),
      lt_of_lt_of_le hcb₀ (by decide), hsda, hcdb, hp⟩
  · exact .inr ⟨cb, heq,
      packDigest8_inj (address_blake3Pure_size cb) (address_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)⟩

/-- **Strict `RecursionEntryH2` inhabitant** whenever every execution respects the strict fuel-64
sampler cap and claims streams below `2 ^ 35` bytes (the exact domain of
`RecursionEntryPure.verifyMultiStarkProofPure`). -/
theorem recursionEntryH2_of_strict64
    (hStrict : ∀ (a b : Digest8) (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
      ObsFn recursionSource.world recursionEntry
        [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls →
      FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39) →
      SampleBound 64 calls ∧
        (∀ cb : ByteArray, packDigest8 (Address.blake3Pure cb) = b → cb.size < 2 ^ 35)) :
    RecursionEntryH2 (· ∈ retainedNamesRec) := by
  refine ⟨fun a b value heap calls ob hb => ?_⟩
  obtain ⟨h64, hsz⟩ := hStrict a b value heap calls ob hb
  obtain ⟨kb, cb, sd, cd, hkb, hcb, -, -, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ :=
    verify_multi_stark_proof_refinesF ob hb h64
  obtain ⟨pb, hp⟩ := hacc (hsz cb hcbB)
  rw [verifyMultiStarkProofPureF_64] at hp
  exact ⟨kb, cb, pb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsda, hcdb, hp⟩

/-! ## Axiom guards -/

/-- info: 'Refine.Outer.verify_multi_stark_proof_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_refinesF

/-- info: 'Refine.Outer.recursionMirrorH2_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionMirrorH2_lenient

/-- info: 'Refine.Outer.outerSource_recursionEntry_knownClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSource_recursionEntry_knownClaims

/-- info: 'Refine.Outer.outerVerify_source_sound_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_source_sound_closed

/-- info: 'Refine.Outer.outerVerify_zk_source_sound_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_closed

/-- info: 'Refine.Outer.outerVerify_zk_source_sound_bits_123_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_bits_123_closed

/-- info: 'Refine.Outer.verify_multi_stark_proof_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_strict64

end Refine.Outer
