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
     with `packDigest8V05 (AddressV05.blake3Pure kb) = a` and `packDigest8V05 (AddressV05.blake3Pure cb) = b`;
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
  **or** a concrete 256-bit BLAKE3 collision `cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀`.
* `outerVerify_source_sound_closed`, `outerVerify_zk_source_sound_closed`,
  `outerVerify_zk_source_sound_bits_123_7_closed`, `outerVerify_zk_source_sound_bits_123_closed`:
  end-to-end transparent and hiding outer soundness theorems directly to `OuterMirrorLenientHolds`
  with **zero** external `hMirror : RecursionMirrorH2` hypothesis.
* `verify_multi_stark_proof_strict64` & `outerSource_recursionEntry_strict64_knownClaims`: strict
  fuel-64 specialization into `Refine.Outer.RecursionEntryMirror` (`verifyMultiStarkProofPure = 1`)
  with a concrete 256-bit BLAKE3 collision dichotomy for known verifier claims `cb₀`
  (`cb₀.size < 2 ^ 35`).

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
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open StarkWire CompressWrapPure RecursionEntryPure WireBridge Refine.Lenient
open Refine.StarkVerifier
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStarkRefinement (packDigest8V05 packDigest8V05_inj addressV05_blake3Pure_size)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3.Wire
open MultiStark (F)
open MultiStarkSource.Aggregate.Sample (stream_mono)

/-! ## Lenient recursion entry mirror

Reuses the canonical `Refine.Lenient.verifyMultiStarkProofWithFloorF` and
`Refine.Lenient.verifyMultiStarkProofPureF` definitions from `Refine.Lenient.Mirror` (avoiding
duplicate definitions). -/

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
    (h : IxVM.Refinement.digest8Value a = Refine.Aggregation.digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digest8Value, Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ,
    List.ofFn_zero, Value.tuple.injEq, List.cons.injEq, Value.field.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  funext i
  fin_cases i
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h0.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h1.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h2.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h3.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h4.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h5.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h6.symm
  · simpa [digest8OfWords, CompressWrapSpec.digest32WordsToList] using h7.symm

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

/-! ## Entry inversion for `MultiStark::verify_multi_stark_proof` -/

attribute [local irreducible] IsRecCallee

private theorem str_ne_of_head_byte {a b : String}
    (h : a.toByteArray.data.toList.head? ≠ b.toByteArray.data.toList.head?) : a ≠ b :=
  fun e => h (congrArg (fun s => s.toByteArray.data.toList.head?) e)

private theorem isRec_read_byte_stream : IsRecCallee "StarkIO::read_byte_stream" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_blake3_hash : IsRecCallee "Blake3::hash" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_blake3_pack : IsRecCallee "Blake3::pack_digest" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_read_system : IsRecCallee "SystemDeserialize::read_system" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_read_claims : IsRecCallee "StarkVerifier::read_claims" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

private theorem isRec_verify_batch_at : IsRecCallee "StarkVerifier::verify_batch_at" :=
  isRecCallee_plain (str_ne_of_head_byte (by decide +kernel)) (by decide +kernel)

set_option maxHeartbeats 2000000 in
/-- **Inversion of `MultiStark::verify_multi_stark_proof`**: unpacks the straight-line entry body
and transfers every sub-call into `MultiStarkSource.Aggregate.W` while preserving all sub-traces
inside `cs`. -/
theorem verify_multi_stark_proof_obs {sdV cdV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn MultiStarkSource.Recursion.W "MultiStark::verify_multi_stark_proof"
      [sdV, cdV] h r h' cs) :
    r = .tuple [] ∧
    ∃ (idx len sidx slen cidx clen : F)
      (sbytes dh1 sysV srest cbytes dh2 claimsV crest : SourceValue F)
      (m1 m2 m3 m4 m5 m6 m7 m8 : Heap F)
      (cs1 cs2 cs3 cs4 cs5 cs6 cs7 cs8 cs9 : List (Call F)),
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 1, .field sidx, .field slen] h sbytes m1 cs1 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [sbytes] m1 dh1 m2 cs2 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh1] m2 sdV m3 cs3 ∧
      ObsFn MultiStarkSource.Aggregate.W "SystemDeserialize::read_system"
        [sbytes] m3 (.tuple [sysV, srest]) m4 cs4 ∧
      loadValue m4 srest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkIO::read_byte_stream"
        [.field 2, .field cidx, .field clen] m4 cbytes m5 cs5 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::hash" [cbytes] m5 dh2 m6 cs6 ∧
      ObsFn MultiStarkSource.Aggregate.W "Blake3::pack_digest" [dh2] m6 cdV m7 cs7 ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkVerifier::read_claims"
        [cbytes] m7 (.tuple [claimsV, crest]) m8 cs8 ∧
      loadValue m8 crest = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" []) ∧
      ObsFn MultiStarkSource.Aggregate.W "StarkVerifier::verify_batch_at"
        [sysV, .field idx, .field len, claimsV] m8 (.field 1) h' cs9 ∧
      cs1 ⊆ cs ∧ cs5 ⊆ cs ∧ cs8 ⊆ cs ∧ cs9 ⊆ cs := by
  have body := ob.function_inv verify_multi_stark_proof_lookup verify_multi_stark_proof_noControl
  simp only [MultiStarkSource.Recursion.Entry.verify_multi_stark_proof] at body
  -- 1. let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
  obtain ⟨v1, m0a, bs1, c1a, c1b, d1h, mt1, d2, hc1⟩ := body.letValue_inv
  obtain ⟨_, c1val, d1k, ht1, rfl⟩ := d1h.hint_inv
  obtain ⟨_, a1k, rfl⟩ := d1k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d1k0, a1k1, rfl⟩ := a1k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d1k1, a1k2, rfl⟩ := a1k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1k2.nil_inv
  obtain ⟨idx, len, hc1v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht1)
  rw [hc1v] at mt1
  obtain ⟨vs1, hvs1, hlen1, ml1⟩ := matchPattern_tuple_inv mt1
  rcases vs1 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs1
  obtain ⟨rfl, rfl⟩ := hvs1
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml1
  subst ml1
  -- 2. let (sidx, slen) = hint::<(Field, Field)>("stark.io.info", (1, 0));
  obtain ⟨v2, m0b, bs2, c2a, c2b, d2h, mt2, d3, hc2⟩ := d2.letValue_inv
  obtain ⟨_, c2val, d2k, ht2, rfl⟩ := d2h.hint_inv
  obtain ⟨_, a2k, rfl⟩ := d2k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d2k0, a2k1, rfl⟩ := a2k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d2k1, a2k2, rfl⟩ := a2k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d2k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a2k2.nil_inv
  obtain ⟨sidx, slen, hc2v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht2)
  rw [hc2v] at mt2
  obtain ⟨vs2, hvs2, hlen2, ml2⟩ := matchPattern_tuple_inv mt2
  rcases vs2 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen2
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs2
  obtain ⟨rfl, rfl⟩ := hvs2
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml2
  subst ml2
  -- 3. let sbytes = StarkIO::read_byte_stream(1, sidx, slen);
  obtain ⟨sbytes, m1, bs3, c3a, c3b, d3c, mt3, d4, hc3⟩ := d3.letValue_inv
  obtain ⟨_, m1a, c3aa, cs1, a3c, evRbs1, hc3a⟩ := d3c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d3a0, a3a1, rfl⟩ := a3c.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d3a0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d3a1, a3a2, rfl⟩ := a3a1.cons_inv
  obtain ⟨l3a1, rfl, rfl⟩ := d3a1.var_inv; simp at l3a1; subst l3a1
  obtain ⟨_, _, _, _, _, rfl, d3a2, a3a3, rfl⟩ := a3a2.cons_inv
  obtain ⟨l3a2, rfl, rfl⟩ := d3a2.var_inv; simp at l3a2; subst l3a2
  obtain ⟨rfl, rfl, rfl⟩ := a3a3.nil_inv
  rw [instanceName_plain_some] at evRbs1
  have hmt3 := matchPattern_bind_inv mt3; subst hmt3
  -- 4. assert_eq!(Blake3::pack_digest(Blake3::hash(sbytes)), system_digest);
  obtain ⟨_, m3, bs4, c4a, c4b, d4b, mt4, d5, hc4⟩ := d4.letValue_inv
  obtain ⟨_, a4b, ap4⟩ := d4b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d4p, a4b1, hc4a⟩ := a4b.cons_inv
  obtain ⟨_, m2, c4pa, cs3, a4p, evPack1, hc4p⟩ := d4p.call_inv
  obtain ⟨dh1, _, _, _, _, rfl, d4h, a4p1, hc4pa⟩ := a4p.cons_inv
  obtain ⟨_, m1b, c4ha, cs2, a4h, evHash1, hc4h⟩ := d4h.call_inv
  obtain ⟨_, _, _, _, _, rfl, d4ha, a4h1, rfl⟩ := a4h.cons_inv
  obtain ⟨l4ha, rfl, rfl⟩ := d4ha.var_inv; simp at l4ha; subst l4ha
  obtain ⟨rfl, rfl, rfl⟩ := a4h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a4p1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d4sd, a4b2, rfl⟩ := a4b1.cons_inv
  obtain ⟨l4sd, rfl, rfl⟩ := d4sd.var_inv; simp at l4sd; subst l4sd
  obtain ⟨rfl, rfl, rfl⟩ := a4b2.nil_inv
  obtain ⟨hpd1, rfl⟩ := Builtin.assertEq_inv ap4
  subst hpd1
  rw [instanceName_plain_some] at evHash1 evPack1
  have hmt4 := matchPattern_wildcard_inv mt4; subst hmt4
  -- 5. let (sys, srest) = SystemDeserialize::read_system(sbytes);
  obtain ⟨v5, m4, bs5, c5a, c5b, d5c, mt5, d6, hc5⟩ := d5.letValue_inv
  obtain ⟨_, m3a, c5aa, cs4, a5c, evSys, hc5a⟩ := d5c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d5a0, a5a1, rfl⟩ := a5c.cons_inv
  obtain ⟨l5a0, rfl, rfl⟩ := d5a0.var_inv; simp at l5a0; subst l5a0
  obtain ⟨rfl, rfl, rfl⟩ := a5a1.nil_inv
  rw [instanceName_plain_some] at evSys
  obtain ⟨vs5, hv5, hlen5, ml5⟩ := matchPattern_tuple_inv mt5
  rcases vs5 with _ | ⟨sysV, _ | ⟨srest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen5
  subst hv5
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml5
  subst ml5
  -- 6. let Lists::Node::Nil = (*(srest));
  obtain ⟨v6, m4a, bs6, c6a, c6b, d6l, mt6, d7, hc6⟩ := d6.letValue_inv
  obtain ⟨_, d6v, hldS⟩ := d6l.load_inv
  obtain ⟨l6v, rfl, rfl⟩ := d6v.var_inv; simp at l6v; subst l6v
  obtain ⟨vs6, hv6, hlen6, ml6⟩ := matchPattern_construct_inv mt6
  rcases vs6 with _ | ⟨_, _⟩ <;> simp at hlen6
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hv6
  subst hv6
  simp [matchListWith, pure, Except.pure] at ml6
  subst ml6
  -- 7. let (cidx, clen) = hint::<(Field, Field)>("stark.io.info", (2, 0));
  obtain ⟨v7, m4b, bs7, c7a, c7b, d7h, mt7, d8, hc7⟩ := d7.letValue_inv
  obtain ⟨_, c7val, d7k, ht7, rfl⟩ := d7h.hint_inv
  obtain ⟨_, a7k, rfl⟩ := d7k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d7k0, a7k1, rfl⟩ := a7k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d7k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d7k1, a7k2, rfl⟩ := a7k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d7k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a7k2.nil_inv
  obtain ⟨cidx, clen, hc7v⟩ := hint_pair_fields (w := MultiStarkSource.Recursion.source)
    (by simpa [Generic.Ty.subst, Generic.Ty.toCore] using ht7)
  rw [hc7v] at mt7
  obtain ⟨vs7, hvs7, hlen7, ml7⟩ := matchPattern_tuple_inv mt7
  rcases vs7 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen7
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvs7
  obtain ⟨rfl, rfl⟩ := hvs7
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml7
  subst ml7
  -- 8. let cbytes = StarkIO::read_byte_stream(2, cidx, clen);
  obtain ⟨cbytes, m5, bs8, c8a, c8b, d8c, mt8, d9, hc8⟩ := d8.letValue_inv
  obtain ⟨_, m5a, c8aa, cs5, a8c, evRbs2, hc8a⟩ := d8c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d8a0, a8a1, rfl⟩ := a8c.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d8a0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d8a1, a8a2, rfl⟩ := a8a1.cons_inv
  obtain ⟨l8a1, rfl, rfl⟩ := d8a1.var_inv; simp at l8a1; subst l8a1
  obtain ⟨_, _, _, _, _, rfl, d8a2, a8a3, rfl⟩ := a8a2.cons_inv
  obtain ⟨l8a2, rfl, rfl⟩ := d8a2.var_inv; simp at l8a2; subst l8a2
  obtain ⟨rfl, rfl, rfl⟩ := a8a3.nil_inv
  rw [instanceName_plain_some] at evRbs2
  have hmt8 := matchPattern_bind_inv mt8; subst hmt8
  -- 9. assert_eq!(Blake3::pack_digest(Blake3::hash(cbytes)), claims_digest);
  obtain ⟨_, m7, bs9, c9a, c9b, d9b, mt9, d10, hc9⟩ := d9.letValue_inv
  obtain ⟨_, a9b, ap9⟩ := d9b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d9p, a9b1, hc9a⟩ := a9b.cons_inv
  obtain ⟨_, m6, c9pa, cs7, a9p, evPack2, hc9p⟩ := d9p.call_inv
  obtain ⟨dh2, _, _, _, _, rfl, d9h, a9p1, hc9pa⟩ := a9p.cons_inv
  obtain ⟨_, m5b, c9ha, cs6, a9h, evHash2, hc9h⟩ := d9h.call_inv
  obtain ⟨_, _, _, _, _, rfl, d9ha, a9h1, rfl⟩ := a9h.cons_inv
  obtain ⟨l9ha, rfl, rfl⟩ := d9ha.var_inv; simp at l9ha; subst l9ha
  obtain ⟨rfl, rfl, rfl⟩ := a9h1.nil_inv
  obtain ⟨rfl, rfl, rfl⟩ := a9p1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d9cd, a9b2, rfl⟩ := a9b1.cons_inv
  obtain ⟨l9cd, rfl, rfl⟩ := d9cd.var_inv; simp at l9cd; subst l9cd
  obtain ⟨rfl, rfl, rfl⟩ := a9b2.nil_inv
  obtain ⟨hpd2, rfl⟩ := Builtin.assertEq_inv ap9
  subst hpd2
  rw [instanceName_plain_some] at evHash2 evPack2
  have hmt9 := matchPattern_wildcard_inv mt9; subst hmt9
  -- 10. let (claims, crest) = StarkVerifier::read_claims(cbytes);
  obtain ⟨v10, m8, bs10, c10a, c10b, d10c, mt10, d11, hc10⟩ := d10.letValue_inv
  obtain ⟨_, m7a, c10aa, cs8, a10c, evCl, hc10a⟩ := d10c.call_inv
  obtain ⟨_, _, _, _, _, rfl, d10a0, a10a1, rfl⟩ := a10c.cons_inv
  obtain ⟨l10a0, rfl, rfl⟩ := d10a0.var_inv; simp at l10a0; subst l10a0
  obtain ⟨rfl, rfl, rfl⟩ := a10a1.nil_inv
  rw [instanceName_plain_some] at evCl
  obtain ⟨vs10, hv10, hlen10, ml10⟩ := matchPattern_tuple_inv mt10
  rcases vs10 with _ | ⟨claimsV, _ | ⟨crest, _ | ⟨_, _⟩⟩⟩ <;> simp at hlen10
  subst hv10
  simp [matchListWith, matchPattern_bind, bind, Except.bind, pure, Except.pure] at ml10
  subst ml10
  -- 11. let Lists::Node::Nil = (*(crest));
  obtain ⟨v11, m8a, bs11, c11a, c11b, d11l, mt11, d12, hc11⟩ := d11.letValue_inv
  obtain ⟨_, d11v, hldC⟩ := d11l.load_inv
  obtain ⟨l11v, rfl, rfl⟩ := d11v.var_inv; simp at l11v; subst l11v
  obtain ⟨vs11, hv11, hlen11, ml11⟩ := matchPattern_construct_inv mt11
  rcases vs11 with _ | ⟨_, _⟩ <;> simp at hlen11
  rw [constructorName_named, MultiStarkSource.Aggregate.Leaf.node_instance] at hv11
  subst hv11
  simp [matchListWith, pure, Except.pure] at ml11
  subst ml11
  -- 12. assert_eq!(StarkVerifier::verify_batch_at(sys, idx, len, claims), 1); ()
  obtain ⟨_, m9, bs12, c12a, c12b, d12b, mt12, d13, hc12⟩ := d12.letValue_inv
  obtain ⟨_, a12b, ap12⟩ := d12b.builtin_inv
  obtain ⟨_, _, _, _, _, rfl, d12v, a12b1, hc12a⟩ := a12b.cons_inv
  obtain ⟨_, m8b, c12va, cs9, a12v, evBat, hc12v⟩ := d12v.call_inv
  obtain ⟨_, _, _, _, _, rfl, d12v0, a12v1, rfl⟩ := a12v.cons_inv
  obtain ⟨l12v0, rfl, rfl⟩ := d12v0.var_inv; simp at l12v0; subst l12v0
  obtain ⟨_, _, _, _, _, rfl, d12v1, a12v2, rfl⟩ := a12v1.cons_inv
  obtain ⟨l12v1, rfl, rfl⟩ := d12v1.var_inv; simp at l12v1; subst l12v1
  obtain ⟨_, _, _, _, _, rfl, d12v2, a12v3, rfl⟩ := a12v2.cons_inv
  obtain ⟨l12v2, rfl, rfl⟩ := d12v2.var_inv; simp at l12v2; subst l12v2
  obtain ⟨_, _, _, _, _, rfl, d12v3, a12v4, rfl⟩ := a12v3.cons_inv
  obtain ⟨l12v3, rfl, rfl⟩ := d12v3.var_inv; simp at l12v3; subst l12v3
  obtain ⟨rfl, rfl, rfl⟩ := a12v4.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d12lit, a12b2, rfl⟩ := a12b1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d12lit.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a12b2.nil_inv
  obtain ⟨hbat1, rfl⟩ := Builtin.assertEq_inv ap12
  subst hbat1
  rw [instanceName_plain_some] at evBat
  have hmt12 := matchPattern_wildcard_inv mt12; subst hmt12
  -- 13. final `()`
  obtain ⟨_, a13, rfl⟩ := d13.tuple_inv
  obtain ⟨rfl, rfl, rfl⟩ := a13.nil_inv
  -- Transfer every sub-call to `MultiStarkSource.Aggregate.W`!
  have tRbs1 := rec_to_aggr_obs evRbs1 isRec_read_byte_stream
  have tHash1 := rec_to_aggr_obs evHash1 isRec_blake3_hash
  have tPack1 := rec_to_aggr_obs evPack1 isRec_blake3_pack
  have tSys := rec_to_aggr_obs evSys isRec_read_system
  have tRbs2 := rec_to_aggr_obs evRbs2 isRec_read_byte_stream
  have tHash2 := rec_to_aggr_obs evHash2 isRec_blake3_hash
  have tPack2 := rec_to_aggr_obs evPack2 isRec_blake3_pack
  have tCl := rec_to_aggr_obs evCl isRec_read_claims
  have tBat := rec_to_aggr_obs evBat isRec_verify_batch_at
  refine ⟨rfl, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, _, _, _, _, _, _, _, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    tRbs1, tHash1, tPack1, tSys, hldS, tRbs2, tHash2, tPack2, tCl, hldC, tBat,
    ?_, ?_, ?_, ?_⟩
  · intro c hc; rw [hc1, hc2, hc3, hc3a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc8a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc10a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc12a, hc12v]
    simp [hc]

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
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (hsamp : SampleBound fuel calls) :
    ∃ (kb cb : ByteArray) (sd cd : Digest32Words),
      kb.size ≤ 8 * Refine.callBound + 7 ∧ cb.size ≤ 8 * Refine.callBound + 7 ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
      packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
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
  have hkbDig : packDigest8V05 (AddressV05.blake3Pure kb) = a := by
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
  have hcbDig : packDigest8V05 (AddressV05.blake3Pure cb) = b := by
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
  unfold verifyMultiStarkProofPureF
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
    packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
    packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd ∧
    packDigest8V05 (AddressV05.blake3Pure cb) = b ∧ digest8OfWords cd = b ∧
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
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb64, -, -, hka, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ := h
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨fuel, pb, hp⟩ := hacc hcb₀
    exact .inl ⟨kb, pb, fuel, sd, cd, hkb64, hka, hsda, hcdb, hp⟩
  · refine .inr ⟨cb, heq, ?_⟩
    exact packDigest8V05_inj (addressV05_blake3Pure_size cb) (addressV05_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)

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
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8V05 (AddressV05.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) :=
  knownClaims_of_lenient (outerSource_recursionEntry_lenient hret h hclaims) cb₀ hcb₀ hb₀

/-! ## Closed end-to-end outer soundness theorems (zero `hMirror` hypothesis!) -/

section OuterSound

open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Encoding ByteOracle ByteLink ByteLinkHybrid ByteLinkSoundness GoldilocksExt3
open IdealCoords TranscriptSim ByteFaithful ChainCoupling UnpinnedWalkSingle ByteLinkPinnedFixed
  ByteLinkUnpinnedFixed VerifyBytesPinnedKeyed VerifyBytesUnpinnedMultiKeyed
  VerifyBytesPinnedNoFixed VerifyBytesUnpinnedBase VerifyBytesCompactSingle TightBound
open VerifyBytesZkSingleSound VerifyBytesZkSingleImported VerifyBytesZkSingleKeyed
  VerifyBytesZkKeyed CompactZkTransfer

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

end OuterSound

/-! ## Strict fuel-64 specialization (`Refine.Outer.RecursionEntryMirror` / `RecursionEntryH2`) -/

/-- **Strict fuel-64 mirror refinement (`RecursionEntryMirror`) with known claims `cb₀`**:
under `SampleBound 64 calls` and known verifier claims `cb₀` (`cb₀.size < 2 ^ 35`), every observed
execution of `MultiStark::verify_multi_stark_proof [a, b]` yields EITHER `RecursionEntryMirror a b`
(`verifyMultiStarkProofPure = 1`) OR a concrete 256-bit BLAKE3 collision with `cb₀`. -/
theorem verify_multi_stark_proof_strict64 {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn recursionSource.world recursionEntry
      [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b) :
    RecursionEntryMirror a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb, hcb, -, -, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ :=
    verify_multi_stark_proof_refinesF ob hb h64
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hp⟩ := hacc hcb₀
    rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hp
    exact .inl ⟨kb, cb, pb, sd, cd, lt_of_le_of_lt hkb (by decide),
      lt_of_lt_of_le hcb₀ (by decide), hsda, hcdb, hp⟩
  · exact .inr ⟨cb, heq,
      packDigest8V05_inj (addressV05_blake3Pure_size cb) (addressV05_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)⟩

/-- **Known-claims strict fuel-64 `OuterSourceHolds` corollary**: replaces any uninstantiable
universal preimage-size assumption with an explicit verifier-side claims byte array `cb₀`
(`cb₀.size < 2 ^ 35`, `packDigest8V05 (AddressV05.blake3Pure cb₀) = b`) and `SampleBound 64` on the
derived calls, yielding EITHER strict `RecursionEntryMirror a b` (`verifyMultiStarkProofPure = 1`)
OR a concrete 256-bit BLAKE3 collision with `cb₀`. -/
theorem outerSource_recursionEntry_strict64_knownClaims {key : Key} {sys : System Goldilocks Digest}
    {T : FixedKeygen.FixedTrace Goldilocks}
    {L : OuterLink recursionSource recursionEntry key sys T recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : BatchPreamble Goldilocks Digest} (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : batchClaimsFp pre =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8V05 (AddressV05.blake3Pure cb₀) = b)
    (h64 : ∀ (value : SourceValue Fp) (heap : Heap Fp) (calls : List (Call Fp)),
      ObsFn recursionSource.world recursionEntry
        [IxVM.Refinement.digest8Value a, IxVM.Refinement.digest8Value b] [] value heap calls →
      FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39) →
      SampleBound 64 calls) :
    RecursionEntryMirror a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀) := by
  have hM : RecursionMirrorH2 L.cert.compiled.Retained (fun a' b' =>
      (a' = a ∧ b' = b) →
      RecursionEntryMirror a' b' ∨
        (∃ cb : ByteArray, cb ≠ cb₀ ∧ AddressV05.blake3Pure cb = AddressV05.blake3Pure cb₀)) := by
    refine ⟨fun a' b' value heap calls ob hb hab => ?_⟩
    rcases hab with ⟨rfl, rfl⟩
    have hbRec : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39) :=
      fun name hn j => hb name (retainedOkB_spec hret name hn) j
    exact verify_multi_stark_proof_strict64 ob hbRec (h64 value heap calls ob hbRec) cb₀ hcb₀ hb₀
  exact outerSource_mirror hM h hclaims ⟨rfl, rfl⟩

/-! ## Axiom guards -/

/-- info: 'Refine.Outer.verify_multi_stark_proof_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_obs

/-- info: 'Refine.Outer.verify_multi_stark_proof_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_refinesF

/-- info: 'Refine.Outer.recursionMirrorH2_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionMirrorH2_lenient

/-- info: 'Refine.Outer.recursionMirrorH2_of_retainedOkB' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms recursionMirrorH2_of_retainedOkB

/-- info: 'Refine.Outer.outerSource_recursionEntry_knownClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSource_recursionEntry_knownClaims

/-- info: 'Refine.Outer.outerVerify_source_sound_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_source_sound_closed

/-- info: 'Refine.Outer.outerVerify_zk_source_sound_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_closed

/-- info: 'Refine.Outer.outerVerify_zk_source_sound_bits_123_7_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_bits_123_7_closed

/-- info: 'Refine.Outer.outerVerify_zk_source_sound_bits_123_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerVerify_zk_source_sound_bits_123_closed

/-- info: 'Refine.Outer.verify_multi_stark_proof_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_strict64

/-- info: 'Refine.Outer.outerSource_recursionEntry_strict64_knownClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSource_recursionEntry_strict64_knownClaims

end Refine.Outer
