import IxCCAiur.Compression.Refine.Outer.StarkShrinkNarrowProgram
import IxCCAiur.Compression.Refine.Outer.EntryH2
import IxCCAiur.Compression.Refine.Pcs.VerifyLenient
import IxCCAiur.Compression.Refine.StarkVerifier.VerifyShard
import IxCCAiur.Compression.Refine.StarkVerifier.BatchAssembly
import IxCCAiur.Compression.Refine.StarkVerifier.BoundsRows
import IxCCAiur.Compression.WireBridge.FriFold

/-! # End-to-end refinement of `MultiStark.StarkShrinkNarrow.recursionProgram` (`Refine.Outer`)

Refines `MultiStark.StarkShrinkNarrow.recursionProgram` (`Refine.Outer.NarrowRec.source` /
`NarrowRec.W`) directly against `Refine.Lenient.verifyMultiStarkProofPureF` and
`Refine.Outer.RecursionEntryMirrorLenient` (and strict fuel-64 `RecursionEntryMirror`), closing
Gap 3 of the constructive `OuterTiling2{Single,Mixed}MirrorBridge`:

1. **`PcsMultiArity` multi-arity PCS refinement (`pcs_fri_verify_narrow_refinesF`)**:
   - Handles both `la = 1` inner-preset AND multi-arity `la ∈ {1, 2, 3}`, `log_final_poly_len ≤ 8`
     outer hops (`fri_fold2_list`, `fri_fold4_list`, `fri_fold8`, `insert_at`, `flatten_ext_list`,
     `eval_final_poly`, `extract_log_arities`, `obs_log_arities`, `rollin`, `verify_query`,
     `verify_one_query`, `query_loop`, `verify_commit_multi`, `pcs_fri_verify`).
   - Proves iterated binary folds `fri_fold4_list` and `fri_fold8` coincide identically with
     `CompressWrapPure.friFold4` and `CompressWrapPure.friFold8` via `WireBridge.FriFold`.
   - Discharges `LeafNative` internally from `queryLoop` acceptance and `SampleBound fuel cs`.
2. **`StarkVerifierOuterHop` refinement (`verify_shard_narrow_refinesF`, `verify_shards_narrow_refinesF`,
   `verify_batch_narrow_refinesF`, `verify_batch_at_narrow_refinesF`, `verify_batch_at_narrow_coreF`)**:
   - Unpacks the inner/outer multi-arity preset gate `is_inner + is_outer = 1` alongside
     `CompressWrapPure.checkSecurityFloor` and refines directly against
     `Refine.Lenient.verifyShardWithFloorF fuel 1` and `verifyBatchBytesCoreF fuel 1`.
3. **Top-level entry refinement (`verify_multi_stark_proof_narrow_obs`,
   `verify_multi_stark_proof_narrow_refinesF`, `verify_multi_stark_proof_narrow_lenient`,
   `verify_multi_stark_proof_narrow_prepared_lenient`, `verify_multi_stark_proof_narrow_strict64`)**:
   - Exact counterparts of `Refine.Outer.EntryH2` for `MultiStark.StarkShrinkNarrow.recursionProgram`,
     bridging the `Blake3Narrow` delta via `narrow_blake3_hash_to_aggr`.

Strict proof hygiene: ONLY `[propext, Classical.choice, Quot.sound]`, zero `sorry`/`admit`/
`native_decide`/`bv_decide`, zero warnings. -/

set_option autoImplicit false
set_option maxRecDepth 100000

namespace Refine.Outer

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library.List
open StarkWire CompressWrapPure RecursionEntryPure WireBridge Refine.Lenient
open Refine.Pcs
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement (packDigest8 packDigest8_inj address_blake3Pure_size)
open CertiFri.P3 (Goldilocks GoldilocksExt3)
open MultiStark (F)
open MultiStarkSource.Aggregate.Sample (stream_mono)

/-! ## Section 1: Fast transfer helpers `NarrowRec.W → MultiStarkSource.Aggregate.W` -/

private theorem transfer_aggr {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFn NarrowRec.W name args h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W name args h r h' cs :=
  narrow_to_aggr_obs ob (isNarrowShared_of_contains name hne hh)

private theorem transfer_aggr_gen {name : String} {targs : List Generic.Ty} {sym : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hsym : (Instance.mk name targs).symbol = sym := by decide +kernel)
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFn NarrowRec.W sym args h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W (Instance.mk name targs).symbol args h r h' cs := by
  subst hsym
  exact narrow_to_aggr_obs ob (isNarrowShared_generic name targs hne hh)

private theorem transfer_aggr_sym {name : String} {targs : List Generic.Ty} {sym1 sym2 : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (hs1 : (Instance.mk name targs).symbol = sym1 := by decide +kernel)
    (hs2 : (Instance.mk name targs).symbol = sym2 := by decide +kernel)
    (hne : NarrowRecElab.narrowExcluded.contains name = false := by decide +kernel)
    (hh : name.toByteArray.data.toList.head? ≠ some 36 := by decide +kernel)
    (ob : ObsFn NarrowRec.W sym1 args h r h' cs) :
    ObsFn MultiStarkSource.Aggregate.W sym2 args h r h' cs := by
  subst hs1 hs2
  exact narrow_to_aggr_obs ob (isNarrowShared_generic name targs hne hh)

/-! ## Section 2: Pure multi-arity FRI math & bit-length invariants -/

private theorem extGlOf_surj {e : ExtGl} (he : ExtOk e) :
    ∃ a : GoldilocksExt3, WireBridge.extGlOf a = e := by
  let a : GoldilocksExt3 :=
    ⟨Goldilocks.ofUInt64 (UInt64.ofNat e.c0),
     Goldilocks.ofUInt64 (UInt64.ofNat e.c1),
     Goldilocks.ofUInt64 (UInt64.ofNat e.c2)⟩
  refine ⟨a, (WireBridge.eq_extGlOf_of_toFp3 ⟨he.1, he.2.1, he.2.2⟩ ?_).symm⟩
  have hp : Refine.p < 2 ^ 64 := by decide
  have h0 : (UInt64.ofNat e.c0).toNat = e.c0 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (lt_trans he.1 hp)
  have h1 : (UInt64.ofNat e.c1).toNat = e.c1 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (lt_trans he.2.1 hp)
  have h2 : (UInt64.ofNat e.c2).toNat = e.c2 := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (lt_trans he.2.2 hp)
  ext <;> simp [a, WireBridge.toF3, GoldilocksExt3.toModel, Goldilocks.toZMod_ofUInt64, h0, h1, h2]

private theorem extMul_extGlOf (a b : GoldilocksExt3) :
    extMul (WireBridge.extGlOf a) (WireBridge.extGlOf b) = WireBridge.extGlOf (a * b) := by
  have hok := Refine.Pcs.extMul_ok (WireBridge.extGlOf a) (WireBridge.extGlOf b)
  apply WireBridge.eq_extGlOf_of_toFp3 ⟨hok.1, hok.2.1, hok.2.2⟩
  rw [WireBridge.toF3_extMul, WireBridge.toF3_extGlOf, WireBridge.toF3_extGlOf,
    GoldilocksExt3.toModel_mul]

private theorem bitsOfNat_binVal : ∀ (bs : BitList), (∀ b ∈ bitsL bs, b < 2) →
    WireBridge.bitsOfNat (bitListLen bs) (WireBridge.binVal bs) = bs
  | .nil, _ => rfl
  | .cons b rest, hb => by
    have hb0 : b < 2 := hb b (by simp [bitsL])
    have ih := bitsOfNat_binVal rest (fun x hx => hb x (by simp [bitsL, hx]))
    have hbv : WireBridge.binVal (.cons b rest) = b + 2 * WireBridge.binVal rest := by
      rw [WireBridge.binVal]
      by_cases h0 : b = 0
      · simp [h0]
      · have h1 : b = 1 := by omega
        simp [h1]
    simp only [bitListLen, Nat.add_comm 1, WireBridge.bitsOfNat, hbv]
    have hmod : (b + 2 * WireBridge.binVal rest) % 2 = b := by omega
    have hdiv : (b + 2 * WireBridge.binVal rest) / 2 = WireBridge.binVal rest := by omega
    rw [hmod, hdiv, ih]

/-- Iterated binary `friFold2` (as computed by `PcsMultiArity::fri_fold4_list`) equals
`CompressWrapPure.friFold4` identically on canonical field elements and valid bit-lists. -/
private theorem friFold2_iter4_eq_friFold4 {idrest : BitList} {lf : Nat}
    {beta e0 e1 e2 e3 : ExtGl}
    (hlf : lf + 2 ≤ 32) (hlen : bitListLen idrest = lf) (hbits : ∀ b ∈ bitsL idrest, b < 2)
    (hb : ExtOk beta) (h0 : ExtOk e0) (h1 : ExtOk e1) (h2 : ExtOk e2) (h3 : ExtOk e3) :
    friFold2 idrest lf (extMul beta beta)
      (friFold2 (.cons 0 idrest) (lf + 1) beta e0 e1)
      (friFold2 (.cons 1 idrest) (lf + 1) beta e2 e3) =
    friFold4 idrest lf beta e0 e1 e2 e3 := by
  obtain ⟨β, rfl⟩ := extGlOf_surj hb
  obtain ⟨x0, rfl⟩ := extGlOf_surj h0
  obtain ⟨x1, rfl⟩ := extGlOf_surj h1
  obtain ⟨x2, rfl⟩ := extGlOf_surj h2
  obtain ⟨x3, rfl⟩ := extGlOf_surj h3
  set g := WireBridge.binVal idrest
  have hid : idrest = WireBridge.bitsOfNat lf g := by
    rw [← hlen]; exact (bitsOfNat_binVal idrest hbits).symm
  have hid0 : BitList.cons 0 idrest = WireBridge.bitsOfNat (lf + 1) (g * 2) := by
    rw [hid, WireBridge.bitsOfNat]
    have hm : g * 2 % 2 = 0 := by omega
    have hd : g * 2 / 2 = g := by omega
    rw [hm, hd]
  have hid1 : BitList.cons 1 idrest = WireBridge.bitsOfNat (lf + 1) (g * 2 + 1) := by
    rw [hid, WireBridge.bitsOfNat]
    have hm : (g * 2 + 1) % 2 = 1 := by omega
    have hd : (g * 2 + 1) / 2 = g := by omega
    rw [hm, hd]
  rw [hid0, hid1, hid, extMul_extGlOf,
    WireBridge.friFold2_eq_foldRow (lf + 2) 0 (lf + 1) (g * 2) (by omega) hlf β x0 x1,
    WireBridge.friFold2_eq_foldRow (lf + 2) 0 (lf + 1) (g * 2 + 1) (by omega) hlf β x2 x3,
    WireBridge.friFold2_eq_foldRow (lf + 2) 1 lf g (by omega) hlf (β * β),
    ← WireBridge.foldRowMulti_two (lf + 2) 0 g β x0 x1 x2 x3,
    ← WireBridge.friFold4_eq_foldRowMulti (lf + 2) 0 lf g (by omega) hlf β x0 x1 x2 x3]

/-- Three-stage iterated binary `friFold2` (as computed by `PcsMultiArity::fri_fold8`) equals
`CompressWrapPure.friFold8` identically on canonical field elements and valid bit-lists. -/
private theorem friFold2_iter8_eq_friFold8 {idrest : BitList} {lf : Nat}
    {beta e0 e1 e2 e3 e4 e5 e6 e7 : ExtGl}
    (hlf : lf + 3 ≤ 32) (hlen : bitListLen idrest = lf) (hbits : ∀ b ∈ bitsL idrest, b < 2)
    (hb : ExtOk beta) (h0 : ExtOk e0) (h1 : ExtOk e1) (h2 : ExtOk e2) (h3 : ExtOk e3)
    (h4 : ExtOk e4) (h5 : ExtOk e5) (h6 : ExtOk e6) (h7 : ExtOk e7) :
    let id0 := BitList.cons 0 idrest
    let id1 := BitList.cons 1 idrest
    let beta2 := extMul beta beta
    friFold2 idrest lf (extMul beta2 beta2)
      (friFold2 id0 (lf + 1) beta2
        (friFold2 (.cons 0 id0) (lf + 2) beta e0 e1)
        (friFold2 (.cons 1 id0) (lf + 2) beta e2 e3))
      (friFold2 id1 (lf + 1) beta2
        (friFold2 (.cons 0 id1) (lf + 2) beta e4 e5)
        (friFold2 (.cons 1 id1) (lf + 2) beta e6 e7)) =
    friFold8 idrest lf beta e0 e1 e2 e3 e4 e5 e6 e7 := by
  dsimp only
  obtain ⟨β, rfl⟩ := extGlOf_surj hb
  obtain ⟨x0, rfl⟩ := extGlOf_surj h0
  obtain ⟨x1, rfl⟩ := extGlOf_surj h1
  obtain ⟨x2, rfl⟩ := extGlOf_surj h2
  obtain ⟨x3, rfl⟩ := extGlOf_surj h3
  obtain ⟨x4, rfl⟩ := extGlOf_surj h4
  obtain ⟨x5, rfl⟩ := extGlOf_surj h5
  obtain ⟨x6, rfl⟩ := extGlOf_surj h6
  obtain ⟨x7, rfl⟩ := extGlOf_surj h7
  set g := WireBridge.binVal idrest
  have hid : idrest = WireBridge.bitsOfNat lf g := by
    rw [← hlen]; exact (bitsOfNat_binVal idrest hbits).symm
  have hid0 : BitList.cons 0 idrest = WireBridge.bitsOfNat (lf + 1) (g * 2) := by
    rw [hid, WireBridge.bitsOfNat]
    have hm : g * 2 % 2 = 0 := by omega
    have hd : g * 2 / 2 = g := by omega
    rw [hm, hd]
  have hid1 : BitList.cons 1 idrest = WireBridge.bitsOfNat (lf + 1) (g * 2 + 1) := by
    rw [hid, WireBridge.bitsOfNat]
    have hm : (g * 2 + 1) % 2 = 1 := by omega
    have hd : (g * 2 + 1) / 2 = g := by omega
    rw [hm, hd]
  have hid00 : BitList.cons 0 (BitList.cons 0 idrest) = WireBridge.bitsOfNat (lf + 2) (g * 4) := by
    rw [show lf + 2 = (lf + 1) + 1 by omega, WireBridge.bitsOfNat]
    have hm : g * 4 % 2 = 0 := by omega
    have hd : g * 4 / 2 = g * 2 := by omega
    rw [hm, hd, ← hid0]
  have hid10 : BitList.cons 1 (BitList.cons 0 idrest) = WireBridge.bitsOfNat (lf + 2) (g * 4 + 1) := by
    rw [show lf + 2 = (lf + 1) + 1 by omega, WireBridge.bitsOfNat]
    have hm : (g * 4 + 1) % 2 = 1 := by omega
    have hd : (g * 4 + 1) / 2 = g * 2 := by omega
    rw [hm, hd, ← hid0]
  have hid01 : BitList.cons 0 (BitList.cons 1 idrest) = WireBridge.bitsOfNat (lf + 2) (g * 4 + 2) := by
    rw [show lf + 2 = (lf + 1) + 1 by omega, WireBridge.bitsOfNat]
    have hm : (g * 4 + 2) % 2 = 0 := by omega
    have hd : (g * 4 + 2) / 2 = g * 2 + 1 := by omega
    rw [hm, hd, ← hid1]
  have hid11 : BitList.cons 1 (BitList.cons 1 idrest) = WireBridge.bitsOfNat (lf + 2) (g * 4 + 3) := by
    rw [show lf + 2 = (lf + 1) + 1 by omega, WireBridge.bitsOfNat]
    have hm : (g * 4 + 3) % 2 = 1 := by omega
    have hd : (g * 4 + 3) / 2 = g * 2 + 1 := by omega
    rw [hm, hd, ← hid1]
  rw [hid00, hid10, hid01, hid11, hid0, hid1, hid, extMul_extGlOf, extMul_extGlOf,
    WireBridge.friFold2_eq_foldRow (lf + 3) 0 (lf + 2) (g * 4) (by omega) hlf β x0 x1,
    WireBridge.friFold2_eq_foldRow (lf + 3) 0 (lf + 2) (g * 4 + 1) (by omega) hlf β x2 x3,
    WireBridge.friFold2_eq_foldRow (lf + 3) 0 (lf + 2) (g * 4 + 2) (by omega) hlf β x4 x5,
    WireBridge.friFold2_eq_foldRow (lf + 3) 0 (lf + 2) (g * 4 + 3) (by omega) hlf β x6 x7,
    WireBridge.friFold2_eq_foldRow (lf + 3) 1 (lf + 1) (g * 2) (by omega) hlf (β * β),
    WireBridge.friFold2_eq_foldRow (lf + 3) 1 (lf + 1) (g * 2 + 1) (by omega) hlf (β * β),
    WireBridge.friFold2_eq_foldRow (lf + 3) (0 + 1 + 1) lf g (by omega) hlf (β * β * (β * β)),
    ← WireBridge.foldRowMulti_three (lf + 3) 0 g β x0 x1 x2 x3 x4 x5 x6 x7,
    ← WireBridge.friFold8_eq_foldRowMulti (lf + 3) 0 lf g (by omega) hlf β x0 x1 x2 x3 x4 x5 x6 x7]

private theorem takeBits_len_exact : ∀ (n : Nat) (bs : BitList),
    n ≤ bitListLen bs → bitListLen (takeBits bs n) = n
  | 0, _, _ => rfl
  | n + 1, .nil, h => by simp [bitListLen] at h
  | n + 1, .cons _ rest, h => by
    simp only [takeBits, bitListLen] at h ⊢
    rw [takeBits_len_exact n rest (by omega)]
    omega

private theorem chSampleBits_exact (st : ChallengerState) {n : Nat} (hn : n ≤ 32) :
    bitListLen (chSampleBits st n).bits = n ∧ ∀ b ∈ bitsL (chSampleBits st n).bits, b < 2 := by
  refine ⟨?_, (Refine.Pcs.chSampleBits_bits st n).1⟩
  unfold chSampleBits
  apply takeBits_len_exact
  simp only [Refine.Pcs.byteBitsOnto_len, bitListLen]
  omega

private theorem sampleQueryIndices_exact (st : ChallengerState) (n : Nat) {g : Nat} (hg : g ≤ 32) :
    ∀ bs ∈ bitssL (sampleQueryIndices st n g), bitListLen bs = g ∧ ∀ b ∈ bitsL bs, b < 2 := by
  induction n generalizing st with
  | zero => intro _ h; simp [sampleQueryIndices, bitssL] at h
  | succ k ih =>
    intro bs hbs
    simp only [sampleQueryIndices, bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · exact chSampleBits_exact st hg
    · exact ih _ bs hbs

private theorem glAdd_comm' (a b : Nat) : glAdd a b = glAdd b a := by
  unfold glAdd; rw [Nat.add_comm]

private theorem byteListLen_obsLogArities : ∀ (inp : ByteList) (steps : CommitPhaseMultiStepList),
    byteListLen (obsLogArities inp steps) = byteListLen inp + 8 * steps.toL.length
  | inp, .nil => by simp [obsLogArities, CommitPhaseMultiStepList.toL]
  | inp, .cons _ rest => by
    simp only [obsLogArities, CommitPhaseMultiStepList.toL, List.length_cons,
      byteListLen_obsLogArities, snocU64, CompressWrapSpec.byteListLen_append,
      CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen]
    omega

private theorem byteListLen_extRowOnto' : ∀ (row : ExtGlList) (tail : ByteList),
    byteListLen (extRowOnto row tail) = 24 * extGlListLen row + byteListLen tail
  | .nil, tail => by simp [extRowOnto, extGlListLen]
  | .cons _ rest, tail => by
    simp only [extRowOnto, extGlListLen, byteListLen_extRowOnto' rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem steps_len_le_sumNatList : ∀ (steps : CommitPhaseMultiStepList),
    (∀ a ∈ (extractStepArities steps).toL, 1 ≤ a) →
    steps.toL.length ≤ sumNatList (extractStepArities steps)
  | .nil, _ => by simp [CommitPhaseMultiStepList.toL, extractStepArities, sumNatList]
  | .cons st rest, hall => by
    have h1 : 1 ≤ st.logArity := hall st.logArity (by simp [extractStepArities, NatList.toL])
    have ih := steps_len_le_sumNatList rest
      (fun a ha => hall a (by simp [extractStepArities, NatList.toL, ha]))
    simp only [CommitPhaseMultiStepList.toL, List.length_cons, extractStepArities, sumNatList]
    omega

private theorem extractStepArities_len : ∀ (steps : CommitPhaseMultiStepList),
    natListLen (extractStepArities steps) = commitStepListLen steps
  | .nil => rfl
  | .cons _ rest => by
    simp [extractStepArities, natListLen, commitStepListLen, extractStepArities_len rest]

/-! ## Section 3: Combined `BucketsDesc` preservation & `LeafNative` bounds -/

private def nBucketHeights : BucketList → NatList
  | .nil => .nil
  | .cons b rest => .cons b.height (nBucketHeights rest)

private theorem nBucketsDesc_of_heights_eq {prevH : Nat} :
    ∀ {bs1 bs2 : BucketList}, nBucketHeights bs1 = nBucketHeights bs2 →
      BucketsDesc prevH bs1 → BucketsDesc prevH bs2
  | .nil, .nil, _, h => h
  | .cons b1 r1, .cons b2 r2, heq, ⟨hh, hrest⟩ => by
    simp only [nBucketHeights, NatList.cons.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    show b2.height ≤ prevH ∧ BucketsDesc b2.height r2
    rw [← h1]
    exact ⟨hh, nBucketsDesc_of_heights_eq h2 hrest⟩

private theorem nBU1_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List) (pz ws : ExtGlList),
    (bucketUpdate1pt bs lh px pz ws).ok = 0 ∨ (bucketUpdate1pt bs lh px pz ws).ok = 1
  | .nil, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz, ws => by
    unfold bucketUpdate1pt; split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
    · exact nBU1_ok01 rest lh px pz ws

private theorem nBU2_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List) (pz0 pz1 ws : ExtGlList),
    (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 0 ∨ (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1
  | .nil, _, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz0, pz1, ws => by
    unfold bucketUpdate2pt; split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ ow1 =>
        cases ow1 with
        | nil => exact .inl rfl
        | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
    · exact nBU2_ok01 rest lh px pz0 pz1 ws

private theorem nBU3_ok01 : ∀ (bs : BucketList) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 ws : ExtGlList),
    (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 0 ∨
      (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1
  | .nil, _, _, _, _, _, _ => .inl rfl
  | .cons b rest, lh, px, pz0, pz1, pz2, ws => by
    unfold bucketUpdate3pt; split
    · cases b.openWs with
      | nil => exact .inl rfl
      | cons _ ow1 =>
        cases ow1 with
        | nil => exact .inl rfl
        | cons _ ow2 =>
          cases ow2 with
          | nil => exact .inl rfl
          | cons _ _ => dsimp only; split <;> [exact .inl rfl; exact .inr rfl]
    · exact nBU3_ok01 rest lh px pz0 pz1 pz2 ws

private theorem nBU1_props : ∀ {bs : BucketList} {lh : Nat} {px : U64List} {pz ws : ExtGlList},
    (bucketUpdate1pt bs lh px pz ws).ok = 1 →
    nBucketHeights (bucketUpdate1pt bs lh px pz ws).buckets = nBucketHeights bs ∧
      u64ListLen px = extGlListLen pz
  | .nil, _, _, _, _, h => by simp [bucketUpdate1pt] at h
  | .cons b rest, lh, px, pz, ws, h => by
    unfold bucketUpdate1pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        simp only [how] at h ⊢
        by_cases hbad : (u64ListLen px != extGlListLen pz) = true
        · simp [hbad] at h
        · exact ⟨by simp [hbad, nBucketHeights], by simpa using hbad⟩
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hh, hl⟩ := nBU1_props h
      exact ⟨by simp [nBucketHeights, hh], hl⟩

private theorem nBU2_props : ∀ {bs : BucketList} {lh : Nat} {px : U64List} {pz0 pz1 ws : ExtGlList},
    (bucketUpdate2pt bs lh px pz0 pz1 ws).ok = 1 →
    nBucketHeights (bucketUpdate2pt bs lh px pz0 pz1 ws).buckets = nBucketHeights bs ∧
      u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, h => by simp [bucketUpdate2pt] at h
  | .cons b rest, lh, px, pz0, pz1, ws, h => by
    unfold bucketUpdate2pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          simp only [how] at h ⊢
          by_cases hbad : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hbad] at h
          · refine ⟨by simp [hbad, nBucketHeights], ?_⟩
            simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
            exact hbad.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hh, hl⟩ := nBU2_props h
      exact ⟨by simp [nBucketHeights, hh], hl⟩

private theorem nBU3_props : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 pz2 ws : ExtGlList},
    (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok = 1 →
    nBucketHeights (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).buckets = nBucketHeights bs ∧
      u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, _, h => by simp [bucketUpdate3pt] at h
  | .cons b rest, lh, px, pz0, pz1, pz2, ws, h => by
    unfold bucketUpdate3pt at h ⊢
    by_cases heq : (b.height == lh) = true
    · simp only [heq, ↓reduceIte] at h ⊢
      cases how : b.openWs with
      | nil => simp [how] at h
      | cons w0 ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons w1 ow2 =>
          cases ow2 with
          | nil => simp [how] at h
          | cons w2 ow3 =>
            simp only [how] at h ⊢
            by_cases hbad : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hbad] at h
            · refine ⟨by simp [hbad, nBucketHeights], ?_⟩
              simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hbad
              exact hbad.1.1
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hh, hl⟩ := nBU3_props h
      exact ⟨by simp [nBucketHeights, hh], hl⟩

private theorem nOpenBatch2pt_props : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb W : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs →
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openBatch2pt bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openBatch2pt bs lb lds rows opened ws).buckets ∧
      rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, bs, _, _, rows, opened, _, hd, _, h => by
    cases rows <;> cases opened <;> simp [openBatch2pt, U64ListList.toL] at h ⊢
    exact hd
  | .cons ld rest, _, bs, lb, W, rows, opened, ws, hd, hW, h => by
    cases rows with | nil => simp [openBatch2pt] at h | cons px br =>
    cases opened with | nil => simp [openBatch2pt] at h | cons mat op =>
    cases mat with | nil => simp [openBatch2pt] at h | cons pz0 m1 =>
    cases m1 with | nil => simp [openBatch2pt] at h | cons pz1 m2 =>
    cases m2 with | cons _ _ => simp [openBatch2pt] at h | nil =>
    simp only [openBatch2pt] at h ⊢
    rcases nBU2_ok01 bs (ld + lb) px pz0 pz1 ws with h0 | h1
    · simp [h0] at h
    · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hht, hpx⟩ := nBU2_props h1
      obtain ⟨hd', hl, hall⟩ := nOpenBatch2pt_props rest
        (nBucketsDesc_of_heights_eq hht.symm hd)
        (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
      have hpxW : px.toL.length ≤ W := by
        rw [← u64ListLen_toL, hpx]; exact hW pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
      refine ⟨hd', by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr; exact hpxW; exact hall r hr

private theorem nOpenBatch3pt_props : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb W : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs →
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openBatch3pt bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openBatch3pt bs lb lds rows opened ws).buckets ∧
      rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, bs, _, _, rows, opened, _, hd, _, h => by
    cases rows <;> cases opened <;> simp [openBatch3pt, U64ListList.toL] at h ⊢
    exact hd
  | .cons ld rest, _, bs, lb, W, rows, opened, ws, hd, hW, h => by
    cases rows with | nil => simp [openBatch3pt] at h | cons px br =>
    cases opened with | nil => simp [openBatch3pt] at h | cons mat op =>
    cases mat with | nil => simp [openBatch3pt] at h | cons pz0 m1 =>
    cases m1 with | nil => simp [openBatch3pt] at h | cons pz1 m2 =>
    cases m2 with | nil => simp [openBatch3pt] at h | cons pz2 m3 =>
    cases m3 with | cons _ _ => simp [openBatch3pt] at h | nil =>
    simp only [openBatch3pt] at h ⊢
    rcases nBU3_ok01 bs (ld + lb) px pz0 pz1 pz2 ws with h0 | h1
    · simp [h0] at h
    · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hht, hpx⟩ := nBU3_props h1
      obtain ⟨hd', hl, hall⟩ := nOpenBatch3pt_props rest
        (nBucketsDesc_of_heights_eq hht.symm hd)
        (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
      have hpxW : px.toL.length ≤ W := by
        rw [← u64ListLen_toL, hpx]
        exact hW pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
      refine ⟨hd', by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr; exact hpxW; exact hall r hr

private theorem nOpenQuotient_props : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb W : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs →
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openQuotient bs lb lds rows opened ws).ok = 1 →
    BucketsDesc prevH (openQuotient bs lb lds rows opened ws).buckets ∧
      rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, bs, _, _, rows, opened, _, hd, _, h => by
    cases rows <;> cases opened <;> simp [openQuotient, U64ListList.toL] at h ⊢
    exact hd
  | .cons ld rest, _, bs, lb, W, rows, opened, ws, hd, hW, h => by
    cases rows with | nil => simp [openQuotient] at h | cons px br =>
    cases opened with | nil => simp [openQuotient] at h | cons mat op =>
    cases mat with | nil => simp [openQuotient] at h | cons pz0 m1 =>
    cases m1 with | cons _ _ => simp [openQuotient] at h | nil =>
    simp only [openQuotient] at h ⊢
    rcases nBU1_ok01 bs (ld + lb) px pz0 ws with h0 | h1
    · simp [h0] at h
    · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
      obtain ⟨hht, hpx⟩ := nBU1_props h1
      obtain ⟨hd', hl, hall⟩ := nOpenQuotient_props rest
        (nBucketsDesc_of_heights_eq hht.symm hd)
        (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
      have hpxW : px.toL.length ≤ W := by
        rw [← u64ListLen_toL, hpx]; exact hW pz0 .nil (by simp [OpenedRound.toL])
      refine ⟨hd', by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
      rcases List.mem_cons.mp hr with rfl | hr; exact hpxW; exact hall r hr

private theorem nOpenPrep_props : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb W : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs →
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openPrep bs lb lds pis rows opened ws).ok = 1 →
    BucketsDesc prevH (openPrep bs lb lds pis rows opened ws).buckets ∧
      rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, bs, _, _, pis, rows, opened, _, hd, _, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep, U64ListList.toL] at h ⊢
    exact hd
  | .cons ld rest, _, bs, lb, W, pis, rows, opened, ws, hd, hW, h => by
    cases pis with | nil => simp [openPrep] at h | cons pi pirest =>
    cases pi with
    | noIdx =>
      simp only [openPrep] at h ⊢
      obtain ⟨hd', hl, hall⟩ := nOpenPrep_props rest hd hW h
      exact ⟨hd', by simp [NatList.toL]; omega, hall⟩
    | someIdx _ =>
      cases rows with | nil => simp [openPrep] at h | cons px br =>
      cases opened with | nil => simp [openPrep] at h | cons mat op =>
      cases mat with | nil => simp [openPrep] at h | cons pz0 m1 =>
      cases m1 with | nil => simp [openPrep] at h | cons pz1 m2 =>
      cases m2 with | cons _ _ => simp [openPrep] at h | nil =>
      simp only [openPrep] at h ⊢
      rcases nBU2_ok01 bs (ld + lb) px pz0 pz1 ws with h0 | h1
      · simp [h0] at h
      · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
        obtain ⟨hht, hpx⟩ := nBU2_props h1
        obtain ⟨hd', hl, hall⟩ := nOpenPrep_props rest
          (nBucketsDesc_of_heights_eq hht.symm hd)
          (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
        have hpxW : px.toL.length ≤ W := by
          rw [← u64ListLen_toL, hpx]; exact hW pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
        refine ⟨hd', by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr; exact hpxW; exact hall r hr

private theorem nOpenPrep3pt_props : ∀ (lds : NatList) {prevH : Nat} {bs : BucketList} {lb W : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList},
    BucketsDesc prevH bs →
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ W) →
    (openPrep3pt bs lb lds pis rows opened ws).ok = 1 →
    BucketsDesc prevH (openPrep3pt bs lb lds pis rows opened ws).buckets ∧
      rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W
  | .nil, _, bs, _, _, pis, rows, opened, _, hd, _, h => by
    cases pis <;> cases rows <;> cases opened <;> simp [openPrep3pt, U64ListList.toL] at h ⊢
    exact hd
  | .cons ld rest, _, bs, lb, W, pis, rows, opened, ws, hd, hW, h => by
    cases pis with | nil => simp [openPrep3pt] at h | cons pi pirest =>
    cases pi with
    | noIdx =>
      simp only [openPrep3pt] at h ⊢
      obtain ⟨hd', hl, hall⟩ := nOpenPrep3pt_props rest hd hW h
      exact ⟨hd', by simp [NatList.toL]; omega, hall⟩
    | someIdx _ =>
      cases rows with | nil => simp [openPrep3pt] at h | cons px br =>
      cases opened with | nil => simp [openPrep3pt] at h | cons mat op =>
      cases mat with | nil => simp [openPrep3pt] at h | cons pz0 m1 =>
      cases m1 with | nil => simp [openPrep3pt] at h | cons pz1 m2 =>
      cases m2 with | nil => simp [openPrep3pt] at h | cons pz2 m3 =>
      cases m3 with | cons _ _ => simp [openPrep3pt] at h | nil =>
      simp only [openPrep3pt] at h ⊢
      rcases nBU3_ok01 bs (ld + lb) px pz0 pz1 pz2 ws with h0 | h1
      · simp [h0] at h
      · simp only [h1, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h ⊢
        obtain ⟨hht, hpx⟩ := nBU3_props h1
        obtain ⟨hd', hl, hall⟩ := nOpenPrep3pt_props rest
          (nBucketsDesc_of_heights_eq hht.symm hd)
          (fun r0 tl hm => hW r0 tl (by simp [OpenedRound.toL, hm])) h
        have hpxW : px.toL.length ≤ W := by
          rw [← u64ListLen_toL, hpx]
          exact hW pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
        refine ⟨hd', by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
        rcases List.mem_cons.mp hr with rfl | hr; exact hpxW; exact hall r hr

private theorem nRoundMaxWidth_ge_acc : ∀ (r : OpenedRound) (acc : Nat),
    acc ≤ roundMaxWidth r acc
  | .nil, _ => le_refl _
  | .cons .nil rest, acc => nRoundMaxWidth_ge_acc rest acc
  | .cons (.cons row0 _) rest, acc => by
    simp only [roundMaxWidth]
    exact le_trans (by unfold max2Nat; split <;> omega) (nRoundMaxWidth_ge_acc rest _)

private theorem nRoundMaxWidth_head : ∀ (r : OpenedRound) (acc : Nat) {row0 : ExtGlList}
    {tail : ExtGlListList}, (.cons row0 tail) ∈ r.toL → extGlListLen row0 ≤ roundMaxWidth r acc
  | .nil, _, _, _, hm => by simp [OpenedRound.toL] at hm
  | .cons m rest, acc, row0, tail, hm => by
    simp only [OpenedRound.toL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · simp only [roundMaxWidth]
      exact le_trans (by unfold max2Nat; split <;> omega) (nRoundMaxWidth_ge_acc rest _)
    · cases m with
      | nil => exact nRoundMaxWidth_head rest acc hm
      | cons _ _ => exact nRoundMaxWidth_head rest _ hm

private theorem nLeafNative_of_bound {q : U64ListList} {N W : Nat}
    (hl : q.toL.length ≤ N) (hw : ∀ r ∈ q.toL, r.toL.length ≤ W)
    (hprod : N * W < 2 ^ 61) : Refine.Mmcs.LeafNative q := by
  unfold Refine.Mmcs.LeafNative
  rw [Refine.Pcs.rowsU_flatten_len]
  have hsum : ∀ (xs : List U64List), (∀ r ∈ xs, r.toL.length ≤ W) →
      (xs.map fun r => r.toL.length).sum ≤ xs.length * W := by
    intro xs; induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hall x (by simp)
      have hxs := ih (fun r hr => hall r (by simp [hr]))
      omega
  have h1 := hsum q.toL hw
  have h2 : q.toL.length * W ≤ N * W := Nat.mul_le_mul_right W hl
  omega

private theorem nPcsMaxW_bounds {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} :
    (∀ row0 tail, (.cons row0 tail) ∈ s1.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po) ∧
    (∀ row0 tail, (.cons row0 tail) ∈ s2.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po) ∧
    (∀ row0 tail, (.cons row0 tail) ∈ qO.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po) ∧
    (∀ rd, po = .somePreprocessed rd →
      ∀ row0 tail, (.cons row0 tail) ∈ rd.toL → extGlListLen row0 ≤ pcsMaxW s1 s2 qO po) := by
  have hpoGe : roundMaxWidth qO (roundMaxWidth s2 (roundMaxWidth s1 0)) ≤ pcsMaxW s1 s2 qO po := by
    cases po <;> simp [pcsMaxW, nRoundMaxWidth_ge_acc]
  refine ⟨fun r0 tl hm => ?_, fun r0 tl hm => ?_, fun r0 tl hm => ?_, fun rd hrd r0 tl hm => ?_⟩
  · have h1 := nRoundMaxWidth_head s1 0 hm
    have h2 := nRoundMaxWidth_ge_acc s2 (roundMaxWidth s1 0)
    have h3 := nRoundMaxWidth_ge_acc qO (roundMaxWidth s2 (roundMaxWidth s1 0))
    omega
  · have h2 := nRoundMaxWidth_head s2 (roundMaxWidth s1 0) hm
    have h3 := nRoundMaxWidth_ge_acc qO (roundMaxWidth s2 (roundMaxWidth s1 0))
    omega
  · have h3 := nRoundMaxWidth_head qO (roundMaxWidth s2 (roundMaxWidth s1 0)) hm
    omega
  · subst hrd; exact nRoundMaxWidth_head rd _ hm

private theorem pcsFriVerifyF_multi_one {fuel : Nat} {pzi : ByteList} {s1 s2 q : OpenedRound}
    {po : PreprocessedOpt} {opening : FriProof} {s1c s2c qc pc : DigestBytesList}
    {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl} {lb lf mla nq cpb qpb pin : Nat}
    {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut} {indices : BitListList}
    {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList} {prows : U64List3}
    {qLoop : QueryLoopOut}
    (hcolD : colRes = sampleExtNF fuel ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po)))
    (hopenD : openRes = sampleExtNF fuel colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)))
    (hbetaD : betaRes = pcsBetasF fuel openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb)
    (hqpwD : qpwRes = pcsCheckWitness (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings) opening.queryPowWitness qpb)
    (hidxD : indices = sampleQueryIndices qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)))
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings = 3 + prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = pow2NatExact lf)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) < 33)
    (hfit : heightsFit lds lb (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMulti s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hm2 : mmcsVerifyMulti s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hm3 : mmcsVerifyMulti qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
          mmcsVerifyMulti pc boP.openedValues (heightsPrep lds lb pis)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) -
                heightsMax (heightsPrep lds lb pis)))
            boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1)
    (hqlD : qLoop = queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) (lb + lf) mla
      betaRes.vals opening.finalPoly pin z0)
    (hql : qLoop.ok = 1)
    (hvc : verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
      indices (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf)) mla = 1) :
    pcsFriVerifyF fuel pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb lf mla nq cpb qpb pin z0 = 1 := by
  subst hcolD hopenD hbetaD hqpwD hidxD hqlD
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + lf) ≥ 33) := by
    omega
  unfold pcsFriVerifyF pcsFriTail
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hcol hopen hbeta hqpw hm1 hm2 hm3 hprep hql hvc
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, prepCnt, hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]
  | somePreprocessed rd =>
    simp only [PrepRows] at hprep
    obtain ⟨boP, rfl, rfl, hmp⟩ := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, prepCnt, hcol, hopen, hbeta, hqpw, hg', hfit, hio,
      hm1, hm2, hm3, hmp, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]

/-! ## Section 4: `PcsMultiArity` multi-arity PCS refinement -/

private theorem nName_field :
    NarrowRec.Obs.Names.«Lists::Node<Field>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» := rfl

private theorem nName_ext :
    NarrowRec.Obs.Names.«Lists::Node<[Field; 3]>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 3]>» := rfl

private theorem nName_extL :
    NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 3]>>» := rfl

private theorem nName_u64 :
    NarrowRec.Obs.Names.«Lists::Node<[Field; 8]>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<[Field; 8]>» := rfl

private theorem nName_u64L :
    NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» := rfl

private theorem nName_u64LL :
    NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 8]>>>» := rfl

private theorem nName_bitL :
    NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<Field>>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<Field>>» := rfl

private theorem nName_cap :
    NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<&Lists::Node<&[[Field; 8]; 4]>>» := rfl

private theorem nName_roll :
    NarrowRec.Obs.Names.«Lists::Node<Pcs::RollBucket>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Pcs::RollBucket>» := rfl

private theorem nName_bo :
    NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::BatchMultiOpening>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::BatchMultiOpening>» := rfl

private theorem nName_step :
    NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::CommitPhaseMultiStep>» =
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<ProofDeserialize::CommitPhaseMultiStep>» := rfl

/-! ### 4.1 `Pcs::insert_at` and reconstruction bridge -/

private def nInsertAt : Nat → ExtGl → ExtGlList → ExtGlList
  | 0, val, sibs => .cons val sibs
  | k + 1, val, .cons s srest => .cons s (nInsertAt k val srest)
  | _ + 1, val, .nil => .cons val .nil

private theorem extList_store_cons' {m : Heap F} {e : ExtGl} {es : ExtGlList} {tl : SourceValue F}
    (he : ExtOk e) (hes : RepExtList m es tl) :
    RepExtList
      (m ++ [.construct NarrowRec.Obs.Names.«Lists::Node<[Field; 3]>» "Cons" [extV e, tl]])
      (.cons e es)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<[Field; 3]>») m.length) := by
  rw [nName_ext]
  unfold RepExtList at hes ⊢
  rw [extNodeEnum_eq] at hes ⊢
  exact list_cons_snoc repExt_mono ⟨rfl, he⟩ hes

private theorem insert_at_obs : ∀ (idx : Nat) {val : ExtGl} {sibs : ExtGlList}
    {sv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    Canon idx → ExtOk val → RepExtList h sibs sv →
    ObsFn NarrowRec.W "Pcs::insert_at" [natV idx, extV val, sv] h r h' cs →
    Heap.Extends h h' ∧ idx ≤ extGlListLen sibs ∧
      extGlListLen (nInsertAt idx val sibs) = extGlListLen sibs + 1 ∧
      RepExtList h' (nInsertAt idx val sibs) r
  | 0, val, sibs, sv, r, h, h', cs, _, hval, hsibs, ev => by
    rcases NarrowRec.Obs.«Pcs::insert_at».obs ev with
      ⟨_, hr, hh, -⟩ | ⟨_, _, _, _, _, _, hne, -, -, -, -, -, -⟩
    · subst hr hh
      refine ⟨Heap.Extends.snoc _ _, Nat.zero_le _, ?_, extList_store_cons' hval hsibs⟩
      simp [nInsertAt, extGlListLen]; omega
    · exact absurd (by simp [natV]) hne
  | k + 1, val, sibs, sv, r, h, h', cs, hidx, hval, hsibs, ev => by
    rcases NarrowRec.Obs.«Pcs::insert_at».obs ev with
      ⟨h0, -, -, -⟩ | ⟨xs, xsrest, vrec, m1, cs1, vsub, _, lds, hr, hh, opsub, erec, -⟩
    · exact absurd ((cast_eq_zero_iff hidx).1 (Value.field.inj h0)) (by omega)
    · rw [nName_ext] at lds
      rcases extList_inv hsibs lds with ⟨-, he⟩ | ⟨s, srest, q, rfl, he, hsok, hsrest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      have hvsub : vsub = natV k := by
        obtain rfl := sub_eval opsub
        simp [natV]
      subst hvsub
      have hck : Canon k := (canon_iff _).2 (lt_of_le_of_lt (Nat.le_succ k) ((canon_iff _).1 hidx))
      obtain ⟨ext1, hle, hlen, hrec⟩ := insert_at_obs k hck hval hsrest erec
      subst hr hh
      refine ⟨ext1.trans (Heap.Extends.snoc _ _), ?_, ?_, extList_store_cons' hsok hrec⟩
      · simp [extGlListLen]; omega
      · simp [nInsertAt, extGlListLen, hlen]; omega

private theorem nInsertAt_recon2 {b0 : Nat} {f : ExtGl} {sibs : ExtGlList} {e0 e1 : ExtGl}
    (hb0 : b0 < 2) (hlen : extGlListLen (nInsertAt b0 f sibs) = extGlListLen sibs + 1)
    (heq : nInsertAt b0 f sibs = .cons e0 (.cons e1 .nil)) :
    reconEvals2 b0 f sibs = { ok := 1, e0 := e0, e1 := e1 } := by
  have hsl : extGlListLen sibs = 1 := by rw [heq] at hlen; simp [extGlListLen] at hlen; omega
  cases sibs with
  | nil => simp [extGlListLen] at hsl
  | cons s0 t0 =>
    cases t0 with
    | cons _ _ => simp [extGlListLen] at hsl
    | nil =>
      rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
        simp [nInsertAt] at heq <;> obtain ⟨rfl, rfl⟩ := heq <;> rfl

private theorem nInsertAt_recon4 {b0 b1 : Nat} {f : ExtGl} {sibs : ExtGlList} {e0 e1 e2 e3 : ExtGl}
    (hb0 : b0 < 2) (hb1 : b1 < 2)
    (hlen : extGlListLen (nInsertAt (b0 + 2 * b1) f sibs) = extGlListLen sibs + 1)
    (heq : nInsertAt (b0 + 2 * b1) f sibs = .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil)))) :
    reconEvals4 (b0 + b1 + b1) f sibs = { ok := 1, e0 := e0, e1 := e1, e2 := e2, e3 := e3 } := by
  have hsl : extGlListLen sibs = 3 := by rw [heq] at hlen; simp [extGlListLen] at hlen; omega
  cases sibs with
  | nil => simp [extGlListLen] at hsl
  | cons s0 t0 =>
    cases t0 with
    | nil => simp [extGlListLen] at hsl
    | cons s1 t1 =>
      cases t1 with
      | nil => simp [extGlListLen] at hsl
      | cons s2 t2 =>
        cases t2 with
        | cons _ _ => simp [extGlListLen] at hsl; omega
        | nil =>
          rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
            rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl <;>
            simp [nInsertAt] at heq <;>
            obtain ⟨rfl, rfl, rfl, rfl⟩ := heq <;> rfl

private theorem nInsertAt_recon8 {b0 b1 b2 : Nat} {f : ExtGl} {sibs : ExtGlList}
    {e0 e1 e2 e3 e4 e5 e6 e7 : ExtGl}
    (hb0 : b0 < 2) (hb1 : b1 < 2) (hb2 : b2 < 2)
    (hlen : extGlListLen (nInsertAt (b0 + 2 * b1 + 4 * b2) f sibs) = extGlListLen sibs + 1)
    (heq : nInsertAt (b0 + 2 * b1 + 4 * b2) f sibs =
      .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil)))))))) :
    reconEvals8 (b0 + 2 * b1 + 4 * b2) f sibs =
      { ok := 1, e0 := e0, e1 := e1, e2 := e2, e3 := e3, e4 := e4, e5 := e5, e6 := e6, e7 := e7 } := by
  have hsl : extGlListLen sibs = 7 := by rw [heq] at hlen; simp [extGlListLen] at hlen; omega
  cases sibs with | nil => simp [extGlListLen] at hsl | cons s0 t0 =>
  cases t0 with | nil => simp [extGlListLen] at hsl | cons s1 t1 =>
  cases t1 with | nil => simp [extGlListLen] at hsl | cons s2 t2 =>
  cases t2 with | nil => simp [extGlListLen] at hsl | cons s3 t3 =>
  cases t3 with | nil => simp [extGlListLen] at hsl | cons s4 t4 =>
  cases t4 with | nil => simp [extGlListLen] at hsl | cons s5 t5 =>
  cases t5 with | nil => simp [extGlListLen] at hsl | cons s6 t6 =>
  cases t6 with | cons _ _ => simp [extGlListLen] at hsl; omega | nil =>
  rcases (by omega : b0 = 0 ∨ b0 = 1) with rfl | rfl <;>
    rcases (by omega : b1 = 0 ∨ b1 = 1) with rfl | rfl <;>
    rcases (by omega : b2 = 0 ∨ b2 = 1) with rfl | rfl <;>
    simp [nInsertAt] at heq <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq <;> rfl

/-! ### 4.2 `Pcs::flatten_ext_list` -/

private def nFlattenExtList : ExtGlList → U64List
  | .nil => .nil
  | .cons e rest => flattenExtOnto e (nFlattenExtList rest)

private theorem flatten_ext_list_obs : ∀ (es : ExtGlList) {ep r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepExtList h es ep →
    ObsFn NarrowRec.W "Pcs::flatten_ext_list" [ep] h r h' cs →
    Heap.Extends h h' ∧ RepU64List h' (nFlattenExtList es) r
  | es, ep, r, h, h', cs, hes, ev => by
    rcases NarrowRec.Obs.«Pcs::flatten_ext_list».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨xe, xrest, vw0, m1, cs1, vp0, mK, vw1, m2, cs2, vp1, mB, vw2, vtail, m3, cs3, vp2, m4, cs4,
        ld, hr, hh, pj0, eg0, hmK, pj1, eg1, hmB, pj2, eg2, erec, -⟩
    · rw [nName_ext] at ld
      rcases extList_inv hes ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · subst hr hh
        refine ⟨Heap.Extends.snoc _ _, ?_⟩
        unfold RepU64List; rw [Refine.Pcs.u64NodeEnum_eq', nName_u64]; exact words_nil_snoc h
      · simp at he
    · rw [nName_ext] at ld
      rcases extList_inv hes ld with ⟨-, he⟩ | ⟨e, rest, q, rfl, he, heok, hrest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨q0, q1, q2⟩ := proj_extV e
      rw [q0] at pj0; rw [q1] at pj1; rw [q2] at pj2
      cases pj0; cases pj1; cases pj2
      obtain ⟨rfl, w0⟩ := gl_to_bytes_canon heok.1 (transfer_aggr (ob := eg0))
      obtain ⟨rfl, w1⟩ := gl_to_bytes_canon heok.2.1 (transfer_aggr (ob := eg1))
      obtain ⟨rfl, w2⟩ := gl_to_bytes_canon heok.2.2 (transfer_aggr (ob := eg2))
      obtain ⟨ext4, htail⟩ := flatten_ext_list_obs rest hrest erec
      subst hmB hmK hh hr
      refine ⟨ext4.trans ((Heap.Extends.snoc _ _).trans ((Heap.Extends.snoc _ _).trans
        (Heap.Extends.snoc _ _))), ?_⟩
      unfold RepU64List at htail ⊢
      rw [Refine.Pcs.u64NodeEnum_eq'] at htail ⊢
      rw [nName_u64]
      exact words_cons_snoc (repU64_mono (ext4.trans ((Heap.Extends.snoc _ _).trans
          (Heap.Extends.snoc _ _))) w0)
        (words_cons_snoc (repU64_mono (ext4.trans (Heap.Extends.snoc _ _)) w1)
          (words_cons_snoc (repU64_mono ext4 w2) htail))

/-! ### 4.3 `Pcs::fri_fold2_list`, `Pcs::fri_fold4_list`, `Pcs::fri_fold8` -/

private theorem bitList_store_cons' {m : Heap F} {b : Nat} {bs : BitList} {tl : SourceValue F}
    (hb : Canon b) (hbs : RepBitList m bs tl) :
    RepBitList
      (m ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons" [natV b, tl]])
      (.cons b bs)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m.length) := by
  rw [nName_field]
  exact list_cons_snoc repNat_mono ⟨rfl, hb⟩ hbs

private theorem fri_fold2_list_obs {idRest : BitList} {lf : Nat} {beta : ExtGl} {es : ExtGlList}
    {iv evs r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlf : lf + 1 ≤ 32) (hid : RepBitList h idRest iv) (hes : RepExtList h es evs)
    (ev : ObsFn NarrowRec.W "Pcs::fri_fold2_list" [iv, natV lf, extV beta, evs] h r h' cs) :
    ∃ e0 e1, es = .cons e0 (.cons e1 .nil) ∧ ExtOk e0 ∧ ExtOk e1 ∧
      Heap.Extends h h' ∧ RepExt h' (friFold2 idRest lf beta e0 e1) r := by
  obtain ⟨xe0, xr1, xe1, xr2, _, ld0, ld1, ld2, efold, -⟩ :=
    NarrowRec.Obs.«Pcs::fri_fold2_list».obs ev
  rw [nName_ext] at ld0 ld1 ld2
  rcases extList_inv hes ld0 with ⟨-, he⟩ | ⟨e0, r1, q1, rfl, he, h0, hr1⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr1 ld1 with ⟨-, he⟩ | ⟨e1, r2, q2, rfl, he, h1, hr2⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr2 ld2 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap; · simp at he
  obtain ⟨ext, hrep⟩ := fri_fold2_refines hlf hid (transfer_aggr (ob := efold)).erase
  exact ⟨e0, e1, rfl, h0, h1, ext, hrep⟩

private theorem fri_fold4_list_obs {idRest : BitList} {lf : Nat} {beta : ExtGl} {es : ExtGlList}
    {iv evs r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlf : lf + 2 ≤ 32) (hlen : bitListLen idRest = lf) (hbits : ∀ b ∈ bitsL idRest, b < 2)
    (hbeta : ExtOk beta) (hid : RepBitList h idRest iv) (hes : RepExtList h es evs)
    (ev : ObsFn NarrowRec.W "Pcs::fri_fold4_list" [iv, natV lf, extV beta, evs] h r h' cs) :
    ∃ e0 e1 e2 e3, es = .cons e0 (.cons e1 (.cons e2 (.cons e3 .nil))) ∧
      ExtOk e0 ∧ ExtOk e1 ∧ ExtOk e2 ∧ ExtOk e3 ∧
      Heap.Extends h h' ∧ RepExt h' (friFold4 idRest lf beta e0 e1 e2 e3) r := by
  obtain ⟨xe0, xr1, xe1, xr2, xe2, xr3, xe3, xr4, vf0, m1, cs1, vlf1, m0, vf1, m2, cs2, vlf2, m3,
    cs3, vb2, m4, cs4, ld0, ld1, ld2, ld3, ld4, hm0, op1, ef0, hm3, op2, ef1, emul, ef2, -⟩ :=
    NarrowRec.Obs.«Pcs::fri_fold4_list».obs ev
  rw [nName_ext] at ld0 ld1 ld2 ld3 ld4
  rcases extList_inv hes ld0 with ⟨-, he⟩ | ⟨e0, r1, _, rfl, he, h0, hr1⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr1 ld1 with ⟨-, he⟩ | ⟨e1, r2, _, rfl, he, h1, hr2⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr2 ld2 with ⟨-, he⟩ | ⟨e2, r3, _, rfl, he, h2, hr3⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr3 ld3 with ⟨-, he⟩ | ⟨e3, r4, _, rfl, he, h3, hr4⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr4 ld4 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap; · simp at he
  have hlf1 : vlf1 = natV (lf + 1) := by obtain rfl := add_eval op1; simp [natV]
  have hlf2 : vlf2 = natV (lf + 1) := by obtain rfl := add_eval op2; simp [natV]
  subst hm0 hlf1 hlf2
  have hc0 : Canon 0 := (canon_iff 0).2 (by decide)
  have hc1 : Canon 1 := (canon_iff 1).2 (by decide)
  have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
  have h1eq : (Value.field 1 : SourceValue F) = natV 1 := by simp [natV]
  have hid0 : RepBitList (h ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 0, iv]]) (.cons 0 idRest)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length) := by
    rw [h0eq]; exact bitList_store_cons' hc0 hid
  obtain ⟨ext1, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid0 (transfer_aggr (ob := ef0)).erase
  have ex1 : Heap.Extends h m1 := (Heap.Extends.snoc _ _).trans ext1
  subst hm3
  have hid1 : RepBitList (m1 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 1, iv]]) (.cons 1 idRest)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m1.length) := by
    rw [h1eq]; exact bitList_store_cons' hc1 (repBitList_mono ex1 hid)
  obtain ⟨ext2, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid1 (transfer_aggr (ob := ef1)).erase
  have ex2 : Heap.Extends h m2 := ex1.trans ((Heap.Extends.snoc _ _).trans ext2)
  obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := emul)).erase
  obtain ⟨ext3, hf2⟩ := fri_fold2_refines (by omega) (repBitList_mono ex2 hid)
    (transfer_aggr (ob := ef2)).erase
  rw [friFold2_iter4_eq_friFold4 hlf hlen hbits hbeta h0 h1 h2 h3] at hf2
  exact ⟨e0, e1, e2, e3, rfl, h0, h1, h2, h3, ex2.trans ext3, hf2⟩

set_option maxHeartbeats 800000 in
private theorem fri_fold8_obs {idRest : BitList} {lf : Nat} {beta : ExtGl} {es : ExtGlList}
    {iv evs r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hlf : lf + 3 ≤ 32) (hlen : bitListLen idRest = lf) (hbits : ∀ b ∈ bitsL idRest, b < 2)
    (hbeta : ExtOk beta) (hid : RepBitList h idRest iv) (hes : RepExtList h es evs)
    (ev : ObsFn NarrowRec.W "Pcs::fri_fold8" [iv, natV lf, extV beta, evs] h r h' cs) :
    ∃ e0 e1 e2 e3 e4 e5 e6 e7,
      es = .cons e0 (.cons e1 (.cons e2 (.cons e3 (.cons e4 (.cons e5 (.cons e6 (.cons e7 .nil))))))) ∧
      ExtOk e0 ∧ ExtOk e1 ∧ ExtOk e2 ∧ ExtOk e3 ∧ ExtOk e4 ∧ ExtOk e5 ∧ ExtOk e6 ∧ ExtOk e7 ∧
      Heap.Extends h h' ∧ RepExt h' (friFold8 idRest lf beta e0 e1 e2 e3 e4 e5 e6 e7) r := by
  obtain ⟨xe0, xr1, xe1, xr2, xe2, xr3, xe3, xr4, xe4, xr5, xe5, xr6, xe6, xr7, xe7, xr8,
    mId0, mId1, vf0, m1, cs1, vl0, mW0, vf1, m2, cs2, vl1, mW1, vf2, m3, cs3, vl2, mW2,
    vf3, m4, cs4, vl3, mW3, vb2, m5, cs5, vg0, m6, cs6, vl4, vg1, m7, cs7, vl5, cs8, vb4, m8, cs9,
    ld0, ld1, ld2, ld3, ld4, ld5, ld6, ld7, ld8, hmId0, hmId1, hmW0, op0, ef0, hmW1, op1, ef1,
    hmW2, op2, ef2, hmW3, op3, ef3, emul1, op4, eg0, op5, eg1, emul2, ef4, -⟩ :=
    NarrowRec.Obs.«Pcs::fri_fold8».obs ev
  rw [nName_ext] at ld0 ld1 ld2 ld3 ld4 ld5 ld6 ld7 ld8
  rcases extList_inv hes ld0 with ⟨-, he⟩ | ⟨e0, r1, _, rfl, he, h0, hr1⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr1 ld1 with ⟨-, he⟩ | ⟨e1, r2, _, rfl, he, h1, hr2⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr2 ld2 with ⟨-, he⟩ | ⟨e2, r3, _, rfl, he, h2, hr3⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr3 ld3 with ⟨-, he⟩ | ⟨e3, r4, _, rfl, he, h3, hr4⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr4 ld4 with ⟨-, he⟩ | ⟨e4, r5, _, rfl, he, h4, hr5⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr5 ld5 with ⟨-, he⟩ | ⟨e5, r6, _, rfl, he, h5, hr6⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr6 ld6 with ⟨-, he⟩ | ⟨e6, r7, _, rfl, he, h6, hr7⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr7 ld7 with ⟨-, he⟩ | ⟨e7, r8, _, rfl, he, h7, hr8⟩; · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hr8 ld8 with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap; · simp at he
  have hl0 : vl0 = natV (lf + 2) := by obtain rfl := add_eval op0; simp [natV]
  have hl1 : vl1 = natV (lf + 2) := by obtain rfl := add_eval op1; simp [natV]
  have hl2 : vl2 = natV (lf + 2) := by obtain rfl := add_eval op2; simp [natV]
  have hl3 : vl3 = natV (lf + 2) := by obtain rfl := add_eval op3; simp [natV]
  have hl4 : vl4 = natV (lf + 1) := by obtain rfl := add_eval op4; simp [natV]
  have hl5 : vl5 = natV (lf + 1) := by obtain rfl := add_eval op5; simp [natV]
  subst hl0 hl1 hl2 hl3 hl4 hl5
  have hc0 : Canon 0 := (canon_iff 0).2 (by decide)
  have hc1 : Canon 1 := (canon_iff 1).2 (by decide)
  have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
  have h1eq : (Value.field 1 : SourceValue F) = natV 1 := by simp [natV]
  -- id0 = Cons 0 idRest at h.length, id1 = Cons 1 idRest at mId0.length
  subst hmId0
  let m0 := h ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons" [.field 0, iv]]
  let m01 := m0 ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons" [.field 1, iv]]
  have hid0 : RepBitList m0 (.cons 0 idRest)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length) := by
    dsimp only [m0]; rw [h0eq]; exact bitList_store_cons' hc0 hid
  have eId0 : Heap.Extends h m0 := Heap.Extends.snoc _ _
  subst hmId1
  have hid1 : RepBitList m01 (.cons 1 idRest)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m0.length) := by
    dsimp only [m01]; rw [h1eq]; exact bitList_store_cons' hc1 (repBitList_mono eId0 hid)
  have eId1 : Heap.Extends m0 m01 := Heap.Extends.snoc _ _
  -- 4 first-stage folds
  subst hmW0
  have hid00 : RepBitList (m01 ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 0, .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length]])
      (.cons 0 (.cons 0 idRest))
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m01.length) := by
    rw [h0eq]; exact bitList_store_cons' hc0 (repBitList_mono eId1 hid0)
  obtain ⟨ext1, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid00 (transfer_aggr (ob := ef0)).erase
  have ex1 : Heap.Extends m0 m1 := (eId1.trans (Heap.Extends.snoc _ _)).trans ext1
  subst hmW1
  have hid10 : RepBitList (m1 ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 1, .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length]])
      (.cons 1 (.cons 0 idRest))
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m1.length) := by
    rw [h1eq]; exact bitList_store_cons' hc1 (repBitList_mono ex1 hid0)
  obtain ⟨ext2, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid10 (transfer_aggr (ob := ef1)).erase
  have ex2 : Heap.Extends m0 m2 := ex1.trans ((Heap.Extends.snoc _ _).trans ext2)
  have ex2_1 : Heap.Extends m01 m2 :=
    ((Heap.Extends.snoc _ _).trans ext1).trans ((Heap.Extends.snoc _ _).trans ext2)
  subst hmW2
  have hid01 : RepBitList (m2 ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 0, .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m0.length]])
      (.cons 0 (.cons 1 idRest))
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m2.length) := by
    rw [h0eq]; exact bitList_store_cons' hc0 (repBitList_mono ex2_1 hid1)
  obtain ⟨ext3, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid01 (transfer_aggr (ob := ef2)).erase
  have ex3 : Heap.Extends m2 m3 := (Heap.Extends.snoc _ _).trans ext3
  subst hmW3
  have hid11 : RepBitList (m3 ++ [Value.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Cons"
      [.field 1, .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m0.length]])
      (.cons 1 (.cons 1 idRest))
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m3.length) := by
    rw [h1eq]; exact bitList_store_cons' hc1 (repBitList_mono (ex2_1.trans ex3) hid1)
  obtain ⟨ext4, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) hid11 (transfer_aggr (ob := ef3)).erase
  have ex4 : Heap.Extends m2 m4 := ex3.trans ((Heap.Extends.snoc _ _).trans ext4)
  -- beta2 = beta * beta; 2 second-stage folds
  obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := emul1)).erase
  obtain ⟨ext6, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega) (repBitList_mono (ex2.trans ex4) hid0)
    (transfer_aggr (ob := eg0)).erase
  obtain ⟨ext7, ⟨rfl, -⟩⟩ := fri_fold2_refines (by omega)
    (repBitList_mono ((ex2_1.trans ex4).trans ext6) hid1)
    (transfer_aggr (ob := eg1)).erase
  -- beta4 = beta2 * beta2; final fold
  obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := emul2)).erase
  have eAll : Heap.Extends h m8 := ((eId0.trans ex2).trans ex4).trans (ext6.trans ext7)
  obtain ⟨ext8, hf4⟩ := fri_fold2_refines (by omega) (repBitList_mono eAll hid)
    (transfer_aggr (ob := ef4)).erase
  rw [friFold2_iter8_eq_friFold8 hlf hlen hbits hbeta h0 h1 h2 h3 h4 h5 h6 h7] at hf4
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, rfl, h0, h1, h2, h3, h4, h5, h6, h7, eAll.trans ext8, hf4⟩

/-! ### 4.4 `Pcs::eval_final_poly`, `Pcs::extract_log_arities`, `Pcs::obs_log_arities`, `Pcs::rollin` -/

private theorem cast_glAdd_F (a b : Nat) : ((glAdd a b : Nat) : F) = (a : F) + (b : F) :=
  WireBridge.cast_glAdd a b

private theorem cast_glMul_F (a b : Nat) : ((glMul a b : Nat) : F) = (a : F) * (b : F) :=
  WireBridge.cast_glMul a b

private theorem eval_final_poly_obs : ∀ (coeffs : ExtGlList) {x : Nat} {cp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepExtList h coeffs cp → Canon x →
    ObsFn NarrowRec.W "Pcs::eval_final_poly" [cp, natV x] h r h' cs →
    h' = h ∧ RepExt h' (evalFinalPoly coeffs x) r
  | coeffs, x, cp, r, h, h', cs, hcp, hx, ev => by
    rcases NarrowRec.Obs.«Pcs::eval_final_poly».obs ev with
      ⟨ld, hr, hh, -⟩ |
      ⟨xc, xrest, vacc, m1, cs1, vr0, vr1, vr2, m2, cs2, vm0, vc0, m3, cs3, va0, m4, cs4, vm1, vc1,
        m5, cs5, va1, m6, cs6, vm2, vc2, m7, cs7, va2, ld, erec, hr,
        pja0, em0, pjc0, ea0, pja1, em1, pjc1, ea1, pja2, em2, pjc2, ea2, hh, -⟩
    · rw [nName_ext] at ld
      rcases extList_inv hcp ld with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
      · subst hr hh
        exact ⟨rfl, by simp [evalFinalPoly, extV, extZero, natV],
          by simp [evalFinalPoly, extZero, ExtOk, Canon, p]⟩
      · simp at he
    · rw [nName_ext] at ld
      rcases extList_inv hcp ld with ⟨-, he⟩ | ⟨c, rest, q, rfl, he, hcok, hrest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨rfl, ⟨rfl, haccOk⟩⟩ := eval_final_poly_obs rest hrest hx erec
      obtain ⟨qa0, qa1, qa2⟩ := proj_extV (evalFinalPoly rest x)
      obtain ⟨qc0, qc1, qc2⟩ := proj_extV c
      rw [qa0] at pja0; rw [qa1] at pja1; rw [qa2] at pja2
      rw [qc0] at pjc0; rw [qc1] at pjc1; rw [qc2] at pjc2
      cases pja0; cases pja1; cases pja2; cases pjc0; cases pjc1; cases pjc2
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec (transfer_aggr (ob := em0)).erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_add_spec (transfer_aggr (ob := ea0)).erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec (transfer_aggr (ob := em1)).erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_add_spec (transfer_aggr (ob := ea1)).erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_mul_spec (transfer_aggr (ob := em2)).erase
      obtain ⟨rfl, rfl⟩ := MultiStarkSource.Aggregate.Field.gl_add_spec (transfer_aggr (ob := ea2)).erase
      subst hr hh
      refine ⟨rfl, ?_, extAdd_ok _ _⟩
      simp only [evalFinalPoly, extAdd, extScale, extV, natV, Value.tuple.injEq, List.cons.injEq,
        Value.field.injEq, and_true]
      refine ⟨?_, ?_, ?_⟩ <;>
        · rw [cast_glAdd_F, cast_glMul_F]; ring

private theorem extract_log_arities_obs : ∀ (steps : CommitPhaseMultiStepList) {maxLA : Nat}
    {sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepCommitStepList h steps sp → 1 ≤ maxLA → maxLA ≤ 3 →
    steps.toL.length < ProofDes.countBound →
    ObsFn NarrowRec.W "Pcs::extract_log_arities" [sp, natV maxLA] h r h' cs →
    Heap.Extends h h' ∧
      (∀ st ∈ steps.toL, 1 ≤ st.logArity ∧ st.logArity ≤ maxLA) ∧
      sumNatList (extractStepArities steps) ≤ maxLA * steps.toL.length ∧
      ∃ va, r = .tuple [va, natV (sumNatList (extractStepArities steps))] ∧
        RepNatList h' (extractStepArities steps) va
  | steps, maxLA, sp, r, h, h', cs, hsp, hmla1, hmla3, hlenB, ev => by
    rcases NarrowRec.Obs.«Pcs::extract_log_arities».obs ev with
      ⟨m1, ld, hr, hm1, hh, -⟩ |
      ⟨xrest, xla, xsib, xprf, vla, m1, cs1, vlt1, m2, cs2, vlt2, m3, cs3, vmla1, m4, cs4,
        xtail, xsum, vsum, m5, ld, etf, elt1, hlt1, opmla, elt2, hlt2, erec, hr, hm5, opsum, hh, -⟩
    · rw [nName_step] at ld
      rcases Refine.Pcs.repList_load hsp ld with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · cases steps with
        | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
        | nil =>
          subst hm1 hh hr
          refine ⟨Heap.Extends.snoc _ _, by simp [CommitPhaseMultiStepList.toL],
            by simp [extractStepArities, sumNatList],
            .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») h.length,
            by simp [extractStepArities, sumNatList, natV], ?_⟩
          unfold RepNatList; rw [fieldNodeEnum_eq, nName_field]; exact list_nil_snoc _ _ h
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rw [nName_step] at ld
      rcases Refine.Pcs.repList_load hsp ld with ⟨-, he⟩ | ⟨st', srest', hv, q, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases steps with
      | nil => simp [CommitPhaseMultiStepList.toL] at hx
      | cons st srest =>
        simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨a, pp, hv', hlaC, -, -⟩ := hst
        have hargs := construct_args hv'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        obtain ⟨rfl, rfl⟩ := Refine.Pcs.u8_to_field (transfer_aggr (ob := etf)).erase
        subst hlt1 hlt2
        have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
        rw [h0eq] at elt1
        obtain ⟨hpos, -, -, rfl⟩ := lt_one ((canon_iff 0).2 (by decide)) hlaC
          (transfer_aggr (ob := elt1))
        have hmla1Eq : vmla1 = natV (maxLA + 1) := by obtain rfl := add_eval opmla; simp [natV]
        subst hmla1Eq
        have hcMla1 : Canon (maxLA + 1) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨hle, -, -, rfl⟩ := lt_one hlaC hcMla1 (transfer_aggr (ob := elt2))
        have hlenRest : srest.toL.length < ProofDes.countBound := by
          simp [CommitPhaseMultiStepList.toL] at hlenB; omega
        obtain ⟨ext4, hall, hsumLe, va, hrecR, hva⟩ :=
          extract_log_arities_obs srest hrest hmla1 hmla3 hlenRest erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrecR
        obtain ⟨rfl, rfl⟩ := hrecR
        have hvsum : vsum = natV (sumNatList (extractStepArities (.cons st srest))) := by
          obtain rfl := add_eval opsum
          simp [extractStepArities, sumNatList, natV]
        subst hm5 hh hr hvsum
        refine ⟨ext4.trans (Heap.Extends.snoc _ _), fun s hs => ?_, ?_, _, rfl, ?_⟩
        · simp only [CommitPhaseMultiStepList.toL, List.mem_cons] at hs
          rcases hs with rfl | hs
          · omega
          · exact hall s hs
        · simp only [extractStepArities, sumNatList, CommitPhaseMultiStepList.toL, List.length_cons,
            Nat.mul_succ]
          omega
        · unfold RepNatList at hva ⊢
          rw [fieldNodeEnum_eq] at hva ⊢
          rw [nName_field]
          exact list_cons_snoc repNat_mono ⟨rfl, hlaC⟩ hva

private theorem word_u8 (la : Nat) (hla : la < 256) :
    (Value.tuple [natV la, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0] :
      SourceValue F) = u64V (u64BytesOfU32 la) := by
  have h1 : la / 256 = 0 := Nat.div_eq_of_lt hla
  have h0 : la % 256 = la := Nat.mod_eq_of_lt hla
  simp [u64V, u64BytesOfU32, natV, h0, h1]

private theorem obs_log_arities_narrow_obs : ∀ (steps : CommitPhaseMultiStepList) {inp : ByteList}
    {ip sp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    RepCommitStepList h steps sp → RepBytes h inp ip →
    (∀ st ∈ steps.toL, st.logArity < 256) →
    ObsFn NarrowRec.W "Pcs::obs_log_arities" [ip, sp] h r h' cs →
    Heap.Extends h h' ∧ RepBytes h' (obsLogArities inp steps) r
  | steps, inp, ip, sp, r, h, h', cs, hsp, hinp, h256, ev => by
    rcases NarrowRec.Obs.«Pcs::obs_log_arities».obs ev with
      ⟨ld, hr, hh, -⟩ | ⟨xrest, xla, xsib, xprf, cs1, vnext, m1, cs2, ld, esnoc, erec, -⟩
    · rw [nName_step] at ld
      rcases Refine.Pcs.repList_load hsp ld with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · cases steps with
        | nil => subst hr hh; exact ⟨Heap.Extends.refl _, hinp⟩
        | cons _ _ => simp [CommitPhaseMultiStepList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rw [nName_step] at ld
      rcases Refine.Pcs.repList_load hsp ld with ⟨-, he⟩ | ⟨st', srest', hv, q, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases steps with
      | nil => simp [CommitPhaseMultiStepList.toL] at hx
      | cons st srest =>
        simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx
        obtain ⟨rfl, rfl⟩ := hx
        have ha := construct_args he
        simp only [List.cons.injEq, and_true] at ha
        obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨a, pp, hv', -, -, -⟩ := hst
        have hargs := construct_args hv'
        simp only [List.cons.injEq, and_true] at hargs
        obtain ⟨rfl, rfl, rfl⟩ := hargs
        have hla256 : st.logArity < 256 := h256 st (by simp [CommitPhaseMultiStepList.toL])
        rw [word_u8 st.logArity hla256] at esnoc
        obtain ⟨ext1, hb1⟩ := Refine.StarkVerifier.snoc_b8_refines
          (Refine.Wire.u64Ok_ofU32 st.logArity) hinp (transfer_aggr (ob := esnoc))
        obtain ⟨ext2, hrec⟩ := obs_log_arities_narrow_obs srest
          (repCommitStepList_mono ext1 hrest) hb1
          (fun s hs => h256 s (by simp [CommitPhaseMultiStepList.toL, hs])) erec
        exact ⟨ext1.trans ext2, hrec⟩

private theorem rollin_narrow_obs {f beta : ExtGl} {lf la : Nat} {rb : RollBucketList}
    {rp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hf : ExtOk f) (hlf : Canon lf) (hrb : RepRollBucketList h rb rp)
    (ev : ObsFn NarrowRec.W "Pcs::rollin" [extV f, natV lf, extV (extExpPow2 beta la), rp] h r h' cs) :
    h' = h ∧ ∃ fv pv, r = .tuple [fv, pv] ∧
      RepExt h (rollinArity f lf la beta rb).folded fv ∧
      RepRollBucketList h (rollinArity f lf la beta rb).rest pv := by
  rcases NarrowRec.Obs.«Pcs::rollin».obs ev with
    ⟨ld, hr, hh, -⟩ |
    ⟨xrest, xh, xro, m1, cs1, vsub, vres, m3, cs3, vmul, m2, cs2, ld, opsub, eiz, hr, emul, eadd, hh, -⟩ |
    ⟨xrest, xh, xro, viz, m1, cs1, vsub, ld, opsub, eiz, hne, hr, hh, -⟩
  · rw [nName_roll] at ld
    rcases Refine.Pcs.repList_load hrb ld with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
    · cases rb with
      | nil => subst hr hh; exact ⟨rfl, _, _, rfl, ⟨rfl, hf⟩, hrb⟩
      | cons _ _ => simp [rollBucketsL] at hx
    · simp at he
  · rw [nName_roll] at ld
    rcases Refine.Pcs.repList_load hrb ld with ⟨-, he⟩ | ⟨b', brest', hv, q, hx, he, hb, hq⟩
    · simp at he
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    cases rb with
    | nil => simp [rollBucketsL] at hx
    | cons b rest =>
      simp only [rollBucketsL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨hv', hcb, hro⟩ := hb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain rfl := sub_eval opsub
      obtain ⟨e1, rfl⟩ := fields_is_zero_spec (transfer_aggr (ob := eiz)).erase
      have hz : ((b.height : F) - (lf : F)) = 0 := by
        by_contra hne'; simp [hne'] at e1
      have hbl : b.height = lf := natCast_inj hcb hlf (sub_eq_zero.1 hz)
      obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := emul)).erase
      obtain ⟨rfl, hadd⟩ := eg3_add_refines (transfer_aggr (ob := eadd)).erase
      subst hr hh
      have hm : rollinArity f lf la beta (.cons b rest) =
          { folded := extAdd f (extMul (extExpPow2 beta la) b.ro), rest := rest } := by
        simp [rollinArity, hbl]
      rw [hm]
      exact ⟨rfl, _, _, rfl, hadd, hq⟩
  · rw [nName_roll] at ld
    rcases Refine.Pcs.repList_load hrb ld with ⟨-, he⟩ | ⟨b', brest', hv, q, hx, he, hb, hq⟩
    · simp at he
    simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
    obtain ⟨rfl, rfl⟩ := he
    cases rb with
    | nil => simp [rollBucketsL] at hx
    | cons b rest =>
      simp only [rollBucketsL, List.cons.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨hv', hcb, hro⟩ := hb
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hv'
      obtain ⟨rfl, rfl⟩ := hv'
      obtain rfl := sub_eval opsub
      obtain ⟨rfl, rfl⟩ := fields_is_zero_spec (transfer_aggr (ob := eiz)).erase
      have hbl : b.height ≠ lf := by
        intro e; apply hne; rw [e, sub_self]; simp
      subst hr hh
      have hm : rollinArity f lf la beta (.cons b rest) = { folded := f, rest := .cons b rest } := by
        simp [rollinArity, hbl]
      rw [hm]
      exact ⟨rfl, _, _, rfl, ⟨rfl, hf⟩, hrb⟩

/-! ### 4.5 `Pcs::verify_query`, `Pcs::verify_one_query`, `Pcs::query_loop`, `Pcs::verify_commit_multi` -/

private theorem nRows_nil_snoc (m : Heap F) :
    RepU64ListList (m ++ [.construct NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>») m.length) := by
  rw [nName_u64L]; exact rows_nil_snoc m

private theorem nRows_cons_snoc {m : Heap F} {x : U64List} {xs : U64ListList} {hv tl : SourceValue F}
    (hx : RepU64List m x hv) (hxs : RepU64ListList m xs tl) :
    RepU64ListList (m ++ [.construct NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Cons" [hv, tl]])
      (.cons x xs)
      (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>») m.length) := by
  rw [nName_u64L]; exact rows_cons_snoc hx hxs

set_option maxHeartbeats 1200000 in
private theorem verify_query_narrow_obs (maxLA : Nat) (hmla1 : 1 ≤ maxLA) (hmla3 : maxLA ≤ 3) :
    ∀ (ops : ExtGlListList) {f : ExtGl} {betas : ExtGlList} {arities : NatList} {idx : BitList}
      {logCur logFinal : Nat} {rb : RollBucketList}
      {bp ap op ip rp r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    ExtOk f → RepExtList h betas bp → RepNatList h arities ap → RepExtListList h ops op →
    RepBitList h idx ip → RepRollBucketList h rb rp →
    Canon logFinal → logCur = logFinal + sumNatList arities → logCur ≤ 32 →
    bitListLen idx = logCur → (∀ b ∈ bitsL idx, b < 2) →
    (∀ a ∈ arities.toL, 1 ≤ a ∧ a ≤ maxLA) →
    ObsFn NarrowRec.W "Pcs::verify_query"
      [extV f, bp, ap, op, ip, natV logCur, rp, natV logFinal] h r h' cs →
    Heap.Extends h h' ∧
      (verifyQueryMulti f betas ops arities idx logCur rb logFinal maxLA).ok = 1 ∧
      ∃ fv bv rv, r = .tuple [fv, bv, rv] ∧
        RepExt h' (verifyQueryMulti f betas ops arities idx logCur rb logFinal maxLA).folded fv ∧
        RepBitList h' (verifyQueryMulti f betas ops arities idx logCur rb logFinal maxLA).remBits bv ∧
        RepU64ListList h' (verifyQueryMulti f betas ops arities idx logCur rb logFinal maxLA).rows rv
  | ops, f, betas, arities, idx, logCur, logFinal, rb, bp, ap, op, ip, rp, r, h, h', cs,
      hf, hbp, hap, hop, hip, hrp, hlf, hlc, h32, hidxLen, hidxBits, harB, ev => by
    rcases NarrowRec.Obs.«Pcs::verify_query».obs ev with
      ⟨viz, m1, cs1, vsub, m2, ldo, ldb, lda, opsub, eiz, hiz1, ldr, hr, hm2, hh, -⟩ |
      ⟨xsibs, xopr, xbeta, xbr, xla, xlar, m1, cs1, xevals, xf1, xbp, xidrest, xlf, m2, cs2,
        xf2, xror2, m3, cs3, xres, xfbits, xrows, m4, vflat, m5, cs5, ldo, ldb, lda, seg,
        eroll, erec, hr, hm4, eflat, hh, -⟩
    · rw [nName_extL] at ldo; rw [nName_ext] at ldb; rw [nName_field] at lda; rw [nName_roll] at ldr
      rcases Refine.Pcs.repList_load hop ldo with ⟨ho, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      swap; · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ops with | cons _ _ => simp [ExtGlListList.toL] at ho | nil =>
      rcases Refine.Pcs.repList_load hbp ldb with ⟨hb, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      swap; · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases betas with | cons _ _ => simp [ExtGlList.toL] at hb | nil =>
      rcases Refine.Pcs.repList_load hap lda with ⟨ha, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      swap; · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases arities with | cons _ _ => simp [NatList.toL] at ha | nil =>
      obtain rfl := sub_eval opsub
      subst hiz1
      obtain ⟨-, rfl⟩ := isZero_one (transfer_aggr (ob := eiz))
      rcases Refine.Pcs.repList_load hrp ldr with ⟨hrb', -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      swap; · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases rb with | cons _ _ => simp [rollBucketsL] at hrb' | nil =>
      simp only [sumNatList, Nat.add_zero] at hlc
      subst hlc hr hm2 hh
      refine ⟨Heap.Extends.snoc _ _, by simp [verifyQueryMulti], _, _, _, rfl,
        by simp [verifyQueryMulti]; exact ⟨rfl, hf⟩,
        by simp [verifyQueryMulti]; exact repBitList_mono (Heap.Extends.snoc _ _) hip,
        by simp [verifyQueryMulti]; exact nRows_nil_snoc _⟩
    · rw [nName_extL] at ldo; rw [nName_ext] at ldb; rw [nName_field] at lda
      rcases Refine.Pcs.repList_load hop ldo with ⟨-, he⟩ | ⟨_, _, _, _, ho, he, hsibR, hoprR⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases ops with | nil => simp [ExtGlListList.toL] at ho | cons sibs opRest =>
      simp only [ExtGlListList.toL, List.cons.injEq] at ho; obtain ⟨rfl, rfl⟩ := ho
      have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
      rcases Refine.Pcs.repList_load hbp ldb with ⟨-, he⟩ | ⟨_, _, _, _, hb, he, hbetaR, hbrR⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases betas with | nil => simp [ExtGlList.toL] at hb | cons beta betaRest =>
      simp only [ExtGlList.toL, List.cons.injEq] at hb; obtain ⟨rfl, rfl⟩ := hb
      have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, hbetaOk⟩ := hbetaR
      rcases Refine.Pcs.repList_load hap lda with ⟨-, he⟩ | ⟨_, _, _, _, har, he, hlaR, hlarR⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases arities with | nil => simp [NatList.toL] at har | cons la laRest =>
      simp only [NatList.toL, List.cons.injEq] at har; obtain ⟨rfl, rfl⟩ := har
      have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨rfl, hlaC⟩ := hlaR
      have hlaBounds : 1 ≤ la ∧ la ≤ maxLA := harB la (by simp [NatList.toL])
      have harRestB : ∀ a ∈ laRest.toL, 1 ≤ a ∧ a ≤ maxLA :=
        fun a ha => harB a (by simp [NatList.toL, ha])
      simp only [sumNatList] at hlc
      have hlcGe : la ≤ logCur := by omega
      -- Dispatch the 3 arity cases from `Seg_dkmgjlna`
      rcases seg with
        ⟨xb0, xd1, vlf, vevals, mA, csA, vf1, mB, csB, vbp, mC, csC,
          hla1V, ldi0, opsub, eins, efold, emul, hsegR, hsegH, -⟩ |
        ⟨xb0, xd1, xb1, xd2, vlf, vevals, mA, csA, vidx, y2b1, vf1, mB, csB, vb2, mC, csC,
          vb4, mD, csD, _, hla2V, ldi0, ldi1, opsub, opm2, opa1, eins, efold, em1, em2, hsegR, hsegH, -⟩ |
        ⟨xb0, xd1, xb1, xd2, xb2, xd3, vlf, vevals, mA, csA, vidx, x01, y4b2, y2b1, vf1, mB, csB,
          vb2, mC, csC, vb4, mD, csD, vb8, mE, csE, _, _, hla3V, ldi0, ldi1, ldi2, opsub,
          opm2, opa1, opm4, opa2, eins, efold, em1, em2, em3, hsegR, hsegH, -⟩
      · -- la = 1
        have hlaEq : la = 1 := natCast_inj hlaC ((canon_iff 1).2 (by decide)) (Value.field.inj hla1V)
        subst hlaEq hsegH
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsegR
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsegR
        rw [nName_field] at ldi0
        rcases Refine.Pcs.repList_load hip ldi0 with ⟨-, he⟩ | ⟨_, _, _, _, hi0, he, hb0R, hd1R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases idx with | nil => simp [bitsL] at hi0 | cons b0 d1 =>
        simp only [bitsL, List.cons.injEq] at hi0; obtain ⟨rfl, rfl⟩ := hi0
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, hb0C⟩ := hb0R
        have hb0Lt : b0 < 2 := hidxBits b0 (by simp [bitsL])
        have hd1Bits : ∀ b ∈ bitsL d1, b < 2 := fun b hb => hidxBits b (by simp [bitsL, hb])
        have hd1Len : bitListLen d1 = logCur - 1 := by simp [bitListLen] at hidxLen; omega
        have hxlf : xlf = natV (logCur - 1) := by
          obtain rfl := sub_eval opsub; simp [natV, Nat.cast_sub hlcGe]
        subst hxlf
        obtain ⟨extA, _, hlenIns, hevalsR⟩ := insert_at_obs b0 hb0C hf hsibR eins
        obtain ⟨e0, e1, hevalsEq, he0, he1, extB, ⟨rfl, hf1Ok⟩⟩ :=
          fri_fold2_list_obs (by omega) (repBitList_mono extA hd1R) hevalsR efold
        have hrecon := nInsertAt_recon2 hb0Lt hlenIns hevalsEq
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := emul)).erase
        have hbpEq : extMul beta beta = extExpPow2 beta 1 := rfl
        rw [hbpEq] at eroll
        have extAB := extA.trans extB
        have hlfC : Canon (logCur - 1) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨rfl, fv2, rv2, hrr2, ⟨rfl, hf2Ok⟩, hro2R⟩ :=
          rollin_narrow_obs hf1Ok hlfC (repRollBucketList_mono extAB hrp) eroll
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr2
        obtain ⟨rfl, rfl⟩ := hrr2
        obtain ⟨extRec, hokRec, fvr, bvr, rvr, hrecT, hfRes, hbRes, hrRes⟩ :=
          verify_query_narrow_obs maxLA hmla1 hmla3 opRest hf2Ok
            (repExtList_mono extAB hbrR) (repNatList_mono extAB hlarR)
            (repExtListList_mono extAB hoprR) (repBitList_mono extAB hd1R) hro2R
            hlf (by omega) (by omega) hd1Len hd1Bits harRestB erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrecT
        obtain ⟨rfl, rfl, rfl⟩ := hrecT
        obtain ⟨extFlat, hflatR⟩ := flatten_ext_list_obs _
          (repExtList_mono (extB.trans extRec) hevalsR) eflat
        subst hr hm4 hh
        have hflEq : nFlattenExtList (nInsertAt b0 f sibs) = flatten2 e0 e1 := by
          rw [hevalsEq]; rfl
        rw [hflEq] at hflatR
        have hvqm : verifyQueryMulti f (.cons beta betaRest) (.cons sibs opRest) (.cons 1 laRest)
            (.cons b0 d1) logCur rb logFinal maxLA =
            let f1 := friFold2 d1 (logCur - 1) beta e0 e1
            let ri := rollinArity f1 (logCur - 1) 1 beta rb
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest d1 (logCur - 1) ri.rest logFinal maxLA
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten2 e0 e1) recOut.rows } := by
          have h1 : ¬ (maxLA < 1) := by omega
          have h2 : ¬ (logCur < 1) := by omega
          simp [verifyQueryMulti, h1, h2, hrecon]
        rw [hvqm]
        exact ⟨extAB.trans (extRec.trans (extFlat.trans (Heap.Extends.snoc _ _))), hokRec,
          _, _, _, rfl,
          repExt_mono (extFlat.trans (Heap.Extends.snoc _ _)) hfRes,
          repBitList_mono (extFlat.trans (Heap.Extends.snoc _ _)) hbRes,
          nRows_cons_snoc hflatR (repU64ListList_mono extFlat hrRes)⟩
      · -- la = 2
        have hlaEq : la = 2 := natCast_inj hlaC ((canon_iff 2).2 (by decide)) (Value.field.inj hla2V)
        subst hlaEq hsegH
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsegR
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsegR
        rw [nName_field] at ldi0 ldi1
        rcases Refine.Pcs.repList_load hip ldi0 with ⟨-, he⟩ | ⟨_, _, _, _, hi0, he, hb0R, hd1R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases idx with | nil => simp [bitsL] at hi0 | cons b0 d1 =>
        simp only [bitsL, List.cons.injEq] at hi0; obtain ⟨rfl, rfl⟩ := hi0
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb0R
        rcases Refine.Pcs.repList_load hd1R ldi1 with ⟨-, he⟩ | ⟨_, _, _, _, hi1, he, hb1R, hd2R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases d1 with | nil => simp [bitsL] at hi1 | cons b1 d2 =>
        simp only [bitsL, List.cons.injEq] at hi1; obtain ⟨rfl, rfl⟩ := hi1
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb1R
        have hb0Lt : b0 < 2 := hidxBits b0 (by simp [bitsL])
        have hb1Lt : b1 < 2 := hidxBits b1 (by simp [bitsL])
        have hd2Bits : ∀ b ∈ bitsL d2, b < 2 := fun b hb => hidxBits b (by simp [bitsL, hb])
        have hd2Len : bitListLen d2 = logCur - 2 := by simp [bitListLen] at hidxLen; omega
        have hxlf : xlf = natV (logCur - 2) := by
          obtain rfl := sub_eval opsub; simp [natV, Nat.cast_sub hlcGe]
        have hvidx : vidx = natV (b0 + 2 * b1) := by
          obtain rfl := mul_eval opm2; obtain rfl := add_eval opa1; simp [natV]
        subst hxlf hvidx
        have hcIdx : Canon (b0 + 2 * b1) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨extA, _, hlenIns, hevalsR⟩ := insert_at_obs (b0 + 2 * b1) hcIdx hf hsibR eins
        obtain ⟨e0, e1, e2, e3, hevalsEq, he0, he1, he2, he3, extB, ⟨rfl, hf1Ok⟩⟩ :=
          fri_fold4_list_obs (by omega) hd2Len hd2Bits hbetaOk (repBitList_mono extA hd2R) hevalsR efold
        have hrecon := nInsertAt_recon4 hb0Lt hb1Lt hlenIns hevalsEq
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := em1)).erase
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := em2)).erase
        have hbpEq : extMul (extMul beta beta) (extMul beta beta) = extExpPow2 beta 2 := rfl
        rw [hbpEq] at eroll
        have extAB := extA.trans extB
        have hlfC : Canon (logCur - 2) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨rfl, fv2, rv2, hrr2, ⟨rfl, hf2Ok⟩, hro2R⟩ :=
          rollin_narrow_obs hf1Ok hlfC (repRollBucketList_mono extAB hrp) eroll
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr2
        obtain ⟨rfl, rfl⟩ := hrr2
        obtain ⟨extRec, hokRec, fvr, bvr, rvr, hrecT, hfRes, hbRes, hrRes⟩ :=
          verify_query_narrow_obs maxLA hmla1 hmla3 opRest hf2Ok
            (repExtList_mono extAB hbrR) (repNatList_mono extAB hlarR)
            (repExtListList_mono extAB hoprR) (repBitList_mono extAB hd2R) hro2R
            hlf (by omega) (by omega) hd2Len hd2Bits harRestB erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrecT
        obtain ⟨rfl, rfl, rfl⟩ := hrecT
        obtain ⟨extFlat, hflatR⟩ := flatten_ext_list_obs _
          (repExtList_mono (extB.trans extRec) hevalsR) eflat
        subst hr hm4 hh
        have hflEq : nFlattenExtList (nInsertAt (b0 + 2 * b1) f sibs) = flatten4 e0 e1 e2 e3 := by
          rw [hevalsEq]; rfl
        rw [hflEq] at hflatR
        have hvqm : verifyQueryMulti f (.cons beta betaRest) (.cons sibs opRest) (.cons 2 laRest)
            (.cons b0 (.cons b1 d2)) logCur rb logFinal maxLA =
            let f1 := friFold4 d2 (logCur - 2) beta e0 e1 e2 e3
            let ri := rollinArity f1 (logCur - 2) 2 beta rb
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest d2 (logCur - 2) ri.rest logFinal maxLA
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten4 e0 e1 e2 e3) recOut.rows } := by
          have h1 : ¬ (maxLA < 2) := by omega
          have h2 : ¬ (logCur < 2) := by omega
          simp [verifyQueryMulti, h1, h2, hrecon]
        rw [hvqm]
        exact ⟨extAB.trans (extRec.trans (extFlat.trans (Heap.Extends.snoc _ _))), hokRec,
          _, _, _, rfl,
          repExt_mono (extFlat.trans (Heap.Extends.snoc _ _)) hfRes,
          repBitList_mono (extFlat.trans (Heap.Extends.snoc _ _)) hbRes,
          nRows_cons_snoc hflatR (repU64ListList_mono extFlat hrRes)⟩
      · -- la = 3
        have hlaEq : la = 3 := natCast_inj hlaC ((canon_iff 3).2 (by decide)) (Value.field.inj hla3V)
        subst hlaEq hsegH
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hsegR
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsegR
        rw [nName_field] at ldi0 ldi1 ldi2
        rcases Refine.Pcs.repList_load hip ldi0 with ⟨-, he⟩ | ⟨_, _, _, _, hi0, he, hb0R, hd1R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases idx with | nil => simp [bitsL] at hi0 | cons b0 d1 =>
        simp only [bitsL, List.cons.injEq] at hi0; obtain ⟨rfl, rfl⟩ := hi0
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb0R
        rcases Refine.Pcs.repList_load hd1R ldi1 with ⟨-, he⟩ | ⟨_, _, _, _, hi1, he, hb1R, hd2R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases d1 with | nil => simp [bitsL] at hi1 | cons b1 d2 =>
        simp only [bitsL, List.cons.injEq] at hi1; obtain ⟨rfl, rfl⟩ := hi1
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb1R
        rcases Refine.Pcs.repList_load hd2R ldi2 with ⟨-, he⟩ | ⟨_, _, _, _, hi2, he, hb2R, hd3R⟩
        · exact absurd (Value.construct.inj he).2.1 (by decide)
        cases d2 with | nil => simp [bitsL] at hi2 | cons b2 d3 =>
        simp only [bitsL, List.cons.injEq] at hi2; obtain ⟨rfl, rfl⟩ := hi2
        have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
        obtain ⟨rfl, -⟩ := hb2R
        have hb0Lt : b0 < 2 := hidxBits b0 (by simp [bitsL])
        have hb1Lt : b1 < 2 := hidxBits b1 (by simp [bitsL])
        have hb2Lt : b2 < 2 := hidxBits b2 (by simp [bitsL])
        have hd3Bits : ∀ b ∈ bitsL d3, b < 2 := fun b hb => hidxBits b (by simp [bitsL, hb])
        have hd3Len : bitListLen d3 = logCur - 3 := by simp [bitListLen] at hidxLen; omega
        have hxlf : xlf = natV (logCur - 3) := by
          obtain rfl := sub_eval opsub; simp [natV, Nat.cast_sub hlcGe]
        have hvidx : vidx = natV (b0 + 2 * b1 + 4 * b2) := by
          obtain rfl := mul_eval opm2; obtain rfl := add_eval opa1
          obtain rfl := mul_eval opm4; obtain rfl := add_eval opa2
          simp [natV]
        subst hxlf hvidx
        have hcIdx : Canon (b0 + 2 * b1 + 4 * b2) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨extA, _, hlenIns, hevalsR⟩ := insert_at_obs (b0 + 2 * b1 + 4 * b2) hcIdx hf hsibR eins
        obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, hevalsEq, he0, he1, he2, he3, he4, he5, he6, he7,
          extB, ⟨rfl, hf1Ok⟩⟩ :=
          fri_fold8_obs (by omega) hd3Len hd3Bits hbetaOk (repBitList_mono extA hd3R) hevalsR efold
        have hrecon := nInsertAt_recon8 hb0Lt hb1Lt hb2Lt hlenIns hevalsEq
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := em1)).erase
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := em2)).erase
        obtain ⟨rfl, rfl, -⟩ := eg3_mul_refines (transfer_aggr (ob := em3)).erase
        have hbpEq : extMul (extMul (extMul beta beta) (extMul beta beta))
            (extMul (extMul beta beta) (extMul beta beta)) = extExpPow2 beta 3 := rfl
        rw [hbpEq] at eroll
        have extAB := extA.trans extB
        have hlfC : Canon (logCur - 3) := (canon_iff _).2 (by rw [glPrime_val]; omega)
        obtain ⟨rfl, fv2, rv2, hrr2, ⟨rfl, hf2Ok⟩, hro2R⟩ :=
          rollin_narrow_obs hf1Ok hlfC (repRollBucketList_mono extAB hrp) eroll
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr2
        obtain ⟨rfl, rfl⟩ := hrr2
        obtain ⟨extRec, hokRec, fvr, bvr, rvr, hrecT, hfRes, hbRes, hrRes⟩ :=
          verify_query_narrow_obs maxLA hmla1 hmla3 opRest hf2Ok
            (repExtList_mono extAB hbrR) (repNatList_mono extAB hlarR)
            (repExtListList_mono extAB hoprR) (repBitList_mono extAB hd3R) hro2R
            hlf (by omega) (by omega) hd3Len hd3Bits harRestB erec
        simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrecT
        obtain ⟨rfl, rfl, rfl⟩ := hrecT
        obtain ⟨extFlat, hflatR⟩ := flatten_ext_list_obs _
          (repExtList_mono (extB.trans extRec) hevalsR) eflat
        subst hr hm4 hh
        have hflEq : nFlattenExtList (nInsertAt (b0 + 2 * b1 + 4 * b2) f sibs) =
            flatten8 e0 e1 e2 e3 e4 e5 e6 e7 := by
          rw [hevalsEq]; rfl
        rw [hflEq] at hflatR
        have hvqm : verifyQueryMulti f (.cons beta betaRest) (.cons sibs opRest) (.cons 3 laRest)
            (.cons b0 (.cons b1 (.cons b2 d3))) logCur rb logFinal maxLA =
            let f1 := friFold8 d3 (logCur - 3) beta e0 e1 e2 e3 e4 e5 e6 e7
            let ri := rollinArity f1 (logCur - 3) 3 beta rb
            let recOut := verifyQueryMulti ri.folded betaRest opRest laRest d3 (logCur - 3) ri.rest logFinal maxLA
            { ok := recOut.ok, folded := recOut.folded, remBits := recOut.remBits
              rows := .cons (flatten8 e0 e1 e2 e3 e4 e5 e6 e7) recOut.rows } := by
          have h1 : ¬ (maxLA < 3) := by omega
          have h2 : ¬ (logCur < 3) := by omega
          simp [verifyQueryMulti, h1, h2, hrecon]
        rw [hvqm]
        exact ⟨extAB.trans (extRec.trans (extFlat.trans (Heap.Extends.snoc _ _))), hokRec,
          _, _, _, rfl,
          repExt_mono (extFlat.trans (Heap.Extends.snoc _ _)) hfRes,
          repBitList_mono (extFlat.trans (Heap.Extends.snoc _ _)) hbRes,
          nRows_cons_snoc hflatR (repU64ListList_mono extFlat hrRes)⟩

private theorem nExtEq_symm (a b : ExtGl) : extEq a b = 1 → extEq b a = 1 := fun h =>
  (WireBridge.toF3_eq_iff b a).1 ((WireBridge.toF3_eq_iff a b).2 h).symm

private theorem nOpenPrepBatch_props {bs : BucketList} {rows : U64ListList} {po : PreprocessedOpt}
    {pis : OptIdxList} {lds : NatList} {lb pin W : Nat} {ws : ExtGlList} {prevH : Nat}
    (hd : BucketsDesc prevH bs)
    (hW : ∀ rd, po = .somePreprocessed rd →
      ∀ row0 tail, (.cons row0 tail) ∈ rd.toL → extGlListLen row0 ≤ W)
    (h : (openPrepBatch bs rows po pis lds lb ws pin).ok = 1) :
    BucketsDesc prevH (openPrepBatch bs rows po pis lds lb ws pin).buckets ∧
      (∀ rd, po = .somePreprocessed rd →
        rows.toL.length ≤ lds.toL.length ∧ ∀ r ∈ rows.toL, r.toL.length ≤ W) := by
  cases po with
  | noPreprocessed =>
    simp only [openPrepBatch] at h ⊢
    exact ⟨hd, fun _ hc => by cases hc⟩
  | somePreprocessed rd =>
    simp only [openPrepBatch] at h ⊢
    by_cases hp : (pin == 1) = true
    · simp only [hp, ↓reduceIte] at h ⊢
      obtain ⟨hd', hl, hall⟩ := nOpenPrep3pt_props lds hd (hW rd rfl) h
      exact ⟨hd', fun rd' hEq => by cases hEq; exact ⟨hl, hall⟩⟩
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at h ⊢
      obtain ⟨hd', hl, hall⟩ := nOpenPrep_props lds hd (hW rd rfl) h
      exact ⟨hd', fun rd' hEq => by cases hEq; exact ⟨hl, hall⟩⟩

set_option maxHeartbeats 1200000 in
private theorem verify_one_query_narrow_obs {idxBits : BitList}
    {rowsS1 rowsS2 rowsQ rowsP : U64ListList} {qSibs : ExtGlListList} {arities : NatList}
    {initBuckets : BucketList} {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLA : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    {vi vr1 vr2 vrq vrp vqs vib vhi vcw vs1 vs2 vq vpo vpi vld vbet var vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hi : RepBitList h idxBits vi) (hr1 : RepU64ListList h rowsS1 vr1)
    (hr2 : RepU64ListList h rowsS2 vr2) (hrq : RepU64ListList h rowsQ vrq)
    (hrp : RepU64ListList h rowsP vrp) (hqs : RepExtListList h qSibs vqs)
    (hib : RepBucketList h initBuckets vib) (hhi : RepHeightInfoList h heightInfos vhi)
    (hcw : RepExtList h colWs vcw) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq)
    (hpo : RepPrep h prepOpt vpo) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hlb : logBlowup < 2 ^ 32)
    (hgC : Canon logGmax) (hlfC : Canon logFinal)
    (hbet : RepExtList h betas vbet) (har : RepNatList h arities var)
    (hfp : RepExtList h finalPoly vfp) (hpin : pinning = 0 ∨ pinning = 1) (hz0 : ExtOk z0)
    (hmla1 : 1 ≤ maxLA) (hmla3 : maxLA ≤ 3)
    (harB : ∀ a ∈ arities.toL, 1 ≤ a ∧ a ≤ maxLA)
    (hg32 : logGmax ≤ 32) (hgEq : logGmax = logFinal + sumNatList arities)
    (hidxLen : bitListLen idxBits = logGmax) (hidxBits : ∀ b ∈ bitsL idxBits, b < 2)
    (hdesc : BucketsDesc logGmax initBuckets)
    (hlds28 : logDegrees.toL.length < 2 ^ 28) (hWlt : pcsMaxW stage1 stage2 qOpened prepOpt < 2 ^ 32)
    (ev : ObsFn NarrowRec.W "Pcs::verify_one_query"
      [vi, vr1, vr2, vrq, vrp, vqs, vib, vhi, vcw, vs1, vs2, vq, vpo, vpi, vld, extV zeta,
        natV logBlowup, natV logGmax, natV logFinal, vbet, var, vfp, natV pinning, extV z0]
      h r h' cs) :
    Heap.Extends h h' ∧
      (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal maxLA
        betas finalPoly pinning z0).ok = 1 ∧
      RepU64ListList h' (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logFinal maxLA betas finalPoly pinning z0).rows r ∧
      Refine.Mmcs.LeafNative rowsS1 ∧ Refine.Mmcs.LeafNative rowsS2 ∧
      Refine.Mmcs.LeafNative rowsQ ∧
      (∀ rd, prepOpt = .somePreprocessed rd → Refine.Mmcs.LeafNative rowsP) := by
  have ext := ev.heap_extends
  obtain ⟨vb1, m1, cs1, vb2, m2, cs2, vb3, m3, cs3, vb4, m4, cs4, vrb, m5, cs5, xror, xh0, xfs,
    viz, m6, cs6, vsub, m7, cs7, xfolded, xfbits, xrows, vxfin, m8, cs8, vgen, vrev, m9, cs9,
    m10, cs10, mNil, vexp, m11, cs11, veq, m12, cs12, seg1, eb2, eqo, epb, efin, ldrb, opsub,
    eiz, hiz1, evq, egen, hmNil, erev, eexp, eeval, eeq, heq1, hr, hh, -⟩ :=
    NarrowRec.Obs.«Pcs::verify_one_query».obs ev
  obtain ⟨hWs1, hWs2, hWq, hWp⟩ := nPcsMaxW_bounds (s1 := stage1) (s2 := stage2) (qO := qOpened) (po := prepOpt)
  have hprod : logDegrees.toL.length * pcsMaxW stage1 stage2 qOpened prepOpt < 2 ^ 61 := by
    have h1 : logDegrees.toL.length * pcsMaxW stage1 stage2 qOpened prepOpt < 2 ^ 28 * 2 ^ 32 :=
      Nat.mul_lt_mul_of_lt_of_lt hlds28 hWlt
    omega
  set b1 := if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
  have hb1 : Heap.Extends h m1 ∧ b1.ok = 1 ∧ RepBucketList m1 b1.buckets vb1 ∧
      BucketsDesc logGmax b1.buckets ∧ Refine.Mmcs.LeafNative rowsS1 := by
    cases seg1 with
    | n0 _ hp0 eob _ =>
      have : pinning = 0 := by
        rcases hpin with rfl | rfl; rfl; exact absurd (Value.field.inj hp0) one_ne_zero
      subst this
      obtain ⟨e1, hok, hrep⟩ := open_batch_2pt_obs logDegrees hib hlb hld hr1 hs1 hcw
        (transfer_aggr (ob := eob))
      obtain ⟨hd1, hl1, hw1⟩ := nOpenBatch2pt_props logDegrees hdesc hWs1 hok
      exact ⟨e1, by simpa [b1] using hok, by simpa [b1] using hrep,
        by simpa [b1] using hd1, nLeafNative_of_bound hl1 hw1 hprod⟩
    | n1 _ hp0 hp1 eob _ =>
      have : pinning = 1 := by
        rcases hpin with rfl | rfl; exact absurd rfl hp0; rfl
      subst this
      obtain ⟨e1, hok, hrep⟩ := open_batch_3pt_obs logDegrees hib hlb hld hr1 hs1 hcw
        (transfer_aggr (ob := eob))
      obtain ⟨hd1, hl1, hw1⟩ := nOpenBatch3pt_props logDegrees hdesc hWs1 hok
      exact ⟨e1, by simpa [b1] using hok, by simpa [b1] using hrep,
        by simpa [b1] using hd1, nLeafNative_of_bound hl1 hw1 hprod⟩
  obtain ⟨e1, hb1ok, hb1R, hd1, hnat1⟩ := hb1
  obtain ⟨e2, hb2ok, hb2R⟩ := open_batch_2pt_obs logDegrees hb1R hlb (repU8List_mono e1 hld)
    (repU64ListList_mono e1 hr2) (repRound_mono e1 hs2) (repExtList_mono e1 hcw)
    (transfer_aggr (ob := eb2))
  obtain ⟨hd2, hl2, hw2⟩ := nOpenBatch2pt_props logDegrees hd1 hWs2 hb2ok
  have hnat2 := nLeafNative_of_bound hl2 hw2 hprod
  have e12 := e1.trans e2
  obtain ⟨e3, hb3ok, hb3R⟩ := open_quotient_obs logDegrees hb2R hlb (repU8List_mono e12 hld)
    (repU64ListList_mono e12 hrq) (repRound_mono e12 hq) (repExtList_mono e12 hcw)
    (transfer_aggr (ob := eqo))
  obtain ⟨hd3, hl3, hw3⟩ := nOpenQuotient_props logDegrees hd2 hWq hb3ok
  have hnat3 := nLeafNative_of_bound hl3 hw3 hprod
  have e13 := e12.trans e3
  obtain ⟨e4, hb4ok, hb4R⟩ := open_prep_batch_obs hb3R (repU64ListList_mono e13 hrp)
    (repPrep_mono e13 hpo) (repOptIdxList_mono e13 hpi) (repU8List_mono e13 hld) hlb
    (repExtList_mono e13 hcw) hpin (transfer_aggr (ob := epb))
  obtain ⟨hd4, hpProps⟩ := nOpenPrepBatch_props hd3 hWp hb4ok
  have hnatP : ∀ rd, prepOpt = .somePreprocessed rd → Refine.Mmcs.LeafNative rowsP := fun rd hrd =>
    let ⟨hlp, hwp⟩ := hpProps rd hrd
    nLeafNative_of_bound hlp hwp hprod
  have e14 := e13.trans e4
  obtain ⟨e5, hfinOk, hfinR⟩ := finalize_buckets_obs _ hb4R (repHeightInfoList_mono e14 hhi)
    (repBitList_mono e14 hi) hgC hlb hzeta hpin hz0 hd4 (transfer_aggr (ob := efin))
  have e15 := e14.trans e5
  rw [nName_roll] at ldrb
  rcases rollBucketList_inv hfinR ldrb with ⟨-, he⟩ | ⟨b0, roRest, wb0, qrb, hrbEq, he, hb0w, hroRestR⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨hwb0, hb0h, hb0ro⟩ := hb0w
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hwb0
  obtain ⟨rfl, rfl⟩ := hwb0
  obtain rfl := sub_eval opsub
  rw [hiz1] at eiz
  obtain ⟨hb0g, rfl⟩ := isZero_sub_one hb0h hgC (transfer_aggr (ob := eiz))
  obtain ⟨e7, hvqOk, fv, bv, rv, hvqr, ⟨rfl, -⟩, hvqBits, hvqRows⟩ :=
    verify_query_narrow_obs maxLA hmla1 hmla3 qSibs hb0ro
      (repExtList_mono e15 hbet) (repNatList_mono e15 har) (repExtListList_mono e15 hqs)
      (repBitList_mono e15 hi) hroRestR hlfC hgEq hg32 hidxLen hidxBits harB evq
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hvqr
  obtain ⟨rfl, rfl, rfl⟩ := hvqr
  obtain ⟨rfl, rfl, -⟩ := two_adic_gen_obs (by omega : logFinal ≤ 32) (transfer_aggr (ob := egen))
  subst hmNil
  have hnilB : RepBitList (m9 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m9.length) := by
    rw [nName_field]; exact bitList_store_nil m9
  obtain ⟨e10, hrevR⟩ := glist_rev_refines (repBitList_mono (Heap.Extends.snoc _ _) hvqBits)
    hnilB (transfer_aggr (ob := erev)).erase
  obtain ⟨rfl, ⟨rfl, hxfinC⟩⟩ := exp_by_bits_refines hrevR (transfer_aggr (ob := eexp)).erase
  have e7_10 : Heap.Extends m9 m8 := (Heap.Extends.snoc _ _).trans e10
  obtain ⟨rfl, ⟨rfl, -⟩⟩ := eval_final_poly_obs finalPoly
    (repExtList_mono (e15.trans (e7.trans e7_10)) hfp) hxfinC eeval
  obtain ⟨rfl, hrv, heqC⟩ := eg3_eq_refines (transfer_aggr (ob := eeq)).erase
  rw [heq1] at hrv
  have heqOne : extEq (evalFinalPoly finalPoly (glExpByBits (glTwoAdicGen logFinal)
      (bitListRevOnto (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
        maxLA).remBits .nil)))
      (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal maxLA).folded = 1 :=
    natCast_inj heqC (by unfold Canon p; show 1 < 18446744069414584321; omega)
      (by simpa using (Value.field.inj hrv).symm)
  have heqSym := nExtEq_symm _ _ heqOne
  subst hr hh
  have if10 : ∀ {α : Type} (a b : α), (if (1 : Nat) == 0 then a else b) = b := fun _ _ => rfl
  have ifFalse : ∀ {α : Type} (a b : α), (if false = true then a else b) = b := fun _ _ => rfl
  have hmir : verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets
      heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
      logGmax logFinal maxLA betas finalPoly pinning z0 =
      verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal maxLA := by
    unfold verifyOneQuery
    dsimp only
    rw [hb1ok, if10, hb2ok, if10, hb3ok, if10, hb4ok, if10, hfinOk, if10, hrbEq]
    dsimp only
    rw [hb0g, bne_self_eq_false, ifFalse, hvqOk, if10, heqSym]
    rfl
  rw [hmir]
  exact ⟨ext, hvqOk, repU64ListList_mono e7_10 hvqRows, hnat1, hnat2, hnat3, hnatP⟩

private theorem query_loop_narrow_obs : ∀ (indices : BitListList)
    {s1rows s2rows qrows prows : U64List3} {stepSibs : OpenedRound} {arities : NatList}
    {initBuckets : BucketList} {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLA : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    {v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 v12 v13 v14 v15 v16 v17 v18 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)},
    RepBitListList h indices v1 → RepU64List3 h s1rows v2 → RepU64List3 h s2rows v3 →
    RepU64List3 h qrows v4 → RepU64List3 h prows v5 → RepRound h stepSibs v6 →
    RepBucketList h initBuckets v7 → RepHeightInfoList h heightInfos v8 →
    RepExtList h colWs v9 → RepRound h stage1 v10 → RepRound h stage2 v11 →
    RepRound h qOpened v12 → RepPrep h prepOpt v13 → RepOptIdxList h prepIndices v14 →
    RepU8List h logDegrees v15 → ExtOk zeta → logBlowup < 2 ^ 32 → Canon logGmax →
    Canon logFinal → RepExtList h betas v16 → RepNatList h arities v17 →
    RepExtList h finalPoly v18 → (pinning = 0 ∨ pinning = 1) → ExtOk z0 →
    1 ≤ maxLA → maxLA ≤ 3 → (∀ a ∈ arities.toL, 1 ≤ a ∧ a ≤ maxLA) →
    logGmax ≤ 32 → logGmax = logFinal + sumNatList arities →
    (∀ bs ∈ bitssL indices, bitListLen bs = logGmax ∧ ∀ b ∈ bitsL bs, b < 2) →
    BucketsDesc logGmax initBuckets →
    logDegrees.toL.length < 2 ^ 28 → pcsMaxW stage1 stage2 qOpened prepOpt < 2 ^ 32 →
    ObsFn NarrowRec.W "Pcs::query_loop"
      [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, extV zeta,
        natV logBlowup, natV logGmax, natV logFinal, v16, v17, v18, natV pinning, extV z0]
      h r h' cs →
    Heap.Extends h h' ∧
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal maxLA
        betas finalPoly pinning z0).ok = 1 ∧
      RepU64List3 h' (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logFinal maxLA betas finalPoly pinning z0).allRows r ∧
      (∀ q ∈ s1rows.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ s2rows.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ qrows.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ rd, prepOpt = .somePreprocessed rd → ∀ q ∈ prows.toL, Refine.Mmcs.LeafNative q)
  | .nil, s1rows, s2rows, qrows, prows, stepSibs, arities, initBuckets, heightInfos, colWs,
      stage1, stage2, qOpened, prepOpt, prepIndices, logDegrees, zeta, logBlowup, logGmax,
      logFinal, maxLA, betas, finalPoly, pinning, z0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, v12, v13, v14, v15, v16, v17, v18, r, h, h', cs,
      h1, h2, h3, h4, h5, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, ev => by
    have ext := ev.heap_extends
    rcases NarrowRec.Obs.«Pcs::query_loop».obs ev with
      ⟨ldi, lds1, lds2, ldq, ldp, hr, hh, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ldi, -, -, -, -, -, -, -, -, -, -⟩
    · rw [nName_u64LL] at lds1 lds2 ldq ldp
      rcases u64List3_inv h2 lds1 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · rcases u64List3_inv h3 lds2 with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        · rcases u64List3_inv h4 ldq with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
          · rcases u64List3_inv h5 ldp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
            · subst hr hh
              refine ⟨ext, by simp [queryLoop], ?_,
                by simp [U64List3.toL], by simp [U64List3.toL], by simp [U64List3.toL],
                by simp [U64List3.toL]⟩
              simp only [queryLoop]; rw [nName_u64LL]; exact u64List3_store_nil' h
            · simp at he
          · simp at he
        · simp at he
      · simp at he
    · rw [nName_bitL] at ldi
      rcases bitListList_inv h1 ldi with ⟨-, he⟩ | ⟨_, _, _, _, hc, _, _⟩
      · simp at he
      · cases hc
  | .cons idxb irest, s1rows, s2rows, qrows, prows, stepSibs, arities, initBuckets, heightInfos,
      colWs, stage1, stage2, qOpened, prepOpt, prepIndices, logDegrees, zeta, logBlowup, logGmax,
      logFinal, maxLA, betas, finalPoly, pinning, z0, v1, v2, v3, v4, v5, v6, v7, v8, v9, v10,
      v11, v12, v13, v14, v15, v16, v17, v18, r, h, h', cs,
      h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hzeta, hlb, hgC, hlfC,
      h16, h17, h18, hpin, hz0, hmla1, hmla3, harB, hg32, hgEq, hidxEx, hdesc, hlds28, hWlt, ev => by
    have ext := ev.heap_extends
    rcases NarrowRec.Obs.«Pcs::query_loop».obs ev with
      ⟨ldi, -, -, -, -, -, -, -⟩ |
      ⟨xib, xir, xrs1, xs1r, xrs2, xs2r, xrq, xqr, m1, cs1, xrp, xpr, m2, cs2, xqs, xnss,
        vqout, m3, cs3, vrec, m4, cs4, ldi, lds1, lds2, ldq, segP, epeel, evoq, hr, hh, erec, -⟩
    · rw [nName_bitL] at ldi
      rcases bitListList_inv h1 ldi with ⟨hc, -⟩ | ⟨_, _, _, _, _, he, _⟩
      · cases hc
      · simp at he
    · rw [nName_bitL] at ldi; rw [nName_u64LL] at lds1 lds2 ldq
      rcases bitListList_inv h1 ldi with ⟨hc, -⟩ | ⟨idxb', irest', wib, qir, hEq, he, hibR, hirR⟩
      · cases hc
      cases hEq
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h2 lds1 with ⟨-, he⟩ | ⟨rS1, s1rest, ws1, qs1, rfl, he, hs1r, hs1rest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h3 lds2 with ⟨-, he⟩ | ⟨rS2, s2rest, ws2, qs2, rfl, he, hs2r, hs2rest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
      rcases u64List3_inv h4 ldq with ⟨-, he⟩ | ⟨rQ, qrest, wq, qq, rfl, he, hqr, hqrest⟩
      · simp at he
      simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he; obtain ⟨rfl, rfl⟩ := he
      have hps : ∃ (rowP : U64ListList) (restP : U64List3),
          Heap.Extends h m1 ∧ RepU64ListList m1 rowP xrp ∧ RepU64List3 m1 restP xpr ∧
          ((prepOpt = .noPreprocessed ∧ rowP = .nil ∧ restP = prows) ∨
           (∃ rd, prepOpt = .somePreprocessed rd ∧ prows = .cons rowP restP)) := by
        cases segP with
        | NoPreprocessed m0 hpo0 hres hm0 hm1 _ =>
          cases prepOpt with
          | noPreprocessed =>
            subst hm0 hm1
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
            obtain ⟨rfl, rfl⟩ := hres
            have e0 := Heap.Extends.snoc h
              (.construct NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<[Field; 8]>>» "Nil" [])
            refine ⟨.nil, prows, e0, ?_, repU64List3_mono e0 h5, .inl ⟨rfl, rfl, rfl⟩⟩
            rw [nName_u64L]; exact u64ListList_store_nil h
          | somePreprocessed _ =>
            obtain ⟨_, ha, -⟩ := h13; rw [ha] at hpo0; simp at hpo0
        | SomePreprocessed _ _ _ hne hpo1 ldp hres hm1 _ =>
          cases prepOpt with
          | noPreprocessed => exact absurd h13 (hne [] rfl)
          | somePreprocessed rd =>
            subst hm1
            simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
            obtain ⟨rfl, rfl⟩ := hres
            rw [nName_u64LL] at ldp
            rcases u64List3_inv h5 ldp with ⟨-, he⟩ | ⟨rp, rpr, wp, qp, rfl, he, hrpR, hrprR⟩
            · simp at he
            simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨rp, rpr, Heap.Extends.refl _, hrpR, hrprR, .inr ⟨rd, rfl, rfl⟩⟩
      obtain ⟨rowP, restP, e1, hrowPR, hrestPR, hpsCases⟩ := hps
      obtain ⟨e2, hpeelOk, -, -, qs, rs, hqrEq, hqsR, hremR⟩ :=
        peel_step_sibs_lens stepSibs (repRound_mono e1 h6) (transfer_aggr (ob := epeel))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hqrEq
      obtain ⟨rfl, rfl⟩ := hqrEq
      have e12 := e1.trans e2
      have hidxHead := hidxEx idxb (by simp [bitssL])
      have hidxTail : ∀ bs ∈ bitssL irest, bitListLen bs = logGmax ∧ ∀ b ∈ bitsL bs, b < 2 :=
        fun bs hbs => hidxEx bs (by simp [bitssL, hbs])
      obtain ⟨e3, hvoqOk, hvoqR, hnat1, hnat2, hnat3, hnatP⟩ := verify_one_query_narrow_obs
        (repBitList_mono e12 hibR) (repU64ListList_mono e12 hs1r)
        (repU64ListList_mono e12 hs2r) (repU64ListList_mono e12 hqr)
        (repU64ListList_mono e2 hrowPR) hqsR
        (repBucketList_mono e12 h7) (repHeightInfoList_mono e12 h8)
        (repExtList_mono e12 h9) (repRound_mono e12 h10) (repRound_mono e12 h11)
        (repRound_mono e12 h12) (repPrep_mono e12 h13) (repOptIdxList_mono e12 h14)
        (repU8List_mono e12 h15) hzeta hlb hgC hlfC
        (repExtList_mono e12 h16) (repNatList_mono e12 h17) (repExtList_mono e12 h18)
        hpin hz0 hmla1 hmla3 harB hg32 hgEq hidxHead.1 hidxHead.2 hdesc hlds28 hWlt evoq
      have e13 := e12.trans e3
      obtain ⟨e4, hrecOk, hrecR, ht1, ht2, ht3, htP⟩ := query_loop_narrow_obs irest
        (repBitListList_mono e13 hirR) (repU64List3_mono e13 hs1rest)
        (repU64List3_mono e13 hs2rest) (repU64List3_mono e13 hqrest)
        (repU64List3_mono (e2.trans e3) hrestPR) (repRound_mono e3 hremR)
        (repBucketList_mono e13 h7) (repHeightInfoList_mono e13 h8)
        (repExtList_mono e13 h9) (repRound_mono e13 h10) (repRound_mono e13 h11)
        (repRound_mono e13 h12) (repPrep_mono e13 h13) (repOptIdxList_mono e13 h14)
        (repU8List_mono e13 h15) hzeta hlb hgC hlfC
        (repExtList_mono e13 h16) (repNatList_mono e13 h17) (repExtList_mono e13 h18)
        hpin hz0 hmla1 hmla3 harB hg32 hgEq hidxTail hdesc hlds28 hWlt erec
      subst hr hh
      have if10 : ∀ {α : Type} (a b : α), (if (1 : Nat) == 0 then a else b) = b := fun _ _ => rfl
      have hqStep : queryLoop (.cons idxb irest) (.cons rS1 s1rest) (.cons rS2 s2rest)
          (.cons rQ qrest) prows stepSibs arities initBuckets heightInfos colWs stage1 stage2
          qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal maxLA betas
          finalPoly pinning z0 =
          let qOut := verifyOneQuery idxb rS1 rS2 rQ rowP (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees
            zeta logBlowup logGmax logFinal maxLA betas finalPoly pinning z0
          let tail := queryLoop irest s1rest s2rest qrest restP (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees
            zeta logBlowup logGmax logFinal maxLA betas finalPoly pinning z0
          { ok := tail.ok, allRows := .cons qOut.rows tail.allRows } := by
        rcases hpsCases with ⟨rfl, rfl, rfl⟩ | ⟨rd, rfl, rfl⟩
        · conv_lhs => unfold queryLoop
          dsimp only; rw [if10, hpeelOk, if10, hvoqOk, if10]
        · conv_lhs => unfold queryLoop
          dsimp only; rw [if10, hpeelOk, if10, hvoqOk, if10]
      rw [hqStep]
      refine ⟨ext, hrecOk, ?_,
        fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact hnat1; exact ht1 q hq,
        fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact hnat2; exact ht2 q hq,
        fun q hq => by rcases List.mem_cons.mp hq with rfl | hq; exact hnat3; exact ht3 q hq,
        fun rd hrd q hq => ?_⟩
      · rw [nName_u64LL]; exact u64List3_store_cons (repU64ListList_mono e4 hvoqR) hrecR
      · rcases hpsCases with ⟨h0, -, -⟩ | ⟨rd', hEq, rfl⟩
        · rw [h0] at hrd; cases hrd
        · rcases List.mem_cons.mp hq with rfl | hq
          · exact hnatP rd hrd
          · exact htP rd hrd q hq

private theorem verify_commit_multi_narrow_ok :
    ∀ (steps : CommitPhaseMultiStepList) {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList} {logCur maxLA : Nat} {v1 v2 v3 v4 r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)},
    RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
    RepBitListList h indices v4 → Canon logCur → 1 ≤ maxLA → maxLA ≤ 3 →
    comms.toL.length = steps.toL.length →
    sumNatList (extractStepArities steps) ≤ logCur →
    (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < p) →
    bitListListLen indices < p → IndicesShape 32 indices → RowsNarrow allRows →
    u64List3Len allRows < p → (∀ st ∈ steps.toL, Canon (digestBytesListLen st.openingProof)) →
    ObsFn NarrowRec.W "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur, natV maxLA] h r h' cs →
    FieldArgsBounded cs callBound →
    r = .field 1 → verifyCommitMulti steps comms allRows indices logCur maxLA = 1
  | .nil, comms, allRows, indices, logCur, maxLA, v1, v2, v3, v4, r, h, h', cs,
      hs, _, _, _, _, _, _, hcl, _, _, _, _, _, _, _, ev, _, _ => by
    rcases NarrowRec.Obs.«Pcs::verify_commit_multi».obs ev with
      ⟨_, _, _, _, ldS, -, -, -⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        ldS, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -⟩
    · cases comms with
      | nil => simp [verifyCommitMulti]
      | cons _ _ => simp [CommitPhaseMultiStepList.toL, MerkleCapList.toL] at hcl
    · rw [nName_step] at ldS
      rcases Refine.Pcs.repList_load hs ldS with ⟨-, he⟩ | ⟨_, _, _, _, hx, -, -, -⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      · simp [CommitPhaseMultiStepList.toL] at hx
  | .cons st srest, comms, allRows, indices, logCur, maxLA, v1, v2, v3, v4, r, h, h', cs,
      hs, hc, hr3, hi, hlc, hmla1, hmla3, hcl, hsumLe, hsibs, hil, hsh, hrn, hrc, hdg, ev, hb, hr1 => by
    rcases NarrowRec.Obs.«Pcs::verify_commit_multi».obs ev with
      ⟨_, _, _, _, ldS, -, -, -⟩ |
      ⟨xsr, xc, xcr, xla, xsibs, xproof, vla, m1, cs1, vlt1, m2, cs2, vlt2, m3, cs3, vmla1,
        vl1, vl2, m4, cs4, m5, cs5, vnext, m6, cs6, vlh, m7, cs7, xrr, xrem, vok, m8, cs8,
        mly, mml, cs9, ldS, ldC, etf, elt1, hlt1, opmla, elt2, hlt2, el1, el2, heq, ed, hsub,
        ep, hly, hml, em, hm1, erec, hcalls⟩
    · rw [nName_step] at ldS
      rcases Refine.Pcs.repList_load hs ldS with ⟨hx, -⟩ | ⟨_, _, _, _, -, he, -, -⟩
      · simp [CommitPhaseMultiStepList.toL] at hx
      · exact absurd (Value.construct.inj he).2.1 (by decide)
    · rw [nName_step] at ldS; rw [nName_cap] at ldC
      rcases Refine.Pcs.repList_load hs ldS with ⟨-, he⟩ | ⟨_, _, _, _, hx, he, hst, hrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      simp only [CommitPhaseMultiStepList.toL, List.cons.injEq] at hx; obtain ⟨rfl, rfl⟩ := hx
      have ha := construct_args he; simp only [List.cons.injEq, and_true] at ha; obtain ⟨rfl, rfl⟩ := ha
      obtain ⟨a, pp, hv', hlaC, hsib, hprf⟩ := hst
      have hargs := construct_args hv'; simp only [List.cons.injEq, and_true] at hargs
      obtain ⟨rfl, rfl, rfl⟩ := hargs
      rcases Refine.Pcs.repList_load hc ldC with ⟨-, he⟩ | ⟨_, _, _, _, hy, he', hcap, hcrest⟩
      · exact absurd (Value.construct.inj he).2.1 (by decide)
      cases comms with | nil => simp [MerkleCapList.toL] at hy | cons c crest =>
      simp only [MerkleCapList.toL, List.cons.injEq] at hy; obtain ⟨rfl, rfl⟩ := hy
      have ha' := construct_args he'; simp only [List.cons.injEq, and_true] at ha'; obtain ⟨rfl, rfl⟩ := ha'
      obtain ⟨rfl, rfl⟩ := Refine.Pcs.u8_to_field (transfer_aggr (ob := etf)).erase
      subst hlt1 hlt2
      have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
      rw [h0eq] at elt1
      obtain ⟨hlaPos, -, -, rfl⟩ := lt_one ((canon_iff 0).2 (by decide)) hlaC
        (transfer_aggr (ob := elt1))
      have hmla1Eq : vmla1 = natV (maxLA + 1) := by obtain rfl := add_eval opmla; simp [natV]
      subst hmla1Eq
      obtain ⟨hlaMax, -, -, rfl⟩ := lt_one hlaC ((canon_iff _).2 (by rw [glPrime_val]; omega))
        (transfer_aggr (ob := elt2))
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepExtList)
        (transfer_aggr_gen (name := "Lists::length") (targs := [listTy extTy]) (ob := el1))
        (by rw [← extListNode']; exact hsib)
      obtain ⟨rfl, rfl⟩ := length_spec (R := RepBitList)
        (transfer_aggr_gen (name := "Lists::length") (targs := [listTy .field]) (ob := el2))
        (by rw [← bitsListNode]; exact hi)
      have hsibl : extGlListListLen st.siblingValues = bitListListLen indices := by
        rw [← extssL_length, ← bitssL_length]
        apply cast_len_inj _ _ (Value.field.inj heq)
        · rw [extssL_length]; exact hsibs st (by simp [CommitPhaseMultiStepList.toL])
        · rw [bitssL_length]; exact hil
      obtain ⟨ext6, hnext⟩ := drop_index_bits_obs indices hlaC hi (transfer_aggr (ob := ed))
      have hlcGe : st.logArity ≤ logCur := by
        simp only [extractStepArities, sumNatList] at hsumLe; omega
      have hvlh : vlh = natV (logCur - st.logArity) := by
        obtain rfl := sub_eval hsub; simp [natV, Nat.cast_sub hlcGe]
      subst hvlh
      have hcan : Canon (logCur - st.logArity) :=
        (canon_iff _).2 (lt_of_le_of_lt (Nat.sub_le _ _) ((canon_iff _).1 hlc))
      obtain ⟨okp, ext7, rr, rm, hrr, hround, hremr⟩ :=
        peel_round_rows_obs allRows (repU64List3_mono ext6 hr3) (transfer_aggr (ob := ep))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrr
      obtain ⟨rfl, rfl⟩ := hrr
      subst hml hly
      have hlhs0 := list_cons_snoc (e := MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>»)
        repNat_mono (x := logCur - st.logArity) (hv := natV (logCur - st.logArity)) ⟨rfl, hcan⟩
        (list_nil_snoc _ RepNat m7)
      have e7 := (Heap.Extends.snoc m7 (.construct
        NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" [] : SourceValue F)).trans
        (Heap.Extends.snoc _ (.construct NarrowRec.Obs.Names.«Lists::Node<Field>»
          "Cons" [natV (logCur - st.logArity), .ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>»)
            m7.length] : SourceValue F))
      have hshN := dropIndexBits_shape st.logArity 32 indices hsh
      obtain ⟨hpl1, hpl2⟩ := peel_len allRows okp
      obtain ⟨hpn1, hpn2⟩ := peel_narrow allRows hrn
      have hilN : bitListListLen (dropIndexBits indices st.logArity) < p := by
        rw [dropIndexBits_len]; exact hil
      obtain ⟨ext8, hmv⟩ := mmcs_verify_multi_pcs
        (repMerkleCap_mono (ext6.trans (ext7.trans e7)) hcap)
        (repU64List3_mono e7 hround)
        (show RepNatList _ (.cons (logCur - st.logArity) .nil) _ by
          unfold RepNatList; rw [fieldNodeEnum_eq, nName_field]; exact hlhs0)
        (repBitListList_mono (ext7.trans e7) hnext)
        (repMerkleCap_mono (ext6.trans (ext7.trans e7)) hprf) hcan
        (leavesOk_of (le_refl 32) hshN hpn1)
        ⟨by rw [hpl1]; exact hrc, hilN, hdg st (by simp [CommitPhaseMultiStepList.toL])⟩
        (transfer_aggr (ob := em))
      have hmok := hmv hm1
      have hrec := verify_commit_multi_narrow_ok srest
        (repCommitStepList_mono (ext6.trans (ext7.trans (e7.trans ext8))) hrest)
        (repMerkleCapList_mono (ext6.trans (ext7.trans (e7.trans ext8))) hcrest)
        (repU64List3_mono (e7.trans ext8) hremr)
        (repBitListList_mono (ext7.trans (e7.trans ext8)) hnext) hcan hmla1 hmla3
        (by simpa [CommitPhaseMultiStepList.toL, MerkleCapList.toL] using hcl)
        (by simp only [extractStepArities, sumNatList] at hsumLe; omega)
        (fun s hs => hsibs s (by simp [CommitPhaseMultiStepList.toL, hs]))
        hilN hshN hpn2 (by rw [hpl2]; exact hrc)
        (fun s hs => hdg s (by simp [CommitPhaseMultiStepList.toL, hs]))
        erec (hb.mono fun c hc => by rw [hcalls]; simp [hc]) hr1
      have hne0 : ¬ (st.logArity = 0) := by omega
      have hleM : ¬ (maxLA < st.logArity) := by omega
      have hleC : ¬ (logCur < st.logArity) := by omega
      simp [verifyCommitMulti, hne0, hleM, hleC, hsibl, okp, hmok, hrec]

/-! ### 4.6 Multi-arity `Pcs::pcs_fri_verify` (`pcs_fri_verify_narrow_refinesF`) -/

local macro "sub%" hcl:ident : term =>
  `(fun c hc => by rw [$hcl:ident]; simp [hc])

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 4000 in
/-- **Lenient, self-contained multi-arity refinement of `Pcs::pcs_fri_verify` in `NarrowRec.W`**:
supports general `logFinalPolyLen ≤ 8` and `1 ≤ maxLogArity ≤ 3` (both inner and outer hops),
discharging `LeafNative` internally from `queryLoop` acceptance and `SampleBound fuel cs`. -/
theorem pcs_fri_verify_narrow_refinesF {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hlfp : logFinalPolyLen ≤ 8) (hmlaC : Canon maxLogArity)
    (hnq : Canon numQueries) (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32)
    (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound) (hsamp : SampleBound fuel cs)
    (ob : ObsFn NarrowRec.W "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV logFinalPolyLen, natV maxLogArity, natV numQueries,
        natV commitPowBits, natV queryPowBits, natV pinning, extV z0, vmp, vfp] h r h' cs) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyF fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning
          z0 = 1) := by
  have extAll := ob.heap_extends
  let L := pcsEntryLeaves
  obtain ⟨x_cpc, x_pw, x_io, x_cpo, x_fp, x_qpw, m1, cs1, s1v, pov, vlc, m2, cs2, vz1, m3, cs3,
    vsub1, vlpw, m4, cs4, vlio, v3pc, m5, cs5, m6, vpc', cs6, vz2, m7, cs7, vsub2, vlcpo, m8, cs8,
    vltm1, m8a, cs8a, vltm2, m8b, cs8b, vlfp, vpow2, m8c, cs8c, m8d, cs8d, m8e, cs8e,
    xarities, xtotred, vobs, m9, cs9, vro2, m10, cs10, vro1, m11, cs11, vpro, m12, cs12, m13,
    vin0, m14, cs14, vhs, m15, cs15, m16, vw0, m17, cs17, vw1, m18, cs18, vw2, m19, cs19, vw,
    m20, cs20, vmo, m21, cs21, vk1, m22, cs22, vk2, m23, cs23, m24, cs24, m25, vcol, vin1, vout1,
    m26, cs26, vopen, vin2, vout2, vcw, m27, cs27, vow, m28, cs28, m29, cs29, vbetas, vin3, vin4,
    m30, cs30, verow, m31, cs31, m32, vola, m33, cs33, m34, cs34, vin5, vout5, vlfh, vgmax, vlt,
    m35, cs35, vhf, m36, cs36, vidx, m37, cs37, io1, io2, io3, s1rows, s1proof, s2rows, s2proof,
    qrows, qproof, vhall, m38, cs38, vm1, m39, cs39, vm2, m40, cs40, vm3, m41, cs41, vprows, m42,
    cs42, vib, m43, cs43, vhi, m44, cs44, vss, m45, cs45, vfri, m46, cs46, cs47,
    hopeq, seg1, evLenC, evLenPw, opS1, evZ1, hz1, evLenIo, evPC, opA3, hio3, evLenCpo, opS2, evZ2,
    hz2, evLtM1, hltm1, evLtM2, hltm2, evLenFp, evPow2, hfpEq, evELA,
    hm13, evPO, evRO1, evRO2, evRO3, evCat, hm16, evCH, evW0, evW1, evW2, seg2,
    evMO, evK1, evK2, hm25, evS1, evS2, evTW1, evTW2, evB, hm32, evER, evCat2, evOLA, evPW,
    opLfh, opG, evLt, hlt1, evHF, hhf1, evSQ, ldio, ldio1, ldio2, evHA, evM1, hm1, evM2, hm2,
    evM3, hm3, seg3, evIB, evHI, evES, evQL, evVC, hcl⟩ :=
    NarrowRec.Obs.«Pcs::pcs_fri_verify».obs ob
  have bnd : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → FieldArgsBounded l callBound :=
    fun s => hb.mono s
  obtain ⟨a1, a2, a3, a4, a5, hopv, hcpcR, hpwR, hioR, hcpoR, hfpR, hqpwOk⟩ := hop
  rw [hopv] at hopeq
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hopeq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hopeq
  obtain ⟨wfS1, wfS2, wfQ, wfP, wfF, wfL⟩ := wf
  obtain ⟨wfC, wfW, wfIO, wfSt, wfFP, -⟩ := wfF
  -- 1. Pinned rounds (Seg_fjmkexac)
  have key : Heap.Extends h m1 ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      RepRound m1 (pinStage1 pinning stage1 mainPins) s1v ∧
      RepPrep m1 (pinPrep pinning prepOpt fixedPins) pov := by
    rcases seg1 with ⟨hp0, hres, rfl, rfl⟩ |
      ⟨v, m, cs', hp0, hp1, hpov, lfp, hres, evap, rfl, rfl⟩ |
      ⟨rd, v1, m1', cs1', v2, m2', cs2', hp0, hp1, hne, hpov, evap1, hres, evap2, rfl, rfl⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 0 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp0)
      subst this
      exact ⟨Heap.Extends.refl _, .inl rfl, by simp, by simpa [pinStage1] using hs1,
        by simpa [pinPrep] using hpo⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      cases prepOpt with
      | somePreprocessed rd =>
        obtain ⟨q', hq', -⟩ := hpo; rw [hq'] at hpov; simp at hpov
      | noPreprocessed =>
        rw [nName_extL] at lfp
        rcases extListList_inv hfp lfp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        swap; · simp at he
        obtain ⟨ext1, hok, hrep⟩ := L.appendPinRows hs1 hmp (transfer_aggr (ob := evap)) (bnd (sub% hcl))
        refine ⟨ext1, .inr rfl, fun _ => ⟨hok, rfl⟩, by simpa [pinStage1] using hrep, ?_⟩
        simpa [pinPrep, RepPrepOpt] using hpov
    · have : pinning = 1 := natCast_inj hpin (by simp [Canon, p]) (by simpa using Value.field.inj hp1)
      subst this
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      cases prepOpt with
      | noPreprocessed => exact absurd hpo (hne [] rfl)
      | somePreprocessed rr =>
        obtain ⟨q', hq', hrr⟩ := hpo
        rw [hq'] at hpov
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpov
        subst hpov
        obtain ⟨ext1, hok1, hrep1⟩ := L.appendPinRows hrr hfp (transfer_aggr (ob := evap1)) (bnd (sub% hcl))
        obtain ⟨ext2, hok2, hrep2⟩ := L.appendPinRows (repRound_mono ext1 hs1)
          (repExtListList_mono ext1 hmp) (transfer_aggr (ob := evap2)) (bnd (sub% hcl))
        refine ⟨ext1.trans ext2, .inr rfl, fun _ => ⟨hok2, hok1⟩,
          by simpa [pinStage1] using hrep2, ?_⟩
        simp only [pinPrep, ↓reduceIte]
        exact ⟨_, rfl, repRound_mono ext2 hrep1⟩
  obtain ⟨ext1, hpin01, hfit, hS1, hPO⟩ := key
  refine ⟨extAll, hpin01, hfit, ?_⟩
  intro hr1
  have hcpLt := wfC.1; rw [capsL_eq] at hcpLt
  have hpwLt := wfW.1
  have hioLt := wfIO.1; rw [openingsL_eq] at hioLt
  have hstLt := wfSt.1; rw [stepsL_eq] at hstLt
  have hfpLt := wfFP.1
  have hldLt := wfL.1
  have hldR : RepU8List h logDegrees vld := hld
  -- 2. Header lengths, max_log_arity ∈ [1, 3], final_poly.len == pow2(log_final_poly_len), extract_log_arities
  obtain ⟨rfl, rfl⟩ := length_at (listTy digestPTy) rfl
    (transfer_aggr_gen (name := "Lists::length") (targs := [listTy digestPTy]) (ob := evLenC))
    (repMerkleCapList_mono ext1 hcpcR)
  obtain ⟨rfl, rfl⟩ := length_at (.array .field 8) rfl
    (transfer_aggr_gen (name := "Lists::length") (targs := [.array .field 8]) (ob := evLenPw))
    (repU64List_mono ext1 hpwR)
  obtain rfl := sub_eval opS1
  subst hz1
  obtain ⟨hz1', rfl⟩ := isZero_one (transfer_aggr (ob := evZ1))
  have hpwEq := len_eq hpwLt hcpLt hz1'
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::BatchMultiOpening" []) rfl
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [.named "ProofDeserialize::BatchMultiOpening" []]) (ob := evLenIo))
    (repBatchOpeningList_mono ext1 hioR)
  obtain ⟨rfl, rfl⟩ := prep_count_refines hPO (transfer_aggr (ob := evPC))
  obtain rfl := add_eval opA3
  have hioEq : opening.inputOpenings.toL.length = 3 + prepCnt (pinPrep pinning prepOpt fixedPins) := by
    have hcl3 : prepCnt (pinPrep pinning prepOpt fixedPins) ≤ 1 := by unfold prepCnt; split <;> omega
    have hc : Canon (3 + prepCnt (pinPrep pinning prepOpt fixedPins)) := by
      unfold Canon p; show _ < 18446744069414584321; omega
    apply natCast_inj (lt_trans hioLt countBound_lt_p) hc
    have := Value.field.inj hio3; rw [this]; push_cast; rfl
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::CommitPhaseMultiStep" []) rfl
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [.named "ProofDeserialize::CommitPhaseMultiStep" []]) (ob := evLenCpo))
    (repCommitStepList_mono ext1 hcpoR)
  obtain rfl := sub_eval opS2
  subst hz2
  obtain ⟨hz2', rfl⟩ := isZero_one (transfer_aggr (ob := evZ2))
  have hcpoEq := len_eq hstLt hcpLt hz2'
  subst hltm1 hltm2
  have h0eq : (Value.field 0 : SourceValue F) = natV 0 := by simp [natV]
  have h4eq : (Value.field 4 : SourceValue F) = natV 4 := by simp [natV]
  rw [h0eq] at evLtM1
  rw [h4eq] at evLtM2
  obtain ⟨hmlaPos, -, -, rfl⟩ := lt_one ((canon_iff 0).2 (by decide)) hmlaC
    (transfer_aggr (ob := evLtM1))
  obtain ⟨hmlaLt4, -, -, rfl⟩ := lt_one hmlaC ((canon_iff 4).2 (by decide))
    (transfer_aggr (ob := evLtM2))
  obtain ⟨rfl, rfl⟩ := length_at extTy rfl
    (transfer_aggr_gen (name := "Lists::length") (targs := [extTy]) (ob := evLenFp))
    (repExtList_mono ext1 hfpR)
  have hlfpC : Canon logFinalPolyLen := (canon_iff _).2 (by rw [glPrime_val]; omega)
  obtain ⟨rfl, rfl⟩ := Refine.StarkVerifier.pow2_refines_b logFinalPolyLen hlfpC
    (transfer_aggr (ob := evPow2))
  have hpow2Lt : pow2NatExact logFinalPolyLen < p := by
    rw [Refine.StarkVerifier.pow2NatExact_eq]
    have : 2 ^ logFinalPolyLen ≤ 2 ^ 8 := Nat.pow_le_pow_right (by omega) hlfp
    unfold p; show _ < 18446744069414584321; omega
  have hfpLen : extGlListLen opening.finalPoly = pow2NatExact logFinalPolyLen := by
    have htoL : extGlListLen opening.finalPoly = opening.finalPoly.toL.length := by
      clear hfpEq; induction opening.finalPoly with
      | nil => rfl
      | cons _ rest ih => simp [extGlListLen, ExtGlList.toL, ih]; omega
    rw [htoL]
    exact natCast_inj (lt_trans (by rw [← Refine.StarkVerifier.extsL_toL]; exact hfpLt) countBound_lt_p)
      hpow2Lt (Value.field.inj hfpEq)
  obtain ⟨extELA, hstArB, hsumLeMla, varities, helaT, harR⟩ :=
    extract_log_arities_obs opening.commitPhaseOpenings (repCommitStepList_mono ext1 hcpoR)
      (by omega) (by omega) hstLt evELA
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at helaT
  obtain ⟨rfl, rfl⟩ := helaT
  have e8e := ext1.trans extELA
  -- 3. Opened values onto transcript & heights & widths
  subst hm13
  have e13 : Heap.Extends h (m8e ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []]) :=
    e8e.trans (Heap.Extends.snoc _ _)
  have hnil13 : RepBytes (m8e ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m8e.length) := by
    rw [nName_field]; exact bytes_nil m8e
  obtain ⟨x12, hpro⟩ := L.prepOnto (repPrep_mono (extELA.trans (Heap.Extends.snoc _ _)) hPO)
    hnil13 (transfer_aggr (ob := evPO)) (bnd (sub% hcl))
  obtain ⟨x11, hro1⟩ := L.roundOnto (repRound_mono (e13.trans x12) hq) hpro
    (transfer_aggr (ob := evRO1)) (bnd (sub% hcl))
  obtain ⟨x10, hro2⟩ := L.roundOnto (repRound_mono ((e13.trans x12).trans x11) hs2) hro1
    (transfer_aggr (ob := evRO2)) (bnd (sub% hcl))
  obtain ⟨x9, hro3⟩ := L.roundOnto
    (repRound_mono (((extELA.trans (Heap.Extends.snoc _ _)).trans x12).trans (x11.trans x10)) hS1)
    hro2 (transfer_aggr (ob := evRO3)) (bnd (sub% hcl))
  have e9 : Heap.Extends h m9 := (((e13.trans x12).trans x11).trans x10).trans x9
  obtain ⟨x14, hin0⟩ := concat_bytes
    (transfer_aggr_sym (name := "Lists::concat") (targs := [.field]) (ob := evCat))
    (RepBytes.mono e9 hin) hro3
  have e14 := e9.trans x14
  subst hm16
  have hnil16 : RepNatList (m14 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m14.length) := by
    rw [nName_field]; exact natList_store_nil m14
  obtain ⟨x15, hhs⟩ := collect_heights_desc_obs logBlowup hlb logDegrees
    (repU8List_mono (e14.trans (Heap.Extends.snoc _ _)) hldR) hnil16 (transfer_aggr (ob := evCH))
  have e15 := (e14.trans (Heap.Extends.snoc _ _)).trans x15
  rw [h0eq] at evW0 evMO
  have rows (r' : OpenedRound) (hw : ProofDes.OpenedRoundWf ProofDes.countBound r') :
      ∀ mat ∈ r'.toL, ∀ row ∈ mat.toL, extGlListLen row < p :=
    fun mat hm row hr => lt_trans (rows_lt hw mat hm row hr) countBound_lt_p
  have y8e : Heap.Extends m8e m9 := (((Heap.Extends.snoc _ _).trans x12).trans x11).trans x10 |>.trans x9
  have y9 : Heap.Extends m9 m15 := x14.trans ((Heap.Extends.snoc _ _).trans x15)
  have y1_15 := (extELA.trans y8e).trans y9
  obtain ⟨rfl, rfl, hw0⟩ := L.roundMaxWidth (repRound_mono y1_15 hS1)
    (by norm_num) (rows _ wfS1) (transfer_aggr (ob := evW0)) (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw1⟩ := L.roundMaxWidth (repRound_mono e15 hs2) hw0 (rows _ wfS2)
    (transfer_aggr (ob := evW1)) (bnd (sub% hcl))
  obtain ⟨rfl, rfl, hw2⟩ := L.roundMaxWidth (repRound_mono e15 hq) hw1 (rows _ wfQ)
    (transfer_aggr (ob := evW2)) (bnd (sub% hcl))
  have hW : vw = natV (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) ∧
      pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) < 2 ^ 32 ∧ m20 = m19 := by
    rcases prep_shape (repPrep_mono y1_15 hPO) with ⟨hP, hv⟩ | ⟨rd, a, hP, hv, hrd⟩
    · rw [hP]
      rcases seg2 with ⟨-, rfl, rfl, -⟩ | ⟨pr, cs', hne, hpo2, -, -⟩
      · exact ⟨rfl, hw2, rfl⟩
      · rw [hv] at hpo2; simp at hpo2
    · rw [hP] at wfP; rw [hP]
      rcases seg2 with ⟨hpo2, -, -, -⟩ | ⟨pr, cs', hne, hpo2, evw, hcs2⟩
      · rw [hv] at hpo2; simp at hpo2
      · rw [hv] at hpo2
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo2
        subst hpo2
        obtain ⟨rfl, rfl, hw3⟩ := L.roundMaxWidth hrd hw2 (rows _ wfP) (transfer_aggr (ob := evw))
          (bnd (fun c hc => by rw [hcl]; simp [hcs2, hc]))
        exact ⟨rfl, hw3, rfl⟩
  obtain ⟨rfl, hWlt, rfl⟩ := hW
  have hldLen : natListLen logDegrees < 2 ^ 56 := by rw [natListLen_toL]; exact hldLt
  obtain ⟨rfl, rfl, hmoLt⟩ := L.maxOpenings hhs hlb (repU8List_mono e15 hldR)
    (repPrep_mono y1_15 hPO) (repOptIdxList_mono e15 hpi)
    hpin01 (by norm_num) hldLen (transfer_aggr (ob := evMO)) (bnd (sub% hcl))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hWlt) (transfer_aggr (ob := evK1))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hmoLt) (transfer_aggr (ob := evK2))
  -- 4. Extract folding height bound < 33 BEFORE pcsCheckWitness
  have hlfhEq : vlfh = natV (logBlowup + logFinalPolyLen) := by
    obtain rfl := add_eval opLfh; simp [natV]
  subst hlfhEq
  have hgEq : vgmax = natV (sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen)) := by
    obtain rfl := add_eval opG; simp [natV]
  subst hgEq
  subst hlt1
  have h33 : (Value.field 33 : SourceValue F) = natV 33 := by simp [natV]
  rw [h33] at evLt
  have hgC : Canon (sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen)) := by
    unfold Canon p; show _ < 18446744069414584321
    have hmul3 : maxLogArity * opening.commitPhaseOpenings.toL.length ≤ 3 * ProofDes.countBound :=
      Nat.mul_le_mul (by omega) (Nat.le_of_lt hstLt)
    have hcb : ProofDes.countBound = 2 ^ 56 := rfl
    omega
  obtain ⟨hg33, -, -, hm35⟩ := lt_one hgC
    (by unfold Canon p; show 33 < 18446744069414584321; omega) (transfer_aggr (ob := evLt))
  -- 5. Lenient challenges via SampleBound
  subst hm25
  have hnil25 : RepBytes (m23 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m23.length) := by
    rw [nName_field]; exact bytes_nil m23
  obtain ⟨x24, hcolOk, hl60_1, hout1, vl, vi', vo', heq1, hcolR, hin1R, hout1R⟩ :=
    sample_ext_n_obsF (st := ⟨byteListAppend postZetaInput
        (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins)), .nil⟩) _
      (RepBytes.mono (((Heap.Extends.snoc _ _).trans x15).trans (Heap.Extends.snoc _ _)) hin0)
      hnil25 hobs (.inl rfl) (tnc_canon _) (hsamp.mono (sub% hcl)) (transfer_aggr (ob := evS1))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨x26, hopenOk, hl60_2, -, vl, vi', vo', heq2, hopenR, hin2R, hout2R⟩ :=
    sample_ext_n_obsF _ hin1R hout1R hl60_1 hout1 (tnc_canon _) (hsamp.mono (sub% hcl))
      (transfer_aggr (ob := evS2))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨x27, hcwR⟩ := L.tensorWeights (repExtList_mono x26 hcolR) hWlt
    (transfer_aggr (ob := evTW1)) (bnd (sub% hcl))
  obtain ⟨x28, hlowR⟩ := L.tensorWeights (repExtList_mono x27 hopenR) hmoLt
    (transfer_aggr (ob := evTW2)) (bnd (sub% hcl))
  have e28 : Heap.Extends h m28 :=
    (((e14.trans ((Heap.Extends.snoc _ _).trans x15)).trans (Heap.Extends.snoc _ _)).trans
      (x24.trans x26)).trans (x27.trans x28)
  have hlenW : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits := by
    rw [u64ListLen_toL, merkleCapListLen_toL, hpwEq]
  obtain ⟨x29, hbOk, hl60_3, vb, vi3, heq3, hbetR, hin3R⟩ := pcs_betas_obsF _
    (RepBytes.mono (x27.trans x28) hin2R) (repMerkleCapList_mono e28 hcpcR)
    (repU64List_mono e28 hpwR) hcb hlenW hl60_2 (hsamp.mono (sub% hcl)) (transfer_aggr (ob := evB))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq3
  obtain ⟨rfl, rfl⟩ := heq3
  have e29 := e28.trans x29
  subst hm32
  have hnil32 : RepBytes (m29 ++ [.construct NarrowRec.Obs.Names.«Lists::Node<Field>» "Nil" []])
      .nil (.ptr (.enum NarrowRec.Obs.Names.«Lists::Node<Field>») m29.length) := by
    rw [nName_field]; exact bytes_nil m29
  obtain ⟨x31, hrowR⟩ := L.extRowOnto
    (repExtList_mono (e29.trans (Heap.Extends.snoc _ _)) hfpR) hnil32
    (transfer_aggr (ob := evER)) (bnd (sub% hcl))
  obtain ⟨x30, hin4R⟩ := concat_bytes
    (transfer_aggr_sym (name := "Lists::concat") (targs := [.field]) (ob := evCat2))
    (RepBytes.mono ((Heap.Extends.snoc _ _).trans x31) hin3R) hrowR
  have e30 := ((e29.trans (Heap.Extends.snoc _ _)).trans x31).trans x30
  have hst256 : ∀ st ∈ opening.commitPhaseOpenings.toL, st.logArity < 256 := fun st hst => by
    have := hstArB st hst; omega
  obtain ⟨x33, holaR⟩ := obs_log_arities_narrow_obs opening.commitPhaseOpenings
    (repCommitStepList_mono e30 hcpoR) hin4R hst256 evOLA
  have harPos : ∀ a ∈ (extractStepArities opening.commitPhaseOpenings).toL, 1 ≤ a ∧ a ≤ maxLogArity := by
    have hmem : ∀ (steps : CommitPhaseMultiStepList) {a : Nat},
        a ∈ (extractStepArities steps).toL → ∃ st ∈ steps.toL, st.logArity = a := by
      intro steps; induction steps with
      | nil => intro _ ha; simp [extractStepArities, NatList.toL] at ha
      | cons st rest ih =>
        intro a ha
        simp only [extractStepArities, NatList.toL, List.mem_cons] at ha
        rcases ha with rfl | ha
        · exact ⟨st, by simp [CommitPhaseMultiStepList.toL], rfl⟩
        · obtain ⟨s, hs, rfl⟩ := ih ha
          exact ⟨s, by simp [CommitPhaseMultiStepList.toL, hs], rfl⟩
    intro a ha
    obtain ⟨st, hst, rfl⟩ := hmem _ ha
    exact hstArB st hst
  have hstepsLe : opening.commitPhaseOpenings.toL.length ≤
      sumNatList (extractStepArities opening.commitPhaseOpenings) :=
    steps_len_le_sumNatList _ (fun a ha => (harPos a ha).1)
  have hpow2Le : pow2NatExact logFinalPolyLen ≤ 256 := by
    rw [Refine.StarkVerifier.pow2NatExact_eq]
    exact Nat.pow_le_pow_right (by omega) hlfp
  obtain ⟨x34, hqOk, vi5, vo5, heq4, hin5R, hout5R, hlen5⟩ := L.pcsCheckWitness holaR hqpwOk hqb
    (by
      rw [byteListLen_obsLogArities, CompressWrapSpec.byteListLen_append, byteListLen_extRowOnto',
        byteListLen, hfpLen]
      omega)
    (transfer_aggr (ob := evPW)) (bnd (sub% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq4
  obtain ⟨rfl, rfl⟩ := heq4
  have e34 := (e30.trans x33).trans x34
  subst hm35
  rw [hnc] at evHF
  obtain ⟨rfl, rfl⟩ := heights_fit_obs logBlowup _ hlb (by omega) logDegrees
    (repU8List_mono e34 hldR) (lt_trans (by rw [natListLen_toL]; exact hldLt) countBound_lt_p)
    (transfer_aggr (ob := evHF))
  have hfit1 : heightsFit logDegrees logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen)) = 1 := by
    have hle := heightsFit_le logDegrees logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen))
    exact natCast_inj (by unfold Canon p; show _ < 18446744069414584321; omega)
      (by unfold Canon p; show 1 < 18446744069414584321; omega)
      (by simpa using Value.field.inj hhf1)
  obtain ⟨x37, hidxR⟩ := L.sampleQueryIndices hin5R hout5R hlen5 hnq (by omega)
    (transfer_aggr (ob := evSQ)) (bnd (sub% hcl))
  have e37 := e34.trans x37
  rw [nName_bo] at ldio ldio1 ldio2
  obtain ⟨bo1, io1', hioE, hbo1, hio1R⟩ := batchOpenings_cons (repBatchOpeningList_mono e37 hioR) ldio
  obtain ⟨bo2, io2', rfl, hbo2, hio2R⟩ := batchOpenings_cons hio1R ldio1
  obtain ⟨bo3, io3', rfl, hbo3, hio3R⟩ := batchOpenings_cons hio2R ldio2
  obtain ⟨hr1R, hp1R⟩ := batchOpening_mk hbo1
  obtain ⟨hr2R, hp2R⟩ := batchOpening_mk hbo2
  obtain ⟨hr3R, hp3R⟩ := batchOpening_mk hbo3
  have hg32 : sumNatList (extractStepArities opening.commitPhaseOpenings) +
      (logBlowup + logFinalPolyLen) ≤ 32 := by omega
  have hioWf : ∀ bo ∈ opening.inputOpenings.toL, ProofDes.BatchOpeningWf ProofDes.countBound bo :=
    fun bo hbo => wfIO.2 bo (by rw [openingsL_eq]; exact hbo)
  have hmem1 : bo1 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem2 : bo2 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem3 : bo3 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  obtain ⟨x38, hallR⟩ := heights_all_obs logBlowup hlb logDegrees (repU8List_mono e37 hldR)
    (transfer_aggr (ob := evHA))
  have x39 : Heap.Extends m38 m39 := evM1.heap_extends
  have x40 : Heap.Extends m39 m40 := evM2.heap_extends
  have x41 : Heap.Extends m40 m41 := evM3.heap_extends
  have e41 : Heap.Extends h m41 := (((e37.trans x38).trans x39).trans x40).trans x41
  have x3741 : Heap.Extends m37 m41 := ((x38.trans x39).trans x40).trans x41
  have hfitAll := heightsFit_one logDegrees logBlowup _ hfit1
  -- 6. Preprocessed opening segment (Seg_weuyfewo), deferring MMCS verification until LeafNative is proved
  let indices := sampleQueryIndices
    (pcsCheckWitness (obsLogArities (byteListAppend (pcsBetasF fuel (sampleExtNF fuel (sampleExtNF fuel
      ⟨byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)), .nil⟩
      (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)))).state
      (tensorNumChallenges (maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil)
        logBlowup logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0))).state.input
      opening.commitPhaseCommits opening.commitPowWitnesses commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings)
      opening.queryPowWitness queryPowBits).state
    numQueries (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen))
  have hprepPre : ∃ prowsV : U64List3, RepU64List3 m42 prowsV vprows ∧ Heap.Extends m41 m42 ∧
      ((∀ rd, pinPrep pinning prepOpt fixedPins = .somePreprocessed rd →
          ∀ q ∈ prowsV.toL, Refine.Mmcs.LeafNative q) →
        PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV (fun boP =>
          mmcsVerifyMulti prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) -
                heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
            boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1)) := by
    rcases seg3 with ⟨hpo3, ld3, rfl, rfl, -⟩ |
      ⟨rd, io4, pr, pproof, vhp, ma, csa, vhm, mb, csb, vpidx, mc, csc, vsub, vmm, md, csd, hne,
        hpo3, ld3, ld4, evhp, evhm, opP, evdrop, evmm, hmm, rfl, rfl, hcs3⟩
    · refine ⟨.nil, ?_, Heap.Extends.snoc _ _, fun _ => ?_⟩
      · rw [nName_u64LL]; exact u64List3_store_nil m41
      · rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
        · rw [hP]; rw [nName_bo] at ld3
          exact ⟨batchOpenings_nil (repBatchOpeningList_mono x3741 hio3R) ld3, rfl⟩
        · rw [hv] at hpo3; simp at hpo3
    · rcases prep_shape hPO with ⟨-, hv⟩ | ⟨rd', a, hP, -, -⟩
      · exact absurd hv (hne [] rfl)
      · rw [nName_bo] at ld3 ld4
        obtain ⟨boP, io4', rfl, hboP, hio4R⟩ := batchOpenings_cons (repBatchOpeningList_mono x3741 hio3R) ld3
        have := batchOpenings_nil hio4R ld4; subst this
        obtain ⟨hrPR, hpPR⟩ := batchOpening_mk hboP
        obtain ⟨xa, hphR⟩ := heights_prep_obs logBlowup hlb logDegrees (repU8List_mono e41 hldR)
          (repOptIdxList_mono e41 hpi) (transfer_aggr (ob := evhp))
        obtain ⟨rfl, hmC, rfl⟩ := heights_max_obs _ hphR (transfer_aggr (ob := evhm))
        have hmle : heightsMax (heightsPrep logDegrees logBlowup prepIndices) ≤
            sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + logFinalPolyLen) := by
          apply Refine.Pcs.heightsMax_le; intro x hx
          obtain ⟨ld, hld', rfl⟩ := mem_heightsPrep _ _ _ x hx
          exact hfitAll ld hld'
        obtain rfl := sub_eval opP
        have hsubN : (Value.field (((sumNatList (extractStepArities opening.commitPhaseOpenings) +
            (logBlowup + logFinalPolyLen) : Nat) : F) -
            ((heightsMax (heightsPrep logDegrees logBlowup prepIndices) : Nat) : F)) : SourceValue F) =
            natV (sumNatList (extractStepArities opening.commitPhaseOpenings) +
              (logBlowup + logFinalPolyLen) -
              heightsMax (heightsPrep logDegrees logBlowup prepIndices)) := by
          simp only [natV, Nat.cast_sub hmle]
        rw [hsubN] at evdrop
        obtain ⟨xc, hdropR⟩ := L.dropIndexBits (repBitListList_mono (x3741.trans xa) hidxR)
          (by unfold Canon p at hgC ⊢; omega) (transfer_aggr (ob := evdrop))
          (bnd (fun c hc => by rw [hcl]; simp [hcs3, hc]))
        have xd : Heap.Extends mc m42 := evmm.heap_extends
        refine ⟨boP.openedValues, repU64List3_mono ((xa.trans xc).trans xd) hrPR,
          (xa.trans xc).trans xd, fun hnatP => ?_⟩
        have hmemP : boP ∈ opening.inputOpenings.toL := by
          rw [hioE]; simp [BatchMultiOpeningList.toL]
        obtain ⟨-, hmmP⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e41.trans xa).trans xc) hpc)
          (repU64List3_mono (xa.trans xc) hrPR) (repNatList_mono xc hphR) hdropR
          (repMerkleCap_mono (xa.trans xc) hpPR) hmC
          (leavesOk_of hg32 (dropIndexBits_shape _ _ _ (sampleQueryIndices_shape numQueries _ _))
            (hnatP rd' hP))
          ⟨(batchOpening_lens (hioWf boP hmemP)).1,
            by rw [dropIndexBits_len, sampleQueryIndices_len]; exact hnq,
            (batchOpening_lens (hioWf boP hmemP)).2⟩ (transfer_aggr (ob := evmm))
        rw [hP]
        exact ⟨boP, rfl, rfl, hmmP hmm⟩
  obtain ⟨prowsV, hprowsR, x42, hprepFn⟩ := hprepPre
  have e42 := e41.trans x42
  have y29 : Heap.Extends m29 m42 := (Heap.Extends.snoc m29 _).trans x31 |>.trans x30
    |>.trans x33 |>.trans x34 |>.trans x37 |>.trans x3741 |>.trans x42
  have y28 : Heap.Extends m28 m42 := x29.trans y29
  have y15 : Heap.Extends m23 m42 := (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27
    |>.trans x28 |>.trans y28
  obtain ⟨x43, hibR⟩ := build_init_buckets_obs _ (repNatList_mono y15 hhs) (repExtList_mono y28 hlowR)
    (transfer_aggr (ob := evIB))
  have hhsB : ∀ x ∈ (collectHeightsDesc logDegrees logBlowup .nil).toL, logBlowup ≤ x ∧ x ≤ 32 := by
    intro x hx
    rcases mem_collectHeightsDesc _ _ _ x hx with h0 | ⟨ld, hld', rfl⟩
    · simp [NatList.toL] at h0
    · have := hfitAll ld hld'; omega
  obtain ⟨x44, hhiR⟩ := L.buildHeightInfos (repNatList_mono (y15.trans x43) hhs) hlb hzeta hhsB
    (transfer_aggr (ob := evHI)) (bnd (sub% hcl))
  obtain ⟨x45, hssR⟩ := L.extractStepSibs (repCommitStepList_mono ((e42.trans x43).trans x44) hcpoR)
    (transfer_aggr (ob := evES)) (bnd (sub% hcl))
  have y42 : Heap.Extends m42 m45 := (x43.trans x44).trans x45
  have y27 : Heap.Extends m27 m45 := (x28.trans y28).trans y42
  -- 7. Evaluate multi-arity `query_loop` FIRST to derive `LeafNative` for all opened batches!
  have hlds28 : logDegrees.toL.length < 2 ^ 28 := by rw [← natListLen_toL, ← hnc]; exact hnc28
  have hlfhC : Canon (logBlowup + logFinalPolyLen) := by unfold Canon p at hgC ⊢; omega
  have hidxEx : ∀ bs ∈ bitssL indices,
      bitListLen bs = sumNatList (extractStepArities opening.commitPhaseOpenings) +
        (logBlowup + logFinalPolyLen) ∧ ∀ b ∈ bitsL bs, b < 2 :=
    sampleQueryIndices_exact _ numQueries hg32
  have y8e_45 : Heap.Extends m8e m45 := (y8e.trans y9).trans (y15.trans y42)
  obtain ⟨x46, hqlOk, hfriR, hnat1, hnat2, hnat3, hnatP⟩ := query_loop_narrow_obs indices
    (repBitListList_mono (x3741.trans (x42.trans y42)) hidxR)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr1R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr2R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr3R)
    (repU64List3_mono y42 hprowsR) hssR (repBucketList_mono (x44.trans x45) hibR)
    (repHeightInfoList_mono x45 hhiR) (repExtList_mono y27 hcwR)
    (repRound_mono (y1_15.trans (y15.trans y42)) hS1)
    (repRound_mono (e42.trans y42) hs2) (repRound_mono (e42.trans y42) hq)
    (repPrep_mono (y1_15.trans (y15.trans y42)) hPO)
    (repOptIdxList_mono (e42.trans y42) hpi) (repU8List_mono (e42.trans y42) hldR) hzeta hlb
    hgC hlfhC (repExtList_mono (y29.trans y42) hbetR) (repNatList_mono y8e_45 harR)
    (repExtList_mono (e42.trans y42) hfpR) hpin01 hz0 (by omega) (by omega) harPos
    hg32 (by omega) hidxEx
    (bucketsDesc_buildInitBuckets _ _ _ (heightsDesc_collectHeightsDesc _ _ _ _ trivial hfitAll))
    hlds28 hWlt evQL
  -- 8. Discharge MMCS checks with the proved `LeafNative` bounds!
  obtain ⟨-, hmm1⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono (e37.trans x38) hs1c)
    (repU64List3_mono x38 hr1R) hallR (repBitListList_mono x38 hidxR) (repMerkleCap_mono x38 hp1R)
    hgC (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat1)
    ⟨(batchOpening_lens (hioWf bo1 hmem1)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo1 hmem1)).2⟩ (transfer_aggr (ob := evM1))
  obtain ⟨-, hmm2⟩ := mmcs_verify_multi_pcs (repMerkleCap_mono ((e37.trans x38).trans x39) hs2c)
    (repU64List3_mono (x38.trans x39) hr2R) (repNatList_mono x39 hallR)
    (repBitListList_mono (x38.trans x39) hidxR) (repMerkleCap_mono (x38.trans x39) hp2R)
    hgC (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat2)
    ⟨(batchOpening_lens (hioWf bo2 hmem2)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo2 hmem2)).2⟩ (transfer_aggr (ob := evM2))
  obtain ⟨-, hmm3⟩ := mmcs_verify_multi_pcs
    (repMerkleCap_mono (((e37.trans x38).trans x39).trans x40) hqc)
    (repU64List3_mono ((x38.trans x39).trans x40) hr3R) (repNatList_mono (x39.trans x40) hallR)
    (repBitListList_mono ((x38.trans x39).trans x40) hidxR)
    (repMerkleCap_mono ((x38.trans x39).trans x40) hp3R) hgC
    (leavesOk_of hg32 (sampleQueryIndices_shape numQueries _ _) hnat3)
    ⟨(batchOpening_lens (hioWf bo3 hmem3)).1, by rw [sampleQueryIndices_len]; exact hnq,
      (batchOpening_lens (hioWf bo3 hmem3)).2⟩ (transfer_aggr (ob := evM3))
  have hprepM := hprepFn hnatP
  -- 9. Multi-arity commit-phase Merkle checks
  have hstWf : ∀ st ∈ opening.commitPhaseOpenings.toL,
      ProofDes.CommitStepWf ProofDes.countBound st :=
    fun st hst => wfSt.2 st (by rw [stepsL_eq]; exact hst)
  have hvc := verify_commit_multi_narrow_ok opening.commitPhaseOpenings
    (repCommitStepList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpoR)
    (repMerkleCapList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpcR)
    hfriR (repBitListList_mono ((x3741.trans (x42.trans y42)).trans x46) hidxR) hgC
    (by omega) (by omega) hcpoEq.symm (by omega)
    (fun st hst => (commitStep_lens (hstWf st hst)).1)
    (by rw [sampleQueryIndices_len]; exact hnq)
    (indicesShape_mono hg32 (sampleQueryIndices_shape numQueries _ _))
    (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    (lt_of_le_of_lt (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2
      (by rw [sampleQueryIndices_len]; exact hnq))
    (fun st hst => (commitStep_lens (hstWf st hst)).2)
    evVC (bnd (sub% hcl)) hr1
  -- 10. Assemble `pcsFriVerifyF = 1`
  have hnR : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits := by
    rw [commitStepListLen_toL, merkleCapListLen_toL, hcpoEq]
  rw [hioE] at hioEq
  refine pcsFriVerifyF_multi_one (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3')
    (prows := prowsV) rfl rfl rfl rfl rfl hlenW ?_ hnR hfpLen hcolOk hopenOk hbOk hqOk hg33
    hfit1 hioE (hmm1 hm1) (hmm2 hm2) (hmm3 hm3) hprepM rfl ?_ ?_
  · rw [hioE, batchOpeningListLen_toL]; simpa [BatchMultiOpeningList.toL] using hioEq
  · simpa [indices, pcsMaxOpen, pcsMaxW, pcsObs] using hqlOk
  · simpa [indices, pcsMaxOpen, pcsMaxW, pcsObs] using hvc

/-! ## Section 5: `StarkVerifierOuterHop` refinement -/

section StarkVerifierOuterHop

open Refine.StarkVerifier
open Refine.ProofDes (headersL proofsL messagesL roundL extssL extsL digestsL countBound)

private theorem nRoundBounded_mono {a₁ a₂ b₁ b₂ c₁ c₂ : Nat} {r : OpenedRound}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (h : RoundBounded a₁ b₁ c₁ r) :
    RoundBounded a₂ b₂ c₂ r :=
  ⟨le_trans h.1 ha, fun m hm =>
    ⟨le_trans (h.2 m hm).1 hb, fun row hr => le_trans ((h.2 m hm).2 row hr) hc⟩⟩

private theorem nByteListLen_pointsOnto_le : ∀ (m : ExtGlListList) (tail : ByteList) {W : Nat},
    (∀ row ∈ m.toL, extGlListLen row ≤ W) →
    byteListLen (pointsOnto m tail) ≤ 24 * m.toL.length * W + byteListLen tail
  | .nil, _, _, _ => by simp [pointsOnto, ExtGlListList.toL]
  | .cons r rest, tail, W, hw => by
    simp only [pointsOnto, ExtGlListList.toL, List.length_cons, byteListLen_extRowOnto']
    have h1 := hw r (by simp [ExtGlListList.toL])
    have h2 := nByteListLen_pointsOnto_le rest tail (fun x hx => hw x (by simp [ExtGlListList.toL, hx]))
    have h3 : 24 * extGlListLen r ≤ 24 * W := Nat.mul_le_mul_left 24 h1
    have h4 : 24 * (rest.toL.length + 1) * W = 24 * W + 24 * rest.toL.length * W := by ring
    omega

private theorem nByteListLen_roundOnto_le : ∀ (r : OpenedRound) (tail : ByteList) {M R W : Nat},
    RoundBounded M R W r →
    byteListLen (roundOnto r tail) ≤ 24 * M * R * W + byteListLen tail
  | .nil, _, _, _, _, _ => by simp [roundOnto]
  | .cons m rest, tail, M, R, W, ⟨hM, hB⟩ => by
    cases M with
    | zero => simp [OpenedRound.toL] at hM
    | succ M' =>
      simp only [roundOnto]
      have hmB := hB m (by simp [OpenedRound.toL])
      have hrestB : RoundBounded M' R W rest :=
        ⟨by simp [OpenedRound.toL] at hM; omega, fun x hx => hB x (by simp [OpenedRound.toL, hx])⟩
      have h1 := nByteListLen_pointsOnto_le m (roundOnto rest tail) hmB.2
      have h2 := nByteListLen_roundOnto_le rest tail hrestB
      have h3 : 24 * m.toL.length * W ≤ 24 * R * W :=
        Nat.mul_le_mul_right W (Nat.mul_le_mul_left 24 hmB.1)
      have h4 : 24 * (M' + 1) * R * W = 24 * R * W + 24 * M' * R * W := by ring
      omega

private theorem nByteListLen_accsOnto : ∀ (accs : ExtGlList) (tail : ByteList),
    byteListLen (accsOnto accs tail) = 24 * accs.toL.length + byteListLen tail
  | .nil, _ => by simp [accsOnto, ExtGlList.toL]
  | .cons _ rest, tail => by
    simp only [accsOnto, ExtGlList.toL, List.length_cons, nByteListLen_accsOnto rest,
      CompressWrapSpec.byteListLen_u64BytesOnto]
    omega

private theorem nCircuitRowWeights_len : ∀ C : SysCircuitList,
    (circuitRowWeights C).toL.length = C.toL.length
  | .nil => rfl
  | .cons _ rest => by simp [circuitRowWeights, NatList.toL, SysCircuitList.toL, nCircuitRowWeights_len rest]

private theorem nNextPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    (nextPins N).toL.length < 2 ^ 16 ∧ ∀ row ∈ (nextPins N).toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil => exact ⟨by simp [nextPins, ExtGlListList.toL], fun _ h => by simp [nextPins, ExtGlListList.toL] at h⟩
  | cons p _ => exact hN p (by simp [OpenedRound.toL])

private theorem nRestPins_small {N : OpenedRound}
    (hN : ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) :
    ∀ pins ∈ (restPins N).toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 := by
  cases N with
  | nil => intro _ h; simp [restPins, OpenedRound.toL] at h
  | cons _ rest => exact fun p hp => hN p (by simp [restPins] at hp; simp [OpenedRound.toL, hp])

private theorem nIsZeroBit {x : F} {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Fields::is_zero" [.field x] h r h' cs) :
    r = .field (if x = 0 then 1 else 0) ∧ h' = h :=
  Refine.StarkVerifier.fields_is_zero (transfer_aggr (ob := ob)).erase

private theorem nLtBit {a b : Nat} (ha : a < Refine.p) (hb : b < Refine.p)
    {r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "UInt32::less_than_fields" [natV a, natV b] h r h' cs) :
    r = .field (if a < b then 1 else 0) ∧ h' = h := by
  obtain ⟨-, -, hr, hh⟩ := Refine.StarkVerifier.less_than_fields (transfer_aggr (ob := ob)).erase
  rw [Refine.StarkVerifier.val_natCast ha, Refine.StarkVerifier.val_natCast hb] at hr
  exact ⟨hr, hh⟩

private theorem nIsZero_eq_zero {x : F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Fields::is_zero" [.field x] h (.field 0) h' cs) : x ≠ 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := nIsZeroBit ob
  refine ⟨?_, hh⟩
  intro h0; rw [h0] at hr; simp at hr

private theorem nIsZero_eq_one {x : F} {h h' : Heap F} {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W "Fields::is_zero" [.field x] h (.field 1) h' cs) : x = 0 ∧ h' = h := by
  obtain ⟨hr, hh⟩ := nIsZeroBit ob
  refine ⟨?_, hh⟩
  by_contra hne
  rw [ite_eq_right hne] at hr
  exact absurd (Value.field.inj hr).symm zero_ne_one_F

private theorem nVsk_seg_ud {lb : Nat} (hlb : Refine.Canon lb)
    {a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (s : NarrowRec.Obs.«StarkVerifier::verify_shard».Seg_bkcbjuvi (natV lb)
      a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 h r h' cs) :
    (lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4) ∧ r = natV (vsUd lb) ∧ h' = h ∧ cs = [] := by
  have arm : ∀ (k : Nat), k < 5 → (natV lb : SourceValue F) = .field (k : F) → lb = k :=
    fun k hk e => Refine.natCast_inj hlb (canon_of_lt (by omega)) (Value.field.inj e)
  cases s with
  | n1 e hr hh hc =>
    have := arm 1 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n2 _ e hr hh hc =>
    have := arm 2 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n3 _ _ e hr hh hc =>
    have := arm 3 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩
  | n4 _ _ _ e hr hh hc =>
    have := arm 4 (by omega) (by simpa using e); subst this
    exact ⟨by omega, by simp [hr, vsUd, natV], hh, hc⟩

/-- Unpacks the `StarkVerifierOuterHop` inner/outer preset gate (`is_inner + is_outer = 1`):
leaves the heap unchanged and proves `logFinalPolyLen ≤ 8 ∧ 1 ≤ maxLogArity ∧ maxLogArity ≤ 3`. -/
private theorem narrow_preset_gate_ok {lb lfp mla nq qpb : Nat}
    (hlb1 : 0 < lb) (hlb5 : lb < 5)
    (clfp : Refine.Canon lfp) (cmla : Refine.Canon mla)
    (cnq : Refine.Canon nq)
    {vLb2 xT1 yI1 xT2 yI2 xT3 yI3 xT4 yI4 vIsInner vMla1 vQpb20
      xL0 yL8 vLfp8 vLfpOk xM0 yM4 vMlaOk
      vN55 vQ30 xQ1a yQ1b xQ1 vN58 vQ28 xQ2a yQ2b yQ2 xQ12 vN62 vQ24 xQ3a yQ3b yQ3 vOuterQ
      vLb4 xLb4 xO2 xO3 vIsOuter vSum : SourceValue F}
    {h0 mI1 mI2 mI3 mI4 mI5 mO1 mO2 mO3 mO4 mO5 mO6 mO7 mO8 mO9 mO10 mO11 : Heap F}
    {c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 : List (Call F)}
    (opLb2 : evalBinOp .sub (natV lb) (.field 2) = .ok vLb2)
    (ezLb2 : ObsFn NarrowRec.W "Fields::is_zero" [vLb2] h0 xT4 mI5 c1)
    (ezLfp0 : ObsFn NarrowRec.W "Fields::is_zero" [natV lfp] mI5 yI4 mI4 c2)
    (opI1 : evalBinOp .mul xT4 yI4 = .ok xT3)
    (opMla1 : evalBinOp .sub (natV mla) (.field 1) = .ok vMla1)
    (ezMla1 : ObsFn NarrowRec.W "Fields::is_zero" [vMla1] mI4 yI3 mI3 c3)
    (opI2 : evalBinOp .mul xT3 yI3 = .ok xT2)
    (eltNq : ObsFn NarrowRec.W "UInt32::less_than_fields" [.field 127, natV nq] mI3 yI2 mI2 c4)
    (opI3 : evalBinOp .mul xT2 yI2 = .ok xT1)
    (opQpb20 : evalBinOp .sub (natV qpb) (.field 20) = .ok vQpb20)
    (ezQpb20 : ObsFn NarrowRec.W "Fields::is_zero" [vQpb20] mI2 yI1 mI1 c5)
    (opI4 : evalBinOp .mul xT1 yI1 = .ok vIsInner)
    (ezLfp0' : ObsFn NarrowRec.W "Fields::is_zero" [natV lfp] mI1 xL0 mO2 c6)
    (opLfp8 : evalBinOp .sub (natV lfp) (.field 8) = .ok vLfp8)
    (ezLfp8 : ObsFn NarrowRec.W "Fields::is_zero" [vLfp8] mO2 yL8 mO1 c7)
    (opLfpOk : evalBinOp .add xL0 yL8 = .ok vLfpOk)
    (eltMla0 : ObsFn NarrowRec.W "UInt32::less_than_fields" [.field 0, natV mla] mO1 xM0 mO4 c8)
    (eltMla4 : ObsFn NarrowRec.W "UInt32::less_than_fields" [natV mla, .field 4] mO4 yM4 mO3 c9)
    (opMlaOk : evalBinOp .mul xM0 yM4 = .ok vMlaOk)
    (opN55 : evalBinOp .sub (natV nq) (.field 55) = .ok vN55)
    (ezN55 : ObsFn NarrowRec.W "Fields::is_zero" [vN55] mO3 xQ1a mO8 c10)
    (opQ30 : evalBinOp .sub (natV qpb) (.field 30) = .ok vQ30)
    (ezQ30 : ObsFn NarrowRec.W "Fields::is_zero" [vQ30] mO8 yQ1b mO7 c11)
    (opQ1 : evalBinOp .mul xQ1a yQ1b = .ok xQ1)
    (opN58 : evalBinOp .sub (natV nq) (.field 58) = .ok vN58)
    (ezN58 : ObsFn NarrowRec.W "Fields::is_zero" [vN58] mO7 xQ2a mO9 c12)
    (opQ28 : evalBinOp .sub (natV qpb) (.field 28) = .ok vQ28)
    (ezQ28 : ObsFn NarrowRec.W "Fields::is_zero" [vQ28] mO9 yQ2b mO6 c13)
    (opQ2 : evalBinOp .mul xQ2a yQ2b = .ok yQ2)
    (opQ12 : evalBinOp .add xQ1 yQ2 = .ok xQ12)
    (opN62 : evalBinOp .sub (natV nq) (.field 62) = .ok vN62)
    (ezN62 : ObsFn NarrowRec.W "Fields::is_zero" [vN62] mO6 xQ3a mO10 c14)
    (opQ24 : evalBinOp .sub (natV qpb) (.field 24) = .ok vQ24)
    (ezQ24 : ObsFn NarrowRec.W "Fields::is_zero" [vQ24] mO10 yQ3b mO5 c15)
    (opQ3 : evalBinOp .mul xQ3a yQ3b = .ok yQ3)
    (opOuterQ : evalBinOp .add xQ12 yQ3 = .ok vOuterQ)
    (opLb4 : evalBinOp .sub (natV lb) (.field 4) = .ok vLb4)
    (ezLb4 : ObsFn NarrowRec.W "Fields::is_zero" [vLb4] mO5 xLb4 mO11 c16)
    (opO1 : evalBinOp .mul xLb4 vLfpOk = .ok xO2)
    (opO2 : evalBinOp .mul xO2 vMlaOk = .ok xO3)
    (opO3 : evalBinOp .mul xO3 vOuterQ = .ok vIsOuter)
    (opSum : evalBinOp .add vIsInner vIsOuter = .ok vSum)
    (hSum1 : vSum = .field 1) :
    mO11 = h0 ∧ lfp ≤ 8 ∧ 1 ≤ mla ∧ mla ≤ 3 := by
  obtain rfl := sub_eval opLb2
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezLb2
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezLfp0
  obtain rfl := mul_eval opI1
  obtain rfl := sub_eval opMla1
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezMla1
  obtain rfl := mul_eval opI2
  rw [vsk_natV_lit 127] at eltNq
  obtain ⟨rfl, rfl⟩ := nLtBit (canon_of_lt (by omega)) cnq eltNq
  obtain rfl := mul_eval opI3
  obtain rfl := sub_eval opQpb20
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezQpb20
  obtain rfl := mul_eval opI4
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezLfp0'
  obtain rfl := sub_eval opLfp8
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezLfp8
  obtain rfl := add_eval opLfpOk
  rw [vsk_natV_zero] at eltMla0
  rw [vsk_natV_lit 4] at eltMla4
  obtain ⟨rfl, rfl⟩ := nLtBit (canon_of_lt (by omega)) cmla eltMla0
  obtain ⟨rfl, rfl⟩ := nLtBit cmla (canon_of_lt (by omega)) eltMla4
  obtain rfl := mul_eval opMlaOk
  obtain rfl := sub_eval opN55
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezN55
  obtain rfl := sub_eval opQ30
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezQ30
  obtain rfl := mul_eval opQ1
  obtain rfl := sub_eval opN58
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezN58
  obtain rfl := sub_eval opQ28
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezQ28
  obtain rfl := mul_eval opQ2
  obtain rfl := add_eval opQ12
  obtain rfl := sub_eval opN62
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezN62
  obtain rfl := sub_eval opQ24
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezQ24
  obtain rfl := mul_eval opQ3
  obtain rfl := add_eval opOuterQ
  obtain rfl := sub_eval opLb4
  obtain ⟨rfl, rfl⟩ := nIsZeroBit ezLb4
  obtain rfl := mul_eval opO1
  obtain rfl := mul_eval opO2
  obtain rfl := mul_eval opO3
  obtain rfl := add_eval opSum
  have hF := Value.field.inj hSum1
  refine ⟨rfl, ?_⟩
  have hcases : lb = 1 ∨ lb = 2 ∨ lb = 3 ∨ lb = 4 := by omega
  rcases hcases with rfl | rfl | rfl | rfl
  · -- lb = 1: both (1-2) and (1-4) are nonzero in F
    have h12 : (1 : F) - 2 ≠ 0 := by decide
    have h14 : (1 : F) - 4 ≠ 0 := by decide
    simp only [Nat.cast_one, h12, h14, ↓reduceIte, zero_mul, add_zero] at hF
    exact absurd hF zero_ne_one_F
  · -- lb = 2: is_outer = 0, so is_inner = 1
    have h22 : ((2 : Nat) : F) - 2 = 0 := by decide
    have h24 : ((2 : Nat) : F) - 4 ≠ 0 := by decide
    simp only [h22, h24, ↓reduceIte, zero_mul, add_zero, one_mul] at hF
    have hlfp0 : (lfp : F) = 0 := by
      by_contra hne; simp [hne] at hF
    have hmla1 : (mla : F) - 1 = 0 := by
      by_contra hne; simp [hne] at hF
    have hl0 : lfp = 0 := Refine.natCast_inj clfp (canon_of_lt (n := 0) (by omega)) (by simpa using hlfp0)
    have hm1 : mla = 1 :=
      Refine.natCast_inj cmla (canon_of_lt (n := 1) (by omega)) (by simpa using sub_eq_zero.mp hmla1)
    omega
  · -- lb = 3: both (3-2) and (3-4) are nonzero in F
    have h32 : ((3 : Nat) : F) - 2 ≠ 0 := by decide
    have h34 : ((3 : Nat) : F) - 4 ≠ 0 := by decide
    simp only [h32, h34, ↓reduceIte, zero_mul, add_zero] at hF
    exact absurd hF zero_ne_one_F
  · -- lb = 4: is_inner = 0, so is_outer = 1
    have h42 : ((4 : Nat) : F) - 2 ≠ 0 := by decide
    have h44 : ((4 : Nat) : F) - 4 = 0 := by decide
    simp only [h42, h44, ↓reduceIte, zero_mul, zero_add, one_mul] at hF
    have hlfp08 : (lfp : F) = 0 ∨ (lfp : F) - 8 = 0 := by
      by_contra hne
      push Not at hne
      simp [hne.1, hne.2] at hF
    have hmla0 : 0 < mla := by
      by_contra hne; simp [hne] at hF
    have hmla4 : mla < 4 := by
      by_contra hne; simp [hne] at hF
    have hl8 : lfp ≤ 8 := by
      rcases hlfp08 with h0 | h8
      · have := Refine.natCast_inj clfp (canon_of_lt (n := 0) (by omega)) (by simpa using h0); omega
      · have := Refine.natCast_inj clfp (canon_of_lt (n := 8) (by omega)) (by simpa using sub_eq_zero.mp h8); omega
    omega

set_option maxHeartbeats 1600000 in
/-- **Lenient, self-contained refinement of `StarkVerifier::verify_shard` in `NarrowRec.W`**
(supporting both inner `lb = 2, lfp = 0, mla = 1` AND outer `lb = 4, lfp ∈ {0, 8}, mla ∈ {1, 2, 3}`
presets) against `Refine.Lenient.verifyShardWithFloorF fuel 1`. -/
theorem verify_shard_narrow_refinesF {fuel : Nat}
    {S : SysKey} {hd : ShardHeader} {shard : Nat} {q : ShardProof} {inp : ByteList}
    {lch fch z0 : ExtGl} {pins : ExtGlListList}
    {sv hv qv iv lv fv zv nv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hHd : Refine.RepShardHeader h hd hv) (wfHd : ProofDes.ShardHeaderWf countBound hd)
    (hShard : shard < 2 ^ 32)
    (hQ : Refine.RepProof h q qv) (wfQ : ProofDes.ShardProofWf countBound q)
    (hInp : RepBytes h inp iv) (hInpLen : byteListLen inp < 2 ^ 58)
    (hLch : Refine.RepExt h lch lv) (hFch : Refine.RepExt h fch fv)
    (hZ0 : Refine.RepExt h z0 zv)
    (hPins : Refine.RepExtListList h pins nv) (wfPins : ProofDes.ExtListListWf countBound pins)
    (hPinsSmall : S.params.pinning = 1 → pins.toL.length < 2 ^ 16 ∧
      ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_shard"
      [sv, hv, natV shard, qv, iv, lv, fv, zv, nv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).ok = 1 ∧
      Refine.RepExt h' (verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins).lastAcc r := by
  have extAll := ob.heap_extends
  obtain ⟨xTl, xCirc, xCom, xIdx, xLb, xCh, xLf, xMla, xNq, xCpb, xQpb, xPin,
    v1, m1, cs1, v2, m2, cs2, v3, m3, cs3, v4, m4, cs4, v5, m5, cs5, v6, m6, cs6,
    vpkn, xtn, ved, m7, cs7, vt7, m8, cs8, vcres, xmfn, yfdn, vfix, xcgi, vqdc, m9, cs9,
    vxha, xnbb, ydau,
    vIsInner, mI1, xT1, yI1, mI2, xT2, yI2, mI3, xT3, yI3, mI4, xT4, yI4, mI5, csI1,
    vLb2, csI2, csI3, vMla1, csI4, csI5, vQpb20,
    vLfpOk, mO1, xL0, yL8, mO2, csO1, csO2, vLfp8,
    vMlaOk, mO3, xM0, yM4, mO4, csO3, csO4,
    vOuterQ, mO5, xQ12, yQ3, mO6, xQ1, yQ2, mO7, xQ1a, yQ1b, mO8, csQ1,
    vN55, csQ2, vQ30, xQ2a, yQ2b, mO9, csQ3, vN58, csQ4, vQ28, xQ3a, yQ3b, mO10, csQ5, vN62, csQ6, vQ24,
    vIsOuter, xO3, xO2, xLb4, mO11, csO11, vLb4, vSum,
    xHact, xHcap, xHlds, xHcl, xAct, xAccs, xLds, xQop, xPop, xS1, xS2,
    xFc, xCpw, xFio, xFcpo, xFfp, xQpw, vrxb, m11, cs11, vszk, m12, cs12,
    vNc, m13, cs13, vNc0, m14, cs14, vLs1, m15, cs15, vLs2, m16, cs16, vLq, m17, cs17,
    vAb, m18, cs18, vZact, m19, cs19, vSub1, m20, xLa, yLc, m21, csLa, csLc,
    vAc, m22, cs22, vAp, m23, cs23, vZac, m24, cs24, vSub2, m25, xLac, yLacc, m26, csLac, csLacc,
    xS1c, xS2c, xQc, vSb, m27, cs27, vSc, m28, cs28, vSu, m29, cs29, vLdok, m30, cs30,
    vCo, vLld, m31, cs31, m32, cs32, vPcap, m33, cs33, vPm, m34, cs34, m35, cs35,
    xAlpha, xZeta, xPzi, vZ0, m36, cs36, vAcc0, m37, cs37, vOod, m38, cs38, m39, cs39,
    xMp, xFp, vPcs, m40, cs40, cs41,
    hsysEq, hch0, l1, e1, l2, e2, l3, e3, l4, e4, l5, e5,
    m1op, m2op, l6, e6, segUd, m3op, m4op, m5op, l7, e7, m6op, m7op, m8op, m9op, m10op, l8, e8,
    opLb2, ezLb2, ezLfp0, opI1, opMla1, ezMla1, opI2, eltNq, opI3, opQpb20, ezQpb20, opI4,
    ezLfp0', opLfp8, ezLfp8, opLfpOk, eltMla0, eltMla4, opMlaOk,
    opN55, ezN55, opQ30, ezQ30, opQ1, opN58, ezN58, opQ28, ezQ28, opQ2, opQ12,
    opN62, ezN62, opQ24, ezQ24, opQ3, opOuterQ,
    opLb4, ezLb4, opO1, opO2, opO3, opSum, hSum1,
    hhdEq, hprEq, segCpw, segQpw,
    evLacc, evNc0, hNc0, evLs1, hLs1, evLs2, hLs2, evLq, hLq, evAb, hAb,
    evLa, evLc, opSub1, evZ1, hZ1, evAc, evAp, evLac, evLacc2, opSub2, evZ2, hZ2,
    evSb, hSb, evSc, hSc, evSu, hSu, evLdok, hLdok, evCo, evLld, hCoEq,
    evPcap, segPm, evSfs, evZeta0, hZeta0, evClAcc, evOod, segPin, evPcs, hPcs1, evLast, hcl⟩ :=
    NarrowRec.Obs.«StarkVerifier::verify_shard».obs ob
  -- 1. Unpack system, header, proof representations
  obtain ⟨tlV, cV, comV, idxV, hSv, hPcan, hTlR, hCR, hComR, hIdxR⟩ := hS
  rw [hSv] at hsysEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true,
    Refine.sysParamsV] at hsysEq
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl⟩ := hsysEq
  obtain ⟨haH, hcH, hlH, hclH, hHdv, hHactR, hHcapR, hHldsR, hHclR⟩ := hHd
  rw [hHdv] at hhdEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hhdEq
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hhdEq
  obtain ⟨aP, cP, iP, lP, fP, qoP, poP, s1P, s2P, hQv, hPactR, hPcomR, hPaccR, hPldsR,
    hPfriR, hPqR, hPpoR, hPs1R, hPs2R⟩ := hQ
  rw [hQv] at hprEq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hprEq
  obtain ⟨rfl, hcPeq, rfl, rfl, hfPeq, rfl, rfl, rfl, rfl⟩ := hprEq
  obtain ⟨s1cV, s2cV, qcV, hComPv, hS1cR, hS2cR, hQcR⟩ := hPcomR
  rw [hComPv] at hcPeq
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hcPeq
  obtain ⟨rfl, rfl, rfl⟩ := hcPeq
  -- 2. Unpack security-floor checks + inner/outer preset gate!
  have clb : Refine.Canon S.params.logBlowup := canon_of_lt (by have := hSok.1; omega)
  have cch : Refine.Canon S.params.capHeight := canon_of_lt (by have := hSok.2.1; omega)
  have clf : Refine.Canon S.params.logFinalPolyLen := canon_of_lt (by have := hSok.2.2.1; omega)
  have cmla : Refine.Canon S.params.maxLogArity := canon_of_lt (by have := hSok.2.2.2.1; omega)
  have cnq : Refine.Canon S.params.numQueries := canon_of_lt (by have := hSok.2.2.2.2.1; omega)
  have ccp : Refine.Canon S.params.commitPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.1; omega)
  have cqp : Refine.Canon S.params.queryPowBits := canon_of_lt (by have := hSok.2.2.2.2.2.2.1; omega)
  have cpin : Refine.Canon S.params.pinning := canon_of_lt (by have := hSok.pinning_lt; omega)
  have hChEq : S.params.capHeight = 0 :=
    Refine.natCast_inj cch (by simp [Refine.Canon, Refine.p]) (by simpa using Value.field.inj hch0)
  obtain ⟨-, hUdEq, hm7, -⟩ := nVsk_seg_ud clb segUd
  subst m7
  obtain ⟨hm9, hKf⟩ := vs_key_checks clb cnq ccp cqp
    (transfer_aggr (ob := l1)) e1 (transfer_aggr (ob := l2)) e2
    (transfer_aggr (ob := l3)) e3 (transfer_aggr (ob := l4)) e4
    (transfer_aggr (ob := l5)) e5 m1op m2op (transfer_aggr (ob := l6)) e6 hUdEq
    m3op m4op m5op (transfer_aggr (ob := l7)) e7 m6op m7op m8op m9op m10op
    (transfer_aggr (ob := l8)) e8
  subst m9
  obtain ⟨hmO11, hLfLe8, hMlaGe1, hMlaLe3⟩ := narrow_preset_gate_ok hKf.lb_pos hKf.lb_lt
    clf cmla cnq opLb2 ezLb2 ezLfp0 opI1 opMla1 ezMla1 opI2 eltNq opI3 opQpb20 ezQpb20 opI4
    ezLfp0' opLfp8 ezLfp8 opLfpOk eltMla0 eltMla4 opMlaOk
    opN55 ezN55 opQ30 ezQ30 opQ1 opN58 ezN58 opQ28 ezQ28 opQ2 opQ12
    opN62 ezN62 opQ24 ezQ24 opQ3 opOuterQ
    opLb4 ezLb4 opO1 opO2 opO3 opSum hSum1
  subst mO11
  have hFloor : checkSecurityFloor S.params = 1 :=
    checkSecurityFloor_of hKf.lb_pos hKf.lb_lt hKf.nq_pos hKf.cp_le hKf.qp_le
      hKf.floor hKf.ud hKf.johnson
  have x11 : Heap.Extends h m11 := by
    cases segCpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have x12 : Heap.Extends m11 m12 := by
    cases segQpw with
    | n0 _ _ _ _ ob' _ _ hh _ => rw [hh]; exact ob'.heap_extends
    | other _ _ hh _ => rw [hh]
  have e12 : Heap.Extends h m12 := x11.trans x12
  -- 3. Unpack Wf & lengths
  obtain ⟨wfPact, _, wfPacc, wfPlds, wfPfri, wfPq, wfPpo, wfPs1, wfPs2⟩ := wfQ
  obtain ⟨wfHact, _, wfHlds, wfHcl, wfHclP⟩ := wfHd
  have hAccR12 : Refine.RepExtList m12 q.intermediateAccs iP := Refine.repExtList_mono e12 hPaccR
  obtain ⟨hVnc, hm13⟩ := Refine.Pcs.length_spec (t := Refine.extTy)
    (transfer_aggr_gen (name := "Lists::length") (targs := [Refine.extTy]) (ob := evLacc)) hAccR12
  subst m13
  rw [hVnc] at evNc0 hLs1 hLs2 hLq evPcs
  rw [hNc0] at evNc0
  obtain ⟨hNcNe0, hm14⟩ := nIsZero_eq_zero evNc0
  subst m14
  have hAccLenLt : q.intermediateAccs.toL.length < countBound := by
    rw [← extsL_toL]; exact wfPacc.1
  have hNcPos : extGlListLen q.intermediateAccs ≠ 0 := by
    rw [extGlListLen_toL', extsL_toL]
    intro h0; exact hNcNe0 (by simp [h0])
  obtain ⟨hLs1Eq, hm15⟩ := Refine.Pcs.length_spec (t := Refine.listTy (Refine.listTy Refine.extTy))
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [Refine.listTy (Refine.listTy Refine.extTy)]) (ob := evLs1))
    (Refine.repOpenedRound_mono e12 hPs1R)
  subst m15
  obtain ⟨hLs2Eq, hm16⟩ := Refine.Pcs.length_spec (t := Refine.listTy (Refine.listTy Refine.extTy))
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [Refine.listTy (Refine.listTy Refine.extTy)]) (ob := evLs2))
    (Refine.repOpenedRound_mono e12 hPs2R)
  subst m16
  obtain ⟨hLqEq, hm17⟩ := Refine.Pcs.length_spec (t := Refine.listTy (Refine.listTy Refine.extTy))
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [Refine.listTy (Refine.listTy Refine.extTy)]) (ob := evLq))
    (Refine.repOpenedRound_mono e12 hPqR)
  subst m17
  have hpB : countBound < Refine.p := by decide
  have hS1Len : openedRoundLen q.stage1Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact Refine.natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs1.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs1Eq.symm.trans hLs1))
  have hS2Len : openedRoundLen q.stage2Opened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact Refine.natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPs2.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLs2Eq.symm.trans hLs2))
  have hQLen : openedRoundLen q.quotientOpened = extGlListLen q.intermediateAccs := by
    rw [openedRoundLen_toL, extGlListLen_toL', roundL_toL, extsL_toL]
    exact Refine.natCast_inj (lt_trans (by rw [← roundL_toL]; exact wfPq.1) hpB)
      (lt_trans hAccLenLt hpB) (Value.field.inj (hLqEq.symm.trans hLq))
  -- 4. Active circuits, header consistency, optCommitCap, prepMatch
  obtain ⟨hm18, -, hBits1⟩ := assert_bits_refines q.active (Refine.repNatList_mono e12 hPactR)
    (transfer_aggr (ob := evAb))
  subst m18
  obtain ⟨hLaEq, hm21⟩ := Refine.Pcs.length_spec (t := .field)
    (transfer_aggr_gen (name := "Lists::length") (targs := [.field]) (ob := evLa))
    (Refine.repNatList_mono e12 hPactR)
  subst m21; subst hLaEq
  obtain ⟨hLcEq, hm20⟩ := Refine.Pcs.length_spec (t := .named "SystemDeserialize::SysCircuit" [])
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [.named "SystemDeserialize::SysCircuit" []]) (ob := evLc))
    (Refine.repSysCircuitList_mono e12 hCR)
  subst m20; subst hLcEq
  rw [Refine.Pcs.sub_field] at opSub1; cases opSub1
  rw [hZ1] at evZ1
  obtain ⟨hSub1z, hm19⟩ := nIsZero_eq_one evZ1
  subst m19
  have hCircLenLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hActLenEq : q.active.toL.length = S.circuits.toL.length :=
    Refine.natCast_inj (lt_trans wfPact.1 hpB) (canon_of_lt (by omega)) (sub_eq_zero.mp hSub1z)
  have hActLenEq' : natListLen q.active = sysCircuitListLen S.circuits := by
    rw [natListLen_toL', hActLenEq]
    clear hActLenEq
    induction S.circuits with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  have hCR12 : RepSysCircuits m12 S.circuits cV :=
    repSysCircuits_iff_rep.2 (Refine.repSysCircuitList_mono e12 hCR)
  have hIdxR12 : RepOptIdxs m12 S.prepIndices idxV :=
    repOptIdxs_iff_rep.2 (Refine.repOptIdxList_mono e12 hIdxR)
  obtain ⟨x22, hAcOk, hAcR⟩ := select_active_circuits_refines S.circuits hCR12
    (Refine.repNatList_mono e12 hPactR) (by rw [circuitsL_toL]; exact hActLenEq)
    (transfer_aggr (ob := evAc))
  have e22 := e12.trans x22
  obtain ⟨x23, hApOk, hApR⟩ := select_active_prep_refines S.prepIndices (repOptIdxs_mono x22 hIdxR12)
    (Refine.repNatList_mono e22 hPactR)
    (by rw [hActLenEq, ← circuitsL_toL, ← hSok.2.2.2.2.2.2.2.2.2.1])
    (transfer_aggr (ob := evAp))
  have e23 := e22.trans x23
  have hAcR23 : Refine.RepSysCircuitList m23 (selectActiveCircuits S.circuits q.active).circuits vAc :=
    repSysCircuits_iff_rep.1 (repSysCircuits_mono x23 hAcR)
  have hApR23 : Refine.RepOptIdxList m23 (selectActivePrep S.prepIndices q.active).prepIndices vAp :=
    repOptIdxs_iff_rep.1 hApR
  obtain ⟨hLacEq, hm26⟩ := Refine.Pcs.length_spec (t := .named "SystemDeserialize::SysCircuit" [])
    (transfer_aggr_gen (name := "Lists::length")
      (targs := [.named "SystemDeserialize::SysCircuit" []]) (ob := evLac)) hAcR23
  subst m26; subst hLacEq
  obtain ⟨hLaccEq, hm25⟩ := Refine.Pcs.length_spec (t := Refine.extTy)
    (transfer_aggr_gen (name := "Lists::length") (targs := [Refine.extTy]) (ob := evLacc2))
    (Refine.repExtList_mono e23 hPaccR)
  subst m25; subst hLaccEq
  rw [Refine.Pcs.sub_field] at opSub2; cases opSub2
  rw [hZ2] at evZ2
  obtain ⟨hSub2z, hm24⟩ := nIsZero_eq_one evZ2
  subst m24
  obtain ⟨hAcLenLe, hAcMem⟩ := selectActiveCircuits_mem S.circuits q.active hAcOk
  have hAcLenEq : (selectActiveCircuits S.circuits q.active).circuits.toL.length =
      q.intermediateAccs.toL.length :=
    Refine.natCast_inj (canon_of_lt (by omega)) (lt_trans hAccLenLt hpB) (sub_eq_zero.mp hSub2z)
  have hAcLenEq' : sysCircuitListLen (selectActiveCircuits S.circuits q.active).circuits =
      extGlListLen q.intermediateAccs := by
    rw [selectActiveCircuits_len S.circuits q.active hBits1 hAcOk]
    rw [extGlListLen_toL', extsL_toL, ← hAcLenEq]
    have h1 := selectActiveCircuits_len S.circuits q.active hBits1 hAcOk
    rw [← h1]
    generalize (selectActiveCircuits S.circuits q.active).circuits = ac
    induction ac with
    | nil => rfl
    | cons _ rest ih => simp [sysCircuitListLen, SysCircuitList.toL, ih]; omega
  obtain ⟨hm27, -, hSameAct⟩ := assert_same_bits_refines hd.active
    (Refine.repNatList_mono e23 hHactR) (Refine.repNatList_mono e23 hPactR) (transfer_aggr (ob := evSb))
  subst m27
  obtain ⟨hm28, -, hSameCap⟩ := assert_same_cap_refines hd.stage1
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hHcapR))
    (repDigestList_of_rep (Refine.repMerkleCap_mono e23 hS1cR)) (transfer_aggr (ob := evSc))
  subst m28
  obtain ⟨hm29, -, hSameLds⟩ := assert_same_u8s_refines hd.logDegrees
    (Refine.repNatList_mono e23 hHldsR) (Refine.repNatList_mono e23 hPldsR) (transfer_aggr (ob := evSu))
  subst m29
  obtain ⟨hm30, -, hLdOk⟩ := assert_log_degrees_ok_refines q.logDegrees
    (Refine.repNatList_mono e23 hPldsR) (transfer_aggr (ob := evLdok))
  subst m30
  obtain ⟨hm31, hCoVal⟩ := count_ones_refines q.active (Refine.repNatList_mono e23 hPactR)
    (transfer_aggr (ob := evCo))
  subst m31; subst hCoVal
  obtain ⟨hLldVal, hm32⟩ := Refine.Pcs.length_spec (t := .field)
    (transfer_aggr_gen (name := "Lists::length") (targs := [.field]) (ob := evLld))
    (Refine.repNatList_mono e23 hPldsR)
  subst m32; subst hLldVal
  have hCoLe : countOnes q.active ≤ q.active.toL.length := by
    rw [← natListLen_toL']; exact countOnes_le q.active hBits1
  have hCoEqLds : countOnes q.active = natListLen q.logDegrees := by
    rw [natListLen_toL']
    exact Refine.natCast_inj (canon_of_lt (by omega)) (lt_trans wfPlds.1 hpB) (Value.field.inj hCoEq)
  obtain ⟨x33, hPcapR⟩ := opt_commit_cap_rep (Refine.repOptCommit_mono e23 hComR)
    (transfer_aggr (ob := evPcap))
  have e33 := e23.trans x33
  have hPm : ((S.prepCommit = .noCommit ∧ q.preprocessedOpened = .noPreprocessed) ∨
      (∃ c rd, S.prepCommit = .someCommit c ∧ q.preprocessedOpened = .somePreprocessed rd)) ∧
      m34 = m33 := by
    cases segPm with
    | NoCommit hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | someCommit _ =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR
        obtain ⟨_, hv', -⟩ := hComR; rw [hv'] at hc; simp at hc
      | noCommit =>
        cases hPp : q.preprocessedOpened with
        | somePreprocessed _ =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR
          obtain ⟨_, hv', -⟩ := hPpoR; rw [hv'] at hpo; simp at hpo
        | noPreprocessed => exact ⟨.inl ⟨rfl, rfl⟩, hh⟩
    | SomeCommit _ _ _ hc hpo _ hh _ =>
      cases hSc : S.prepCommit with
      | noCommit =>
        rw [hSc] at hComR; simp only [Refine.RepOptCommit] at hComR; rw [hComR] at hc; simp at hc
      | someCommit c =>
        cases hPp : q.preprocessedOpened with
        | noPreprocessed =>
          rw [hPp] at hPpoR; simp only [Refine.RepPrepOpt] at hPpoR; rw [hPpoR] at hpo; simp at hpo
        | somePreprocessed rd => exact ⟨.inr ⟨c, rd, rfl, rfl⟩, hh⟩
  obtain ⟨hPrepMatch, hm34⟩ := hPm
  subst m34
  -- 5. Shard Fiat-Shamir, claims_acc, ood_loop, pinning
  have hShardInpOk : Refine.Transcript.ShardInputOk inp shard q.commitments.stage2 q.intermediateAccs := by
    unfold Refine.Transcript.ShardInputOk
    rw [CompressWrapSpec.byteListLen_append, nByteListLen_accsOnto, byteListLen]
    have hcap := Refine.Transcript.len_snocCap_le (snocU64 inp (u64BytesOfU32 shard)) q.commitments.stage2
    have hu64 : byteListLen (snocU64 inp (u64BytesOfU32 shard)) = byteListLen inp + 8 := by
      simp [snocU64, CompressWrapSpec.byteListLen_append, byteListLen]
    omega
  obtain ⟨x35, hSfsOk, hPzi32, vA, vZ, vI, hSfsR, hAlphaR, hZetaR, hPziR⟩ :=
    Refine.Transcript.shard_fiat_shamir_refinesF (RepBytes.mono e33 hInp) hShard
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hS2cR))
      (repDigestList_of_rep (Refine.repMerkleCap_mono e33 hQcR))
      (repExtList_iff_rep.2 (Refine.repExtList_mono e33 hPaccR))
      hShardInpOk (hsamp.mono (sub% hcl)) (transfer_aggr (ob := evSfs))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSfsR
  obtain ⟨hvA, hvZ, hvI⟩ := hSfsR
  subst vA; subst vZ; subst vI
  have e35 := e33.trans x35
  obtain ⟨x36, hZ0Eq⟩ := ext_is_zero_refines hZetaR (transfer_aggr (ob := evZeta0))
  have hZetaNz : extIsZero (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta = 0 := by
    rcases WireBridge.extIsZero_zero_or_one _ with e | e
    · exact e
    · rw [e] at hZ0Eq; rw [hZ0Eq] at hZeta0; simp [natV] at hZeta0
  have e36 := e35.trans x36
  obtain ⟨hLv, hLchOk⟩ := repExt_iff_rep.2 hLch
  obtain ⟨hFv, hFchOk⟩ := repExt_iff_rep.2 hFch
  subst lv; subst fv
  have hZeroV : Value.tuple [Value.field 0, Value.field 0, Value.field 0] = extV extZero := by
    simp [extV, extZero, natV]
  rw [hZeroV] at evClAcc
  obtain ⟨hm37, hClAccOk, hVacc0, hAcc0Ok⟩ := claims_acc_refines hd.claims extOk_zero hLchOk hFchOk
    (Refine.repU64ListList_mono e36 hHclR) (transfer_aggr (ob := evClAcc))
  subst m37; subst vAcc0
  have hOodAc := oodKeyOk_select S.circuits S.prepIndices q.active hOod hAcOk hApOk
  have hShort : RoundShort q.stage1Opened ∧ RoundShort q.stage2Opened ∧
      RoundShort q.quotientOpened ∧ PrepShort q.preprocessedOpened :=
    ⟨roundShort_of_wf wfPs1, roundShort_of_wf wfPs2, roundShort_of_wf wfPq, prepShort_of_wf wfPpo⟩
  obtain ⟨x38, hOodOk, -⟩ := ood_loop_refines
    (Refine.repSysCircuitList_mono (x33.trans (x35.trans x36)) hAcR23)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans x36)) hApR23)
    (Refine.repNatList_mono e36 hPldsR) (Refine.repExtList_mono e36 hPaccR)
    (Refine.repOpenedRound_mono e36 hPs1R) (Refine.repOpenedRound_mono e36 hPs2R)
    (Refine.repPrepOpt_mono e36 hPpoR) (Refine.repOpenedRound_mono e36 hPqR)
    ⟨rfl, hAcc0Ok⟩ ⟨rfl, hLchOk⟩ ⟨rfl, hFchOk⟩
    (repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono x36 hAlphaR))
    (repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono x36 hZetaR))
    hOodAc hShort (transfer_aggr (ob := evOod)).erase
  have e38 := e36.trans x38
  have hAcWidths : ∀ c ∈ (selectActiveCircuits S.circuits q.active).circuits.toL,
      c.mainWidth < 2 ^ 16 ∧ c.prepWidth < 2 ^ 16 ∧ c.stage2Width < 2 ^ 18 := by
    intro c hc
    have hcm := hAcMem c hc
    have hw := hSok.widths c (by rw [circuitsL_toL]; exact hcm)
    exact ⟨hw.1, hw.2, hS2w c hcm⟩
  obtain ⟨hB1, hB2, hBq, hBp⟩ := oodLoop_round_bounds _ _ _ _ _ _ _ _ _ _ _ _ _ hAcWidths hOodOk
  have hLdsU8 : Refine.Pcs.RepU8List m38 q.logDegrees lP :=
    ⟨Refine.repNatList_mono e38 hPldsR, wfPlds.2⟩
  have hPinSeg : ∃ (mp fp : ExtGlListList),
      Heap.Extends m38 m39 ∧
      Refine.RepExtListList m39 mp xMp ∧
      Refine.RepExtListList m39 fp xFp ∧
      (S.params.pinning = 1 → pinningPointOk z0 q.logDegrees S.params.logBlowup = 1 ∧
        (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).ok = 1 ∧
        mp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).mains ∧
        fp = (splitPins (selectActiveCircuits S.circuits q.active).circuits
          (selectActivePrep S.prepIndices q.active).prepIndices pins).fixeds) ∧
      (S.params.pinning = 1 →
        ProofDes.ExtListListWf countBound mp ∧ ProofDes.ExtListListWf countBound fp ∧
        (∀ row ∈ mp.toL, extGlListLen row < 2 ^ 17) ∧
        (∀ row ∈ fp.toL, extGlListLen row < 2 ^ 17)) := by
    cases segPin with
    | n0 ma mb hp0 hres hma hmb hh _ =>
      have hp0' : S.params.pinning = 0 :=
        Refine.natCast_inj cpin (by simp [Refine.Canon, Refine.p]) (by simpa using Value.field.inj hp0)
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      subst hh hmb hma
      refine ⟨.nil, .nil, (Heap.Extends.snoc _ _).trans (Heap.Extends.snoc _ _), ?_, ?_,
        fun h1 => by omega, fun h1 => by omega⟩
      · rw [nName_extL]
        exact Refine.repExtListList_mono (Heap.Extends.snoc _ _) (Refine.Pcs.extListList_store_nil m38)
      · rw [nName_extL]; exact Refine.Pcs.extListList_store_nil _
    | n1 _ mA _ _ _ hp1 ePpt hPpt1 eSp _ =>
      have hp1' : S.params.pinning = 1 :=
        Refine.natCast_inj cpin (by simp [Refine.Canon, Refine.p]) (by simpa using Value.field.inj hp1)
      obtain ⟨xA, -, hPptOk⟩ := pinning_point_ok_refines (Refine.repExt_mono e38 hZ0) hLdsU8
        hSok.1 (transfer_aggr (ob := ePpt))
      obtain ⟨xB, hSpOk, mv, fv, hSpR, hMpR, hFpR⟩ := split_pins_refines _
        (Refine.repSysCircuitList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hAcR23)
        (Refine.repOptIdxList_mono ((x33.trans (x35.trans (x36.trans x38))).trans xA) hApR23)
        (Refine.repExtListList_mono (e38.trans xA) hPins) (transfer_aggr (ob := eSp))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hSpR
      obtain ⟨rfl, rfl⟩ := hSpR
      obtain ⟨hMw, hFw, hM17, hF17⟩ :=
        splitPins_wf_and_bounds _ _ _ wfPins (hPinsSmall hp1') hSpOk
      exact ⟨_, _, xA.trans xB, hMpR, hFpR, fun _ => ⟨hPptOk, hSpOk, rfl, rfl⟩,
        fun _ => ⟨hMw, hFw, hM17, hF17⟩⟩
  obtain ⟨mp, fp, x39, hMpR, hFpR, hPinEq, hPinWf⟩ := hPinSeg
  have e39 := e38.trans x39
  -- 6. Build PcsWf and byteListLen < 2^60, then invoke `pcs_fri_verify_narrow_refinesF`!
  have hNumCirc : q.intermediateAccs.toL.length = natListLen q.logDegrees := by
    rw [← hCoEqLds, ← selectActiveCircuits_len S.circuits q.active hBits1 hAcOk, hAcLenEq',
      extGlListLen_toL', extsL_toL]
  have hNumCirc28 : q.intermediateAccs.toL.length < 2 ^ 28 := by omega
  have hS1Pin : ProofDes.OpenedRoundWf countBound (pinStage1 S.params.pinning q.stage1Opened mp) ∧
      RoundBounded (2 ^ 16) 3 (2 ^ 17) (pinStage1 S.params.pinning q.stage1Opened mp) := by
    unfold pinStage1
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      obtain ⟨hMw, -, hM17, -⟩ := hPinWf hp1
      exact appendPinRows_wf_and_bounds q.stage1Opened mp (2 ^ 16) wfPs1
        (nRoundBounded_mono (by omega) (le_refl _) (le_refl _) hB1) hMw hM17
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPs1, nRoundBounded_mono (by omega) (by omega) (by omega) hB1⟩
  have hPoPin : ProofDes.PrepWf countBound (pinPrep S.params.pinning q.preprocessedOpened fp) ∧
      ∀ rd, pinPrep S.params.pinning q.preprocessedOpened fp = .somePreprocessed rd →
        RoundBounded (2 ^ 16) 3 (2 ^ 17) rd := by
    unfold pinPrep
    by_cases hp1 : S.params.pinning = 1
    · simp only [hp1, ↓reduceIte]
      cases hPpo : q.preprocessedOpened with
      | noPreprocessed => exact ⟨trivial, fun _ hc => by cases hc⟩
      | somePreprocessed rd0 =>
        rw [hPpo] at wfPpo
        obtain ⟨-, hFw, -, hF17⟩ := hPinWf hp1
        obtain ⟨hwf', hb'⟩ := appendPinRows_wf_and_bounds rd0 fp (2 ^ 16) wfPpo
          (nRoundBounded_mono (by omega) (le_refl _) (le_refl _) (hBp rd0 hPpo)) hFw hF17
        exact ⟨hwf', fun _ hc => by cases hc; exact hb'⟩
    · simp only [hp1, ↓reduceIte]
      exact ⟨wfPpo, fun rd hrd => nRoundBounded_mono (by omega) (by omega) (by omega) (hBp rd hrd)⟩
  have hPcsWf : PcsWf (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
      (pinPrep S.params.pinning q.preprocessedOpened fp) q.openingProof q.logDegrees :=
    ⟨hS1Pin.1, wfPs2, wfPq, hPoPin.1, wfPfri, wfPlds⟩
  have hObsLt : byteListLen (byteListAppend
      (shardFiatShamirF fuel inp shard q.commitments.stage2 q.commitments.quotient
        q.intermediateAccs).postZetaInput
      (pcsObs (pinStage1 S.params.pinning q.stage1Opened mp) q.stage2Opened q.quotientOpened
        (pinPrep S.params.pinning q.preprocessedOpened fp))) < 2 ^ 60 := by
    rw [CompressWrapSpec.byteListLen_append, hPzi32]
    unfold pcsObs
    have hLpo : byteListLen (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil) ≤
        24 * (2 ^ 16) * 3 * (2 ^ 17) := by
      cases hEq : pinPrep S.params.pinning q.preprocessedOpened fp with
      | noPreprocessed => simp [prepOnto]
      | somePreprocessed rd =>
        have h := nByteListLen_roundOnto_le rd .nil (hPoPin.2 rd hEq)
        simp only [prepOnto, byteListLen, Nat.add_zero] at h ⊢
        exact h
    have hLq := nByteListLen_roundOnto_le q.quotientOpened
      (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)
      (nRoundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hBq)
    have hLs2 := nByteListLen_roundOnto_le q.stage2Opened
      (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil))
      (nRoundBounded_mono (a₂ := 2 ^ 16) (by omega) (le_refl _) (le_refl _) hB2)
    have hLs1 := nByteListLen_roundOnto_le (pinStage1 S.params.pinning q.stage1Opened mp)
      (roundOnto q.stage2Opened
        (roundOnto q.quotientOpened (prepOnto (pinPrep S.params.pinning q.preprocessedOpened fp) .nil)))
      hS1Pin.2
    omega
  obtain ⟨hZv, hZ0Ok⟩ := repExt_iff_rep.2 hZ0
  subst zv
  have hZetaR39 : Refine.RepExt m39 (shardFiatShamirF fuel inp shard q.commitments.stage2
      q.commitments.quotient q.intermediateAccs).zeta xZeta :=
    repExt_iff_rep.1 (Refine.StarkVerifier.repExt_mono (x36.trans (x38.trans x39)) hZetaR)
  obtain ⟨hXzeta, hZetaOk⟩ := hZetaR39
  subst xZeta
  have hNcV : (Value.field (q.intermediateAccs.toL.length : F) : SourceValue F) =
      natV q.intermediateAccs.toL.length := rfl
  rw [hNcV] at evPcs
  have hFri39 : Refine.RepFriProof m39 q.openingProof
      (.construct "ProofDeserialize::FriProof" "Mk" [xFc, xCpw, xFio, xFcpo, xFfp, xQpw]) := by
    rw [← hfPeq]; exact Refine.repFriProof_mono e39 hPfriR
  obtain ⟨x40, hPin01, hPinsFit, hPcsOkFn⟩ := pcs_fri_verify_narrow_refinesF
    (RepBytes.mono (x36.trans (x38.trans x39)) hPziR)
    (Refine.repOpenedRound_mono e39 hPs1R)
    (Refine.repOpenedRound_mono e39 hPs2R)
    (Refine.repOpenedRound_mono e39 hPqR)
    (Refine.repPrepOpt_mono e39 hPpoR)
    hFri39
    (Refine.repMerkleCap_mono e39 hS1cR)
    (Refine.repMerkleCap_mono e39 hS2cR)
    (Refine.repMerkleCap_mono e39 hQcR)
    (Refine.repMerkleCap_mono (x35.trans (x36.trans (x38.trans x39))) hPcapR)
    (Refine.repOptIdxList_mono (x33.trans (x35.trans (x36.trans (x38.trans x39)))) hApR23)
    ⟨Refine.repNatList_mono e39 hPldsR, wfPlds.2⟩
    hZetaOk hZ0Ok hMpR hFpR hNumCirc hNumCirc28
    (by have := hSok.1; omega) hLfLe8 cmla cnq (by have := hKf.cp_le; omega)
    (by have := hKf.qp_le; omega) cpin hPcsWf hObsLt (hb.mono (sub% hcl)) (hsamp.mono (sub% hcl))
    evPcs
  have hPcsOk := hPcsOkFn hPcs1
  -- 7. last_acc and mirror assembly
  have e40 := e39.trans x40
  obtain ⟨hm41, -, hLastR⟩ := last_acc_refines q.intermediateAccs
    (repExtList_iff_rep.2 (Refine.repExtList_mono e40 hPaccR)) (transfer_aggr (ob := evLast))
  have hPoEq : pinnedOpenings S.params.pinning z0 q.logDegrees S.params.logBlowup
      (selectActiveCircuits S.circuits q.active).circuits
      (selectActivePrep S.prepIndices q.active).prepIndices pins q.stage1Opened q.preprocessedOpened =
      { ok := 1
        stage1 := pinStage1 S.params.pinning q.stage1Opened mp
        prepOpt := pinPrep S.params.pinning q.preprocessedOpened fp } := by
    rcases hPin01 with hp0 | hp1
    · exact pinnedOpenings_unpinned (by omega) z0 q.logDegrees S.params.logBlowup _ _ pins
        q.stage1Opened q.preprocessedOpened mp fp
    · obtain ⟨hPpt, hSp, rfl, rfl⟩ := hPinEq hp1
      rw [hp1]
      exact pinnedOpenings_pinned hPpt hSp (hPinsFit hp1)
  have hShardEq : verifyShardWithFloorF fuel 1 S hd shard q inp lch fch z0 pins =
      { ok := 1, lastAcc := lastAcc q.intermediateAccs } := by
    unfold verifyShardWithFloorF
    have hMlaNe0 : S.params.maxLogArity ≠ 0 := by omega
    have hMlaLe3' : ¬ (S.params.maxLogArity > 3) := by omega
    have hLbGe1 : ¬ (S.params.logBlowup < 1) := by have := hKf.lb_pos; omega
    have hNqGe1 : ¬ (S.params.numQueries < 1) := by have := hKf.nq_pos; omega
    have hCpLe32 : ¬ (S.params.commitPowBits > 32) := by have := hKf.cp_le; omega
    have hQpLe32 : ¬ (S.params.queryPowBits > 32) := by have := hKf.qp_le; omega
    simp only [hChEq, hMlaLe3', hLbGe1, hNqGe1, hCpLe32, hQpLe32, hFloor, hNcPos, hS1Len,
      hS2Len, hQLen, hBits1, hActLenEq', hAcOk, hApOk, hAcLenEq', hSameAct, hSameCap, hSameLds,
      hLdOk, hCoEqLds, hSfsOk, hZetaNz, hClAccOk, hOodOk, hPoEq, hPcsOk,
      bne_self_eq_false, Nat.one_ne_zero, Bool.false_eq_true, Bool.or_self, ↓reduceIte, beq_iff_eq]
    rcases hPrepMatch with ⟨h1, h2⟩ | ⟨_, _, h1, h2⟩ <;> simp [h1, h2, hMlaNe0]
  rw [hShardEq]
  exact ⟨extAll, rfl, by rw [hm41]; exact repExt_iff_rep.1 hLastR⟩

private theorem verify_shards_narrow_leF (fuel : Nat) (n : Nat) :
    ∀ {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
      {inp : ByteList} {lch fch z0 acc : ExtGl}
      {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)},
    cs.length ≤ n →
    ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv →
    OodKeyOk S.circuits S.prepIndices →
    (∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18) →
    byteListLen inp < 2 ^ 58 →
    (S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17) →
    shard + (headersL H).length < 2 ^ 32 →
    Refine.StarkVerifier.RepExt h acc av →
    ObsFn NarrowRec.W "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs →
    Bounded cs → SampleBound fuel cs →
    Heap.Extends h h' ∧
      (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      Refine.StarkVerifier.RepExt h' (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r := by
  induction n with
  | zero =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx
      _ _ _ _ _ hacc ob _ _
    rcases NarrowRec.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hcalls⟩
    · have eH : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::ShardHeader>» =
          Refine.headerNodeEnum := by decide +kernel
      have eP : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::Proof>» =
          Refine.proofNodeEnum := by decide +kernel
      rw [eH] at ldH; rw [eP] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorF], by
        simpa [verifyShardsWithFloorF] using hacc⟩
    · subst hcalls; simp at hcs
  | succ n ih =>
    intro S H P N shard inp lch fch z0 acc sv hv pv nv iv lv fv zv av r h h' cs hcs ctx
      hOod hS2w hInpLen hPinsAll hsh hacc ob hb hsamp
    rcases NarrowRec.Obs.«StarkVerifier::verify_shards».obs ob with
      ⟨ldH, ldP, hr, hh, -⟩ |
      ⟨xh, xhr, xp, xpr, m1, csNP, xpins, xprest, vR, m2, csVS, csRec, vS, vA, m3, csAdd,
        ldH, ldP, eNP, eVS, hAdd, eAdd, eRec, hcalls⟩
    · have eH : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::ShardHeader>» =
          Refine.headerNodeEnum := by decide +kernel
      have eP : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::Proof>» =
          Refine.proofNodeEnum := by decide +kernel
      rw [eH] at ldH; rw [eP] at ldP
      have e1 := headers_eq_nil (by rw [headersL_toL]; exact repList_nil ctx.headers ldH)
      have e2 := proofs_eq_nil (by rw [proofsL_toL]; exact repList_nil ctx.proofs ldP)
      subst e1 e2 hr hh
      exact ⟨Heap.Extends.refl _, by simp [verifyShardsWithFloorF], by
        simpa [verifyShardsWithFloorF] using hacc⟩
    · have eH : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::ShardHeader>» =
          Refine.headerNodeEnum := by decide +kernel
      have eP : NarrowRec.Obs.Names.«Lists::Node<ProofDeserialize::Proof>» =
          Refine.proofNodeEnum := by decide +kernel
      rw [eH] at ldH; rw [eP] at ldP
      obtain ⟨hd, hds, eH', hhd, hHr⟩ := repList_cons ctx.headers ldH
      obtain ⟨q, qs, eP', hq, hPr⟩ := repList_cons ctx.proofs ldP
      obtain ⟨Hr, rfl, eHr⟩ := headers_toL_cons eH'
      obtain ⟨Pr, rfl, ePr⟩ := proofs_toL_cons eP'
      have sub : ∀ {c : Call F} {l : List (Call F)}, c ∈ l →
          (l = csNP ∨ l = csVS ∨ l = csAdd ∨ l = csRec) → c ∈ cs := by
        intro c l hc hl; rw [hcalls]
        rcases hl with rfl | rfl | rfl | rfl <;> simp [hc]
      have hlen : csRec.length ≤ n := by
        rw [hcalls] at hcs; simp only [List.length_cons, List.length_append] at hcs; omega
      obtain ⟨x1, pv1, rv1, hpr, hpins, hrest⟩ := next_pins_refines ctx.pinned
        (transfer_aggr (ob := eNP))
      simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hpr
      obtain ⟨rfl, rfl⟩ := hpr
      have hlenH : (headersL (.cons hd Hr)).length = hds.length + 1 := by
        simp [headersL, headersL_toL, eHr]
      have hShardLt : shard < 2 ^ 32 := by omega
      obtain ⟨x2, hok, hlast⟩ := verify_shard_narrow_refinesF (fuel := fuel)
        (Refine.repSys_mono x1 ctx.sys) ctx.sysOk hOod hS2w
        (repShardHeader_mono x1 hhd) (ctx.headersWf hd (by simp [headersL])) hShardLt
        (Refine.repProof_mono x1 hq) (ctx.proofsWf q (by simp [proofsL]))
        (RepBytes.mono x1 ctx.input) hInpLen
        (Refine.StarkVerifier.repExt_mono x1 ctx.lch)
        (Refine.StarkVerifier.repExt_mono x1 ctx.fch)
        (Refine.StarkVerifier.repExt_mono x1 ctx.z0)
        (repExtListList_iff_rep.1 hpins) (nextPins_wf ctx.pinnedWf)
        (fun hp1 => nNextPins_small (hPinsAll hp1))
        eVS (hb.mono fun c hc => sub hc (.inr (.inl rfl)))
        (hsamp.mono fun c hc => sub hc (.inr (.inl rfl)))
      have hS := natV_add_one hAdd
      subst hS
      obtain ⟨x3, hsum⟩ := eg3Add_leaf (Refine.StarkVerifier.repExt_mono (x1.trans x2) hacc) hlast
        (transfer_aggr (ob := eAdd))
      have x123 := x1.trans (x2.trans x3)
      have ctx' : ShardsCtx S Hr Pr (restPins N) inp lch fch z0 m3 sv xhr xpr xprest iv lv fv zv :=
        { sys := Refine.repSys_mono x123 ctx.sys
          sysOk := ctx.sysOk
          headers := by
            show RepList Refine.headerNodeEnum Refine.RepShardHeader _ Hr.toL _
            rw [eHr]
            exact repList_heapMono₂ _ repShardHeader_mono x123 hHr
          headersWf := fun hd' hm => ctx.headersWf hd' (by simp [headersL]; exact .inr hm)
          proofs := by
            show RepList Refine.proofNodeEnum Refine.RepProof _ Pr.toL _
            rw [ePr]
            exact repList_heapMono₂ _ Refine.repProof_mono x123 hPr
          proofsWf := fun q' hm => ctx.proofsWf q' (by simp [proofsL]; exact .inr hm)
          pinned := Refine.StarkVerifier.repRound_mono (x2.trans x3) hrest
          pinnedWf := restPins_wf ctx.pinnedWf
          input := RepBytes.mono x123 ctx.input
          lch := Refine.StarkVerifier.repExt_mono x123 ctx.lch
          fch := Refine.StarkVerifier.repExt_mono x123 ctx.fch
          z0 := Refine.StarkVerifier.repExt_mono x123 ctx.z0 }
      have hsh' : shard + 1 + (headersL Hr).length < 2 ^ 32 := by
        rw [hlenH] at hsh; rw [headersL_toL, eHr]; omega
      obtain ⟨x4, hok', hlast'⟩ := ih hlen ctx' hOod hS2w hInpLen
        (fun hp1 => nRestPins_small (hPinsAll hp1)) hsh' hsum eRec
        (hb.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
        (hsamp.mono fun c hc => sub hc (.inr (.inr (.inr rfl))))
      refine ⟨x123.trans x4, ?_, ?_⟩
      · simp only [verifyShardsWithFloorF, hok]; simpa using hok'
      · simp only [verifyShardsWithFloorF, hok]; simpa using hlast'

private theorem verify_shards_narrow_refinesF {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {P : ShardProofList} {N : OpenedRound} {shard : Nat}
    {inp : ByteList} {lch fch z0 acc : ExtGl}
    {sv hv pv nv iv lv fv zv av r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ctx : ShardsCtx S H P N inp lch fch z0 h sv hv pv nv iv lv fv zv)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hInpLen : byteListLen inp < 2 ^ 58)
    (hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ N.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17)
    (hsh : shard + (headersL H).length < 2 ^ 32) (hacc : Refine.StarkVerifier.RepExt h acc av)
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_shards"
      [sv, hv, pv, nv, natV shard, iv, lv, fv, zv, av] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧
      (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).ok = 1 ∧
      Refine.StarkVerifier.RepExt h' (verifyShardsWithFloorF fuel 1 S H P N shard inp lch fch z0 acc).lastAcc r :=
  verify_shards_narrow_leF fuel cs.length (le_refl _) ctx hOod hS2w hInpLen hPinsAll hsh hacc ob hb hsamp

private theorem batch_challenges_narrow_segF {fuel : Nat}
    {S : SysKey} {H : ShardHeaderList} {M : BatchMessageList} {N : OpenedRound}
    {sv capv xPar xTl xC xCom xIdx hv mv pv bv nv xZ xL xF xIn : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.StarkVerifier.RepSys h S sv) (hSok : SysOk S) (hTl : Refine.RepU64List h S.transcriptLimbs xTl)
    (hC : RepSysCircuits h S.circuits xC) (hIdx : RepOptIdxs h S.prepIndices xIdx)
    (hcap : RepDigestList h (optCommitCap S.prepCommit) capv)
    (hH : RepHeaders h H hv) (hHlen : (headersL H).length ≤ 65536)
    (hHok : ∀ hd ∈ headersL H, Refine.StarkVerifier.HeaderOk hd)
    (hM : RepMessages h M mv) (hMok : MessagesOk M)
    (hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit) H M)
    (hN : Refine.StarkVerifier.RepRound h N nv) (wfN : ProofDes.PinnedWf countBound S.params.pinning N)
    (seg : NarrowRec.Obs.«StarkVerifier::verify_batch».Seg_pgmiovbd capv xPar xTl
      xC xCom xIdx hv mv pv nv sv bv h (.tuple [xZ, xL, xF, xIn]) h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ (batchChallengesF fuel S H M N).ok = 1 ∧
      byteListLen (batchChallengesF fuel S H M N).input = 56 ∧
      (S.params.pinning = 1 → pinsOk S.circuits S.prepIndices H N = 1) ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesF fuel S H M N).z0 xZ ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesF fuel S H M N).lch xL ∧
      Refine.StarkVerifier.RepExt h' (batchChallengesF fuel S H M N).fch xF ∧
      RepBytes h' (batchChallengesF fuel S H M N).input xIn := by
  have hpinC : Refine.Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : Refine.p = 18446744069414584321 := rfl
    unfold Refine.Canon; omega
  have hHn32 : (headersL H).length < 2 ^ 32 := by omega
  cases seg with
  | n0 m1 cs1 m2 cs2 l f i ePin ldN eFs hr hh hcalls =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS (transfer_aggr (ob := ePin))
    have hp0 : S.params.pinning = 0 :=
      Refine.natCast_inj hpinC (by simp [Refine.Canon, Refine.p])
        (by simpa using (Value.field.inj hpin).symm)
    have eR : NarrowRec.Obs.Names.«Lists::Node<&Lists::Node<&Lists::Node<[Field; 3]>>>» =
        roundNodeEnum := by decide +kernel
    rw [eR] at ldN
    have hN0 := round_eq_nil (repList_nil hN ldN)
    subst hN0 hh
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr
    obtain ⟨x, hok, hlen56, l', f', i', hr', hl, hf, hi⟩ :=
      Refine.Transcript.batch_fiat_shamir_refinesF (fuel := fuel) hTl hcap hH hM hHok hHn32 hMok
        hBinp (hsamp.mono fun c hc => by rw [hcalls]; simp [hc]) (transfer_aggr (ob := eFs))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesF fuel S H M .nil =
        let bfs := batchFiatShamirF fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M
        { ok := bfs.ok, z0 := extZero, lch := bfs.lch, fch := bfs.fch, input := bfs.input } := by
      simp [batchChallengesF, hp0]
    rw [hbc]
    exact ⟨x, hok, hlen56, fun h1 => by omega, ⟨extV_extZero.symm, extOk_zero⟩, hl, hf, hi⟩
  | n1 m1 cs1 v m2 cs2 cs3 ePin ePins hv1 eFs hcalls =>
    obtain ⟨rfl, hpin⟩ := sys_pinning_refines hS (transfer_aggr (ob := ePin))
    have hp1 : S.params.pinning = 1 := natV_eq_one' hpinC hpin.symm
    have wfN' : ProofDes.OpenedRoundWf countBound N := by
      rcases wfN with ⟨h0, -⟩ | ⟨-, w⟩; omega; exact w
    obtain ⟨rfl, rfl⟩ := pins_ok_refines len3_leaf H hC hIdx hH hN wfN' hSok.widths
      (transfer_aggr (ob := ePins))
    have hpo : pinsOk S.circuits S.prepIndices H N = 1 := by
      rcases pinsOk_bit S.circuits S.prepIndices H N with e | e
      · rw [e] at hv1; simp [natV] at hv1
      · exact e
    have hPinInp := (pinsInputOk_of_pinsOk hSok hHlen hpo).1
    obtain ⟨x, hok, hlen56, z', l', f', i', hr', hz, hl, hf, hi⟩ :=
      Refine.Transcript.pinned_fiat_shamir_refinesF (fuel := fuel) hTl hcap hH hM hN hHok hHn32
        hMok hBinp hPinInp (hb.mono fun c hc => by rw [hcalls]; simp [hc])
        (hsamp.mono fun c hc => by rw [hcalls]; simp [hc]) (transfer_aggr (ob := eFs))
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hr'
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hr'
    have hbc : batchChallengesF fuel S H M N =
        pinnedFiatShamirF fuel S.transcriptLimbs (optCommitCap S.prepCommit) H M N := by
      simp [batchChallengesF, hp1, hpo]
    rw [hbc]
    exact ⟨x, hok, hlen56, fun _ => hpo, hz, hl, hf, hi⟩

private theorem verify_batch_narrow_claims_refines {B : BatchProof} {sv bv r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)}
    (hBr : Refine.RepBatch h B bv)
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_batch" [sv, bv] h r h' cs) :
    Heap.Extends h h' ∧ Refine.RepU64ListList h' (batchClaims B.headers) r := by
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, -, -, -⟩ := id hB
  rcases NarrowRec.Obs.«StarkVerifier::verify_batch».obs ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, vLen, m1, csLen, vBnd, m3, csBnd, vBud, m4, csBud, vLP,
      vLH, m5, csLP, m6, csLH, vPr, m7, csPr, xPar, xTl, xC, xCom, xIdx, vW, m8, csW, vCap, m9,
      csCap, m10, csSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, vTot, m12, csSh, vZ, m13, csZ, csCl,
      hbat, eLen, eCnt, _, eBnd, _, eBud, _, eLP, eLH, _, ePr, _, _, eW, _, eCap,
      seg, eAcc, eSh, eZ, _, eCl, _⟩
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  have xSeg : Heap.Extends m9 m10 := by
    cases seg with
    | n0 _ _ _ _ _ _ _ ePin _ eFs _ hh _ =>
      subst hh; exact ePin.heap_extends.trans eFs.heap_extends
    | n1 _ _ _ _ _ _ ePin ePins _ eFs _ =>
      exact (ePin.heap_extends.trans ePins.heap_extends).trans eFs.heap_extends
  have ext13 : Heap.Extends h m13 :=
    (((((((((((eLen.heap_extends.trans eCnt.heap_extends).trans eBnd.heap_extends).trans
      eBud.heap_extends).trans eLP.heap_extends).trans eLH.heap_extends).trans
      ePr.heap_extends).trans eW.heap_extends).trans eCap.heap_extends).trans
      xSeg).trans eAcc.heap_extends).trans eSh.heap_extends).trans eZ.heap_extends
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers (repHeaders_mono ext13 hH)
    (transfer_aggr (ob := eCl))
  exact ⟨ext13.trans x14, hcl⟩

private theorem verify_batch_narrow_refinesF {fuel : Nat} {S : SysKey} {B : BatchProof}
    {sv bv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hSr : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hBr : Refine.RepBatch h B bv)
    (hBok : ProofDes.BatchProofOk S.params.pinning B)
    (hClTotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32))
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_batch" [sv, bv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ (verifyBatchWithFloorF fuel 1 S B).ok = 1 ∧
      Refine.RepU64ListList h' (verifyBatchWithFloorF fuel 1 S B).claims r := by
  have hS := repSys_of_rep hSr
  have hB := repBatch_of_rep hBr
  obtain ⟨xH0, xM0, xP0, xN0, hbv, hH, hM, hP, hN⟩ := id hB
  have hHP : Refine.RepShardHeaderList h B.headers xH0 ∧ Refine.RepProofList h B.proofs xP0 := by
    obtain ⟨a, b, c, d, hv', ha, -, hc, -⟩ := hBr
    rw [hbv] at hv'
    simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hv'
    obtain ⟨rfl, -, rfl, -⟩ := hv'
    exact ⟨ha, hc⟩
  obtain ⟨xPar0, xTl0, xC0, xCom0, xIdx0, hsv, hPar, hTl, hC, hCom, hIdx⟩ := id hS
  obtain ⟨wfH, wfM, wfP, wfN⟩ := hBok
  rcases NarrowRec.Obs.«StarkVerifier::verify_batch».obs ob with
    ⟨xH, xM, xP, xN, vCnt, m2, csCnt, vLen, m1, csLen, vBnd, m3, csBnd, vBud, m4, csBud, vLP,
      vLH, m5, csLP, m6, csLH, vPr, m7, csPr, xPar, xTl, xC, xCom, xIdx, vW, m8, csW, vCap, m9,
      csCap, m10, csSeg, xZ, xL, xF, xIn, vAcc, m11, csAcc, vTot, m12, csSh, vZ, m13, csZ, csCl,
      hbat, eLen, eCnt, hCnt, eBnd, hBnd, eBud, hBud, eLP, eLH, hLeq, ePr, hPr, hsys, eW, hW, eCap,
      seg, eAcc, eSh, eZ, hZ, eCl, hcalls⟩
  have sub : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → Bounded l := fun hl => hb.mono hl
  have subS : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → SampleBound fuel l := fun hl => hsamp.mono hl
  rw [hbv] at hbat
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hbat
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hbat
  rw [hsv] at hsys
  simp only [Value.construct.injEq, List.cons.injEq, true_and, and_true] at hsys
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hsys
  -- 1. shard count
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader hH
    (transfer_aggr_sym (name := "Lists::length")
      (targs := [.named "ProofDeserialize::ShardHeader" []]) (ob := eLen))
  have hnB : (headersL B.headers).length < countBound := wfH.1
  have hp : Refine.p = 18446744069414584321 := rfl
  have hcb : countBound = 2 ^ 56 := rfl
  have hnp : (headersL B.headers).length < Refine.p := by omega
  obtain ⟨x2, hcnt⟩ := shardCountLeaf (transfer_aggr (ob := eCnt))
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hcnt1 := hcnt hCnt
  rw [Refine.StarkVerifier.val_natCast hnp] at hcnt1
  have hHlenLe : (headersL B.headers).length ≤ 65536 := by
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · rename_i hne
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hne
      omega
  -- 2. key & header bounds, row budget
  obtain ⟨x3, hbnd⟩ := batchBoundsLeaf_of_lookupCounts (Refine.StarkVerifier.repSys_mono x2 hS) hSok
    hSok.lookupCounts (repHeaders_mono x2 hH) (transfer_aggr (ob := eBnd))
  have hbnd1 := hbnd hBnd
  have x23 := x2.trans x3
  obtain ⟨x4, hbud⟩ := rowBudgetLeaf (Refine.StarkVerifier.repSys_mono x23 hS) hSok (repHeaders_mono x23 hH) wfH hbnd1
    (transfer_aggr (ob := eBud)) (sub fun c hc => by rw [hcalls]; simp [hc])
  have hbud1 := hbud hBud
  have x24 := x23.trans x4
  obtain ⟨hlk, hrows⟩ : ¬ (lookupsCountOk S.circuits == 0) = true ∧
      batchRowsOk (circuitRowWeights S.circuits) B.headers 0 = 1 := by
    unfold batchBoundsOk at hbnd1
    split at hbnd1
    · simp at hbnd1
    · exact ⟨by assumption, hbnd1⟩
  -- 3. one proof per header
  obtain ⟨rfl, rfl⟩ := lenProofs_leaf Refine.StarkVerifier.RepProof (repProofs_mono x24 hP)
    (transfer_aggr_sym (name := "Lists::length")
      (targs := [.named "ProofDeserialize::Proof" []]) (ob := eLP))
  obtain ⟨rfl, rfl⟩ := lenHeaders_leaf RepHeader (repHeaders_mono x24 hH)
    (transfer_aggr_sym (name := "Lists::length")
      (targs := [.named "ProofDeserialize::ShardHeader" []]) (ob := eLH))
  have hpB : (proofsL B.proofs).length < countBound := wfP.1
  have hpl : (proofsL B.proofs).length = (headersL B.headers).length :=
    Refine.natCast_inj (by unfold Refine.Canon; omega) hnp (Value.field.inj hLeq)
  -- 4. closure messages & widths
  obtain ⟨x7, hpr⟩ := closurePairsLeaf (repMessages_mono x24 hM) wfM (transfer_aggr (ob := ePr))
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hpr1 := hpr hPr
  have x27 := x24.trans x7
  obtain ⟨x8, hw⟩ := closureWidthsLeaf (repSysCircuits_mono x27 hC) hSok (repHeaders_mono x27 hH)
    wfH (repMessages_mono x27 hM) wfM (transfer_aggr (ob := eW))
    (sub fun c hc => by rw [hcalls]; simp [hc])
  have hw1 := hw hW
  obtain ⟨x9, hcap⟩ := opt_commit_cap_refines (Refine.StarkVerifier.repOptCommit_mono (x27.trans x8) hCom)
    (transfer_aggr (ob := eCap))
  have x29 := (x27.trans x8).trans x9
  -- 5. derive HeaderOk, MessagesOk, BatchInputOk
  have hHdrBnds := batchRowsOk_header_bounds _ _ _ hrows
  have hCircLt : S.circuits.toL.length < 2 ^ 16 := by
    rw [← circuitsL_toL]; exact hSok.2.2.2.2.2.2.2.2.1
  have hClHdr := (header_claimsOk_of_batch hClTotal).1
  have hHok : ∀ hd ∈ headersL B.headers, Refine.StarkVerifier.HeaderOk hd := by
    intro hd hhd
    have hb := hHdrBnds hd hhd
    rw [nCircuitRowWeights_len] at hb
    exact ⟨by omega, (wfH.2 hd hhd).2.2.1.2, hClHdr hd hhd⟩
  have hMpair := closurePairsBoundsLeaf_closed (by rw [hpr1]; exact Nat.one_ne_zero)
  have hMok : MessagesOk B.messages :=
    ⟨by omega, fun m hm => by have := hMpair.2 m hm; omega⟩
  have hBinp : Refine.Transcript.BatchInputOk S.transcriptLimbs (optCommitCap S.prepCommit)
      B.headers B.messages := by
    refine batchInputOk_of_bounds hTlLen hCapLen hHlenLe (fun hd hhd => ?_) hClTotal hMpair
    have hb := hHdrBnds hd hhd
    rw [nCircuitRowWeights_len] at hb
    obtain ⟨d, hdEq, -⟩ := (wfH.2 hd hhd).2.1
    exact ⟨by omega, by omega, by rw [hdEq]; rfl⟩
  -- 6. batch challenges (lenient)
  obtain ⟨x10, hch, hInp56, hPo1, hz, hl, hf, hi⟩ := batch_challenges_narrow_segF (fuel := fuel)
    (Refine.StarkVerifier.repSys_mono x29 hS) hSok (Refine.repU64List_mono x29 hTl)
    (repSysCircuits_mono x29 hC) (repOptIdxs_mono x29 hIdx) hcap (repHeaders_mono x29 hH)
    hHlenLe hHok (repMessages_mono x29 hM) hMok hBinp (Refine.StarkVerifier.repRound_mono x29 hN)
    wfN seg (sub fun c hc => by rw [hcalls]; simp [hc]) (subS fun c hc => by rw [hcalls]; simp [hc])
  have x210 := x29.trans x10
  -- 7. messages accumulator
  obtain ⟨x11, hmok, hacc⟩ := messagesAccLeaf ⟨extV_extZero.symm, extOk_zero⟩
    (repMessages_mono x210 hM) wfM hl hf (transfer_aggr (ob := eAcc))
    (sub fun c hc => by rw [hcalls]; simp [hc])
  -- 8. shard loop (narrow lenient!)
  rw [← natV_zero] at eSh
  have x211 := x210.trans x11
  have ctx : ShardsCtx S B.headers B.proofs B.pinned
      (batchChallengesF fuel S B.headers B.messages B.pinned).input
      (batchChallengesF fuel S B.headers B.messages B.pinned).lch
      (batchChallengesF fuel S B.headers B.messages B.pinned).fch
      (batchChallengesF fuel S B.headers B.messages B.pinned).z0 m11 sv xH0 xP0 xN0 xIn xL xF xZ :=
    { sys := Refine.repSys_mono x211 hSr
      sysOk := hSok
      headers := Refine.repShardHeaderList_mono x211 hHP.1
      headersWf := wfH.2
      proofs := Refine.repProofList_mono x211 hHP.2
      proofsWf := wfP.2
      pinned := Refine.StarkVerifier.repRound_mono x211 hN
      pinnedWf := by
        rcases wfN with ⟨-, e⟩ | ⟨-, w⟩
        · rw [e]; simp [roundL]
        · exact w.2
      input := RepBytes.mono x11 hi
      lch := Refine.StarkVerifier.repExt_mono x11 hl
      fch := Refine.StarkVerifier.repExt_mono x11 hf
      z0 := Refine.StarkVerifier.repExt_mono x11 hz }
  have hPinsAll : S.params.pinning = 1 →
      ∀ pins ∈ B.pinned.toL, pins.toL.length < 2 ^ 16 ∧ ∀ row ∈ pins.toL, extGlListLen row < 2 ^ 17 :=
    fun hp1 => (pinsInputOk_of_pinsOk hSok hHlenLe (hPo1 hp1)).2
  obtain ⟨x12, hsok, htot⟩ := verify_shards_narrow_refinesF (fuel := fuel) (shard := 0) ctx hOod hS2w
    (by omega) hPinsAll (by omega) hacc eSh
    (sub fun c hc => by rw [hcalls]; simp [hc]) (subS fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨x13, hz0⟩ := extIsZero_leaf htot (transfer_aggr (ob := eZ))
  rw [hZ] at hz0
  have hz1 : extIsZero (verifyShardsWithFloorF fuel 1 S B.headers B.proofs B.pinned 0
      (batchChallengesF fuel S B.headers B.messages B.pinned).input
      (batchChallengesF fuel S B.headers B.messages B.pinned).lch
      (batchChallengesF fuel S B.headers B.messages B.pinned).fch
      (batchChallengesF fuel S B.headers B.messages B.pinned).z0
      (messagesAcc extZero B.messages (batchChallengesF fuel S B.headers B.messages B.pinned).lch
        (batchChallengesF fuel S B.headers B.messages B.pinned).fch).lastAcc).lastAcc = 1 := by
    rcases extIsZero_bit _ with e | e
    · rw [e] at hz0; simp [natV] at hz0
    · exact e
  -- 9. claims
  obtain ⟨x14, hcl⟩ := batch_claims_refines concatClaims_leaf B.headers
    (repHeaders_mono (x211.trans (x12.trans x13)) hH) (transfer_aggr (ob := eCl))
  -- 10. assemble verifyBatchWithFloorF fuel 1 S B
  have hcnt2 : ¬ ((shardHeaderListLen B.headers == 0 || shardHeaderListLen B.headers > 65536) = true) := by
    rw [Refine.StarkVerifier.shardHeaderListLen_eq]
    unfold shardCountOk at hcnt1
    split at hcnt1
    · simp at hcnt1
    · assumption
  have hcw : ¬ (((assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).fst == 0 ||
      (assertClosureWidthsLoop B.messages (systemRomWidths S.circuits) 0).snd >
        shardHeaderListLen B.headers * natListLen (systemRomWidths S.circuits)) = true) := by
    unfold closureWidthsOk at hw1; simp only at hw1
    split at hw1
    · simp at hw1
    · assumption
  have hpl' : shardProofListLen B.proofs = shardHeaderListLen B.headers := by
    rw [Refine.StarkVerifier.shardProofListLen_eq, Refine.StarkVerifier.shardHeaderListLen_eq, hpl]
  have hmir : verifyBatchWithFloorF fuel 1 S B = { ok := 1, claims := batchClaims B.headers } := by
    unfold verifyBatchWithFloorF
    simp [hcnt2, hpl', hlk, hrows, hbud1, hpr1, hcw, hch, hmok, hsok, hz1]
  refine ⟨x211.trans (x12.trans (x13.trans x14)), by rw [hmir], by rw [hmir]; exact hcl⟩

private theorem verify_batch_at_narrow_refinesF {fuel : Nat} {S : SysKey} {C : U64ListList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hS : Refine.RepSys h S sv) (hSok : SysOk S)
    (hOod : OodKeyOk S.circuits S.prepIndices)
    (hS2w : ∀ c ∈ S.circuits.toL, c.stage2Width < 2 ^ 18)
    (hTlLen : S.transcriptLimbs.toL.length < 2 ^ 20)
    (hCapLen : (digestsL (optCommitCap S.prepCommit)).length ≤ 1)
    (hC : Refine.RepU64ListList h C cv) (hCtotal : ClaimsTotalOk C (2 ^ 32))
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ B : BatchProof, ProofDes.BatchProofOk S.params.pinning B ∧
        (verifyBatchWithFloorF fuel 1 S B).ok = 1 ∧
        assertSameClaims (verifyBatchWithFloorF fuel 1 S B).claims C = 1 := by
  have ext := ob.heap_extends
  obtain ⟨m1, cs1, vpin, m0, cs0, xb, xstop, vadd, vfound, m2, cs2, vsame, m3, cs3, ePin, eRead,
    hadd, hstop, eVer, eSame, hsame, hr, hh, hcalls⟩ :=
    NarrowRec.Obs.«StarkVerifier::verify_batch_at».obs ob
  have hpinC : Refine.Canon S.params.pinning := by
    have := hSok.2.2.2.2.2.2.2.1
    have hp : Refine.p = 18446744069414584321 := rfl
    unfold Refine.Canon; omega
  obtain ⟨rfl, rfl⟩ := sys_pinning_refines (repSys_of_rep hS) (transfer_aggr (ob := ePin))
  obtain ⟨x1, B, bv, hok, hB, hrb⟩ :=
    Refine.ProofDes.read_batch_shape_rep hpinC (transfer_aggr (ob := eRead)).erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hrb
  obtain ⟨rfl, -⟩ := hrb
  obtain ⟨x2', hcl'⟩ := verify_batch_narrow_claims_refines hB eVer
  obtain ⟨-, hsame1, -⟩ := Refine.Mmcs.assert_same_claims_refines
    (transfer_aggr (ob := eSame)).erase hcl' (Refine.repU64ListList_mono (x1.trans x2') hC)
  have hBtotal : ClaimsTotalOk (batchClaims B.headers) (2 ^ 32) :=
    claimsTotalOk_of_same hsame1 hCtotal
  obtain ⟨x2, hvok, hcl⟩ := verify_batch_narrow_refinesF (fuel := fuel)
    (Refine.repSys_mono x1 hS) hSok hOod hS2w hTlLen hCapLen hB hok hBtotal eVer
    (hb.mono fun c hc => by rw [hcalls]; simp [hc])
    (hsamp.mono fun c hc => by rw [hcalls]; simp [hc])
  obtain ⟨-, hsame2, -⟩ := Refine.Mmcs.assert_same_claims_refines
    (transfer_aggr (ob := eSame)).erase hcl (Refine.repU64ListList_mono (x1.trans x2) hC)
  exact ⟨ext, hr, B, hok, hvok, hsame2⟩

/-- **Byte-core refinement of `StarkVerifier::verify_batch_at` in `NarrowRec.W` for ANY sampler
fuel `fuel`**: produces a canonical proof `ByteArray` accepted by `verifyBatchBytesCoreF fuel 1`. -/
theorem verify_batch_at_narrow_coreF {fuel : Nat} {kb cb : ByteList} {i : F}
    {sv lenv cv r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (hSys : (readSystem kb).ok = 1) (hCl : (readClaims cb).ok = 1)
    (hS : Refine.RepSys h (readSystem kb).val sv)
    (hC : Refine.RepU64ListList h (readClaims cb).val cv)
    (hCtotal : ClaimsTotalOk (readClaims cb).val (2 ^ 32))
    (ob : ObsFn NarrowRec.W "StarkVerifier::verify_batch_at" [sv, .field i, lenv, cv] h r h' cs)
    (hb : Bounded cs) (hsamp : SampleBound fuel cs) :
    Heap.Extends h h' ∧ r = .field 1 ∧
      ∃ pb : ByteArray,
        verifyBatchBytesCoreF fuel 1 kb cb (WireBridge.ofBytes pb.data.toList) = 1 := by
  obtain ⟨hSok, hOod, hS2w, hTlLen, hCapLen⟩ := readSystem_extra_ok hSys
  obtain ⟨ext, hr, B, hBok, hvok, hsame⟩ :=
    verify_batch_at_narrow_refinesF hS hSok hOod hS2w hTlLen hCapLen hC hCtotal ob hb hsamp
  obtain ⟨pb, -, hcore⟩ := verifyBatchBytesCoreF_of_accept hSys hCl hBok hvok hsame hCtotal.toShort
  exact ⟨ext, hr, pb, hcore⟩

end StarkVerifierOuterHop

/-! ## Section 6: Top-level entry refinement (`MultiStark::verify_multi_stark_proof` in `NarrowRec.W`) -/

section NarrowEntry

private theorem nDigest8OfWords_of_digestWV_eq {a : Digest8} {w : Digest32Words}
    (h : IxVM.Refinement.digestValue a = Refine.Aggregation.digestWV w) :
    digest8OfWords w = a := by
  simp only [IxVM.Refinement.digestValue, Refine.Aggregation.digestWV, Refine.natV, List.ofFn_succ,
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

private theorem nRepBytes_nil_of_load_nil {h : Heap F} {bs : ByteList} {v : SourceValue F}
    (hb : Refine.RepBytes h bs v)
    (ld : loadValue h v = .ok (.construct IxVM.Refinement.byteStreamEnum "Nil" [])) :
    bs = .nil := by
  obtain ⟨l, rfl, hstr⟩ := hb
  cases hstr with
  | nil _ => rfl
  | cons cell _ _ => simp [loadValue, cell] at ld

private theorem nByteArray_of_list_size (l : List UInt8) :
    (⟨l.toArray⟩ : ByteArray).size = l.length := by
  simp [ByteArray.size]

private theorem nByteArray_of_list_toList (l : List UInt8) :
    (⟨l.toArray⟩ : ByteArray).data.toList = l := by
  simp

private theorem verify_multi_stark_proof_narrow_noControl :
    ControlLower.hasControl NarrowRec.Entry.verify_multi_stark_proof.body = false := by
  decide +kernel

set_option maxHeartbeats 2000000 in
/-- **Inversion of `MultiStark::verify_multi_stark_proof` in `NarrowRec.W`**: unpacks the
straight-line entry body, transfers all shared sub-calls into `MultiStarkSource.Aggregate.W` via
`narrow_to_aggr_obs`, transfers both `Blake3::hash` calls via `narrow_blake3_hash_to_aggr`
(closing the `Blake3Narrow` delta), and retains `StarkVerifier::verify_batch_at` in `NarrowRec.W`
for multi-arity outer-hop refinement. -/
theorem verify_multi_stark_proof_narrow_obs {sdV cdV r : SourceValue F} {h h' : Heap F}
    {cs : List (Call F)}
    (ob : ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry [sdV, cdV] h r h' cs) :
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
      ObsFn NarrowRec.W "StarkVerifier::verify_batch_at"
        [sysV, .field idx, .field len, claimsV] m8 (.field 1) h' cs9 ∧
      cs1 ⊆ cs ∧ cs5 ⊆ cs ∧ cs8 ⊆ cs ∧ cs9 ⊆ cs := by
  have body := ob.function_inv NarrowRec.Entry.verify_multi_stark_proof.lookup
    verify_multi_stark_proof_narrow_noControl
  simp only [NarrowRec.Entry.verify_multi_stark_proof] at body
  -- 1. let (idx, len) = hint::<(Field, Field)>("stark.io.info", (0, 0));
  obtain ⟨v1, m0a, bs1, c1a, c1b, d1h, mt1, d2, hc1⟩ := body.letValue_inv
  obtain ⟨_, c1val, d1k, ht1, rfl⟩ := d1h.hint_inv
  obtain ⟨_, a1k, rfl⟩ := d1k.tuple_inv
  obtain ⟨_, _, _, _, _, rfl, d1k0, a1k1, rfl⟩ := a1k.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d1k1, a1k2, rfl⟩ := a1k1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d1k1.literal_inv
  obtain ⟨rfl, rfl, rfl⟩ := a1k2.nil_inv
  obtain ⟨idx, len, hc1v⟩ := hint_pair_fields (w := NarrowRec.source)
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
  obtain ⟨sidx, slen, hc2v⟩ := hint_pair_fields (w := NarrowRec.source)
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
  obtain ⟨cidx, clen, hc7v⟩ := hint_pair_fields (w := NarrowRec.source)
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
  -- Transfer shared sub-calls via `narrow_to_aggr_obs` and `Blake3::hash` via `narrow_blake3_hash_to_aggr`,
  -- while keeping `StarkVerifier::verify_batch_at` in `NarrowRec.W`!
  have tRbs1 := transfer_aggr (ob := evRbs1)
  have tHash1 := narrow_blake3_hash_to_aggr evHash1
  have tPack1 := transfer_aggr (ob := evPack1)
  have tSys := transfer_aggr (ob := evSys)
  have tRbs2 := transfer_aggr (ob := evRbs2)
  have tHash2 := narrow_blake3_hash_to_aggr evHash2
  have tPack2 := transfer_aggr (ob := evPack2)
  have tCl := transfer_aggr (ob := evCl)
  refine ⟨rfl, idx, len, sidx, slen, cidx, clen, sbytes, dh1, sysV, srest, cbytes, dh2,
    claimsV, crest, _, _, _, _, _, _, _, _, cs1, cs2, cs3, cs4, cs5, cs6, cs7, cs8, cs9,
    tRbs1, tHash1, tPack1, tSys, hldS, tRbs2, tHash2, tPack2, tCl, hldC, evBat,
    ?_, ?_, ?_, ?_⟩
  · intro c hc; rw [hc1, hc2, hc3, hc3a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc8a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc10a]; simp [hc]
  · intro c hc; rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10, hc11, hc12, hc12a, hc12v]
    simp [hc]

/-- **Core refinement of `MultiStark.StarkShrinkNarrow.recursionProgram` at arbitrary sampler fuel
`fuel`**: exact counterpart of `Refine.Outer.verify_multi_stark_proof_refinesF` for `NarrowRec.W`,
bridging `Blake3Narrow`, multi-arity `PcsMultiArity` (`la ∈ {1, 2, 3}`, `lfp ≤ 8`), and
`StarkVerifierOuterHop` directly against `Refine.Lenient.verifyMultiStarkProofPureF fuel`. -/
theorem verify_multi_stark_proof_narrow_refinesF {fuel : Nat} {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry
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
    hsub1, hsub5, hsub8, hsub9⟩ := verify_multi_stark_proof_narrow_obs ob
  have hfb : Refine.FieldArgsBounded calls Refine.callBound := fieldArgsBounded_of_retainedRec hb
  -- 1. System bytes stream and BLAKE3 digest (via `narrow_blake3_hash_to_aggr`)
  obtain ⟨e1, kl, hklLen, hstK⟩ := read_byte_stream_bounded evRbs1 (hfb.mono hsub1)
  have hkl64 : kl.length < 2 ^ 64 := lt_of_le_of_lt hklLen (by decide)
  obtain ⟨e2, hsdEq⟩ := Refine.Aggregation.pack_hash_spec hstK hkl64 evH1.erase evP1.erase
  let kb : ByteArray := ⟨kl.toArray⟩
  let sd : Digest32Words := packDigest (blake3HashBytes (ofBytes kl))
  have hkbSize : kb.size ≤ 8 * Refine.callBound + 7 := by rw [nByteArray_of_list_size]; exact hklLen
  have hkb64 : kb.size < 2 ^ 64 := lt_of_le_of_lt hkbSize (by decide)
  have hsdA : digest8OfWords sd = a := nDigest8OfWords_of_digestWV_eq hsdEq
  have hkbDig : packDigest8 (Address.blake3Pure kb) = a := by
    rw [packDigest8_blake3Pure_eq kb hkb64, nByteArray_of_list_toList]; exact hsdA
  -- 2. `SystemDeserialize::read_system` with empty remainder
  have hkbRep : Refine.RepBytes m3 (ofBytes kl) sbytes := ⟨kl, rfl, stream_mono e2 hstK⟩
  obtain ⟨e3, sysV', srest', rbS, htupleS, hrbS, hsysNil⟩ :=
    Refine.SystemDeserialize.read_system_refines evSys.erase hkbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleS
  obtain ⟨rfl, rfl⟩ := htupleS
  have hrbSnil : rbS = .nil := nRepBytes_nil_of_load_nil hrbS hldS
  obtain ⟨hSysOk, hSysRep⟩ := hsysNil hrbSnil
  -- 3. Claims bytes stream and BLAKE3 digest (via `narrow_blake3_hash_to_aggr`)
  obtain ⟨e4, cl, hclLen, hstC⟩ := read_byte_stream_bounded evRbs2 (hfb.mono hsub5)
  have hcl64 : cl.length < 2 ^ 64 := lt_of_le_of_lt hclLen (by decide)
  obtain ⟨e5, hcdEq⟩ := Refine.Aggregation.pack_hash_spec hstC hcl64 evH2.erase evP2.erase
  let cb : ByteArray := ⟨cl.toArray⟩
  let cd : Digest32Words := packDigest (blake3HashBytes (ofBytes cl))
  have hcbSize : cb.size ≤ 8 * Refine.callBound + 7 := by rw [nByteArray_of_list_size]; exact hclLen
  have hcb64 : cb.size < 2 ^ 64 := lt_of_le_of_lt hcbSize (by decide)
  have hcdB : digest8OfWords cd = b := nDigest8OfWords_of_digestWV_eq hcdEq
  have hcbDig : packDigest8 (Address.blake3Pure cb) = b := by
    rw [packDigest8_blake3Pure_eq cb hcb64, nByteArray_of_list_toList]; exact hcdB
  -- 4. `StarkVerifier::read_claims` (lax) with empty remainder
  have hcbRep : Refine.RepBytes m7 (ofBytes cl) cbytes := ⟨cl, rfl, stream_mono e5 hstC⟩
  obtain ⟨e6, hClLaxOk, claimsV', crest', htupleC, hClLaxRep, hrbC⟩ :=
    Refine.StarkVerifier.read_claims_refines_lax evCl hcbRep
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htupleC
  obtain ⟨rfl, rfl⟩ := htupleC
  have hClLaxRest : (Refine.SysDes.readClaimsLax (ofBytes cl)).rest = .nil :=
    nRepBytes_nil_of_load_nil hrbC hldC
  -- 5. Thread `hSysRep` to `m8` and discharge narrow `verify_batch_at` whenever `cb.size < 2 ^ 35`
  have e48 : Heap.Extends m4 m8 := (e4.trans e5).trans e6
  refine ⟨kb, cb, sd, cd, hkbSize, hcbSize,
    by rw [nByteArray_of_list_toList], hkbDig, hsdA,
    by rw [nByteArray_of_list_toList], hcbDig, hcdB,
    by rw [nByteArray_of_list_toList]; exact hSysOk,
    by rw [nByteArray_of_list_toList]; exact hClLaxOk,
    by rw [nByteArray_of_list_toList]; exact hClLaxRest, ?_⟩
  intro hcb35
  have hcl35 : cl.length < 2 ^ 35 := by rwa [nByteArray_of_list_size] at hcb35
  have hClEq : readClaims (ofBytes cl) = Refine.SysDes.readClaimsLax (ofBytes cl) :=
    Refine.SysDes.readClaims_of_lax hClLaxOk hClLaxRest hcl35
  have hClOk : (readClaims (ofBytes cl)).ok = 1 := by rw [hClEq]; exact hClLaxOk
  have hClRep : Refine.RepU64ListList m8 (readClaims (ofBytes cl)).val claimsV := by
    rw [hClEq]; exact hClLaxRep
  have hClTotal : Refine.StarkVerifier.ClaimsTotalOk (readClaims (ofBytes cl)).val (2 ^ 32) := by
    rw [hClEq]; exact Refine.StarkVerifier.claimsTotalOk_of_readClaimsLax hClLaxOk hClLaxRest hcl35
  obtain ⟨-, -, pb, hcore⟩ := verify_batch_at_narrow_coreF (fuel := fuel) hSysOk hClOk
    (Refine.repSys_mono e48 hSysRep) hClRep hClTotal evBat
    (hfb.mono hsub9) (hsamp.mono fun c hc => hsub9 hc)
  refine ⟨pb, ?_⟩
  unfold verifyMultiStarkProofPureF
  rw [nByteArray_of_list_toList, nByteArray_of_list_toList, verifyMultiStarkProofWithFloorF_eq_one_iff]
  exact ⟨rfl, rfl, hcore⟩

/-- **Unconditional lenient refinement of `MultiStark.StarkShrinkNarrow.recursionProgram`**:
discharges `SampleBound` via `sampleBound_of_length calls` to yield `RecursionEntryMirrorLenient a b`
with zero external hypotheses. -/
theorem verify_multi_stark_proof_narrow_lenient {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    RecursionEntryMirrorLenient a b := by
  obtain ⟨kb, cb, sd, cd, hkb, hcb, hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, hacc⟩ :=
    verify_multi_stark_proof_narrow_refinesF ob hb (sampleBound_of_length calls)
  exact ⟨kb, cb, sd, cd, lt_of_le_of_lt hkb (by decide), lt_of_le_of_lt hcb (by decide),
    hsd, hka, hsda, hcd, hcbB, hcdb, hsys, hcl, hcr, fun h35 =>
      let ⟨pb, hp⟩ := hacc h35
      ⟨calls.length + 1, pb, hp⟩⟩

/-- **Source-world lenient refinement of `MultiStark.StarkShrinkNarrow.recursionProgram`**:
lifts any observed execution in `prepared.environment.source.world` through
`NarrowRec.Matches prepared` directly into `RecursionEntryMirrorLenient a b`. -/
theorem verify_multi_stark_proof_narrow_source_lenient
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (hm : NarrowRec.Matches prepared) {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn prepared.environment.source.world MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    RecursionEntryMirrorLenient a b :=
  verify_multi_stark_proof_narrow_lenient (hm.world_eq ▸ ob) hb

/-- **Prepared-program lenient refinement of `MultiStark.StarkShrinkNarrow.recursionProgram`**:
lifts `prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry` through `NarrowRec.Matches prepared`
directly into `RecursionEntryMirrorLenient a b` whenever the entry selection resolves to
`MultiStark.StarkShrinkNarrow.recursionEntry`. -/
theorem verify_multi_stark_proof_narrow_prepared_lenient
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (hm : NarrowRec.Matches prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39)) :
    RecursionEntryMirrorLenient a b := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_multi_stark_proof_narrow_lenient obW hb

/-- **Strict fuel-64 mirror refinement (`RecursionEntryMirror`) with known claims `cb₀`** for
`MultiStark.StarkShrinkNarrow.recursionProgram`: exact counterpart of
`Refine.Outer.verify_multi_stark_proof_strict64`. -/
theorem verify_multi_stark_proof_narrow_strict64 {a b : Digest8}
    {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : ObsFn NarrowRec.W MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] [] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    RecursionEntryMirror a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) := by
  obtain ⟨kb, cb, sd, cd, hkb, -, -, -, hsda, -, hcbB, hcdb, -, -, -, hacc⟩ :=
    verify_multi_stark_proof_narrow_refinesF ob hb h64
  by_cases heq : cb = cb₀
  · subst heq
    obtain ⟨pb, hp⟩ := hacc hcb₀
    rw [congrFun (congrFun (congrFun (congrFun (congrFun verifyMultiStarkProofPureF_64 sd) cd) _) _) _] at hp
    exact .inl ⟨kb, cb, pb, sd, cd, lt_of_le_of_lt hkb (by decide),
      lt_of_lt_of_le hcb₀ (by decide), hsda, hcdb, hp⟩
  · exact .inr ⟨cb, heq,
      packDigest8_inj (address_blake3Pure_size cb) (address_blake3Pure_size cb₀) (hcbB.trans hb₀.symm)⟩

/-- **Prepared-program strict fuel-64 refinement** of `MultiStark.StarkShrinkNarrow.recursionProgram`. -/
theorem verify_multi_stark_proof_narrow_prepared_strict64
    {prepared : Modules.Prepared MultiStark.StarkShrinkNarrow.recursionProgram}
    (hm : NarrowRec.Matches prepared)
    (hres : ∀ entry, prepared.find? MultiStark.StarkShrinkNarrow.recursionEntry = some entry →
      entry.resolved.name = MultiStark.StarkShrinkNarrow.recursionEntry)
    {a b : Digest8} {value : SourceValue Fp} {heap : Heap Fp} {calls : List (Call Fp)}
    (ob : prepared.ObsFn MultiStark.StarkShrinkNarrow.recursionEntry
      [IxVM.Refinement.digestValue a, IxVM.Refinement.digestValue b] value heap calls)
    (hb : FieldArgsBoundedOn (· ∈ retainedNamesRec) calls (2 ^ 39))
    (h64 : SampleBound 64 calls)
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    RecursionEntryMirror a b ∨
      (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) := by
  obtain ⟨entry, hfind, obW⟩ := hm.obsFn ob
  rw [hres entry hfind] at obW
  exact verify_multi_stark_proof_narrow_strict64 obW hb h64 cb₀ hcb₀ hb₀

/-- **Closed `OuterSourceHolds → RecursionEntryMirrorLenient`** for any `OuterLink` built on
`NarrowRec.source` / `MultiStark.StarkShrinkNarrow.recursionEntry` with
`retainedOkB retainedNamesRec L.cert = true`. -/
theorem outerSource_narrow_lenient
    {key : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System Goldilocks CertiFri.P3.Digest}
    {T : CertiFri.P3.FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    {L : OuterLink NarrowRec.source MultiStark.StarkShrinkNarrow.recursionEntry key sys T idx
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : CertiFri.Stark.BatchPreamble Goldilocks CertiFri.P3.Digest}
    (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre =
      [(1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b)]) :
    RecursionEntryMirrorLenient a b := by
  obtain ⟨_, _, calls, hobs, -, hbound⟩ := h a b hclaims
  exact verify_multi_stark_proof_narrow_lenient hobs
    (fun name hn j => hbound name (retainedOkB_spec hret name hn) j)

/-- **`OuterSourceHolds` with known claims `cb₀` (`cb₀.size < 2 ^ 35`)** for `NarrowRec.source`:
produces either full lenient mirror acceptance on `cb₀` or a concrete 256-bit BLAKE3 collision. -/
theorem outerSource_narrow_knownClaims
    {key : CertiFri.P3.Wire.Key} {sys : CertiFri.Stark.System Goldilocks CertiFri.P3.Digest}
    {T : CertiFri.P3.FixedKeygen.FixedTrace Goldilocks} {idx : ℕ}
    {L : OuterLink NarrowRec.source MultiStark.StarkShrinkNarrow.recursionEntry key sys T idx
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8]))}
    (hret : retainedOkB retainedNamesRec L.cert = true)
    {pre : CertiFri.Stark.BatchPreamble Goldilocks CertiFri.P3.Digest}
    (h : OuterSourceHolds L pre) {a b : Digest8}
    (hclaims : Ix.Cert.IxVMBridge.batchClaimsFp pre =
      [(1 : Fp) :: (idx : Fp) :: (List.ofFn a ++ List.ofFn b)])
    (cb₀ : ByteArray) (hcb₀ : cb₀.size < 2 ^ 35)
    (hb₀ : packDigest8 (Address.blake3Pure cb₀) = b) :
    (∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : Digest32Words),
      kb.size < 2 ^ 64 ∧
      packDigest8 (Address.blake3Pure kb) = a ∧ digest8OfWords sd = a ∧
      digest8OfWords cd = b ∧
      verifyMultiStarkProofPureF fuel sd cd
        (ofBytes kb.data.toList) (ofBytes cb₀.data.toList) (ofBytes pb.data.toList) = 1) ∨
    (∃ cb : ByteArray, cb ≠ cb₀ ∧ Address.blake3Pure cb = Address.blake3Pure cb₀) :=
  knownClaims_of_lenient (outerSource_narrow_lenient hret h hclaims) cb₀ hcb₀ hb₀

end NarrowEntry

/-! ## Axiom guards -/

/-- info: 'Refine.Outer.pcs_fri_verify_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_fri_verify_narrow_refinesF

/-- info: 'Refine.Outer.verify_shard_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_shard_narrow_refinesF

/-- info: 'Refine.Outer.verify_batch_at_narrow_coreF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_batch_at_narrow_coreF

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_obs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_obs

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_refinesF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_refinesF

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_lenient

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_source_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_source_lenient

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_prepared_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_prepared_lenient

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_strict64

/-- info: 'Refine.Outer.verify_multi_stark_proof_narrow_prepared_strict64' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms verify_multi_stark_proof_narrow_prepared_strict64

/-- info: 'Refine.Outer.outerSource_narrow_lenient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSource_narrow_lenient

/-- info: 'Refine.Outer.outerSource_narrow_knownClaims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms outerSource_narrow_knownClaims

end Refine.Outer
