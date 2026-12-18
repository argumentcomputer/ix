import IxCCAiur.Compression.Oracle.DerivedObsGPcsFri
import IxCCAiur.Compression.Oracle.ObsFnGBridge
import IxCCAiur.Compression.Oracle.LenientMirrorG
import IxCCAiur.Compression.Refine.Pcs.VerifyOpen

/-! # Oracle-Parametric Refinement of `Pcs::pcs_fri_verify` (`RefineG.PcsFri`)

Lifts the lenient, self-contained refinement of `Pcs::pcs_fri_verify` (`Refine.Pcs.VerifyLenient`)
from concrete `ObsFn` derivations against keyed BLAKE3 to `Oracle.ObsFnGBridge.ObsFnV6 W G`
derivations parameterized by an arbitrary byte oracle `G : CompressWrapPureG.ByteOracleFn`, using
the derived path lemma `MultiStarkSource.Aggregate.Obs.«Pcs::pcs_fri_verify».obsG`:

1. **Static oracle-freeness:** `pcsFriSafe_closed` certifies via `checkClosedSafeKeys` (pure
   kernel reduction) that all 24 hash-free direct callees of `Pcs::pcs_fri_verify`
   and their 82-function transitive closure never invoke `Transcript::ch_sample8`,
   `Pcs::leaf_hash_at`, or `Mmcs::mmcs_compress`. Their `ObsFnV6` sub-derivations drop straight to
   `ObsFn` and reuse the existing `Refine.Pcs` lemmas (`pcsEntryLeaves`, `length_at`,
   `concat_bytes`, `collect_heights_desc_obs`, `heights_*_obs`, `build_init_buckets_obs`, etc.)
   verbatim.
2. **Oracle-calling callee bundle (`PcsFriCalleesG G fuel cs log`):** packages the `ObsFnV6 W G`
   refinements and query-trace membership facts of the 6 hash-calling direct callees
   (`Pcs::sample_ext_n`, `Pcs::pcs_betas`, `Pcs::pcs_check_witness`, `Pcs::sample_query_indices`,
   `Mmcs::mmcs_verify_multi`, `Pcs::verify_commit_multi`). Carrying `(cs, log)` supplies
   sub-derivation membership (`∀ c ∈ cs', c ∈ cs` and `∀ e ∈ log', e ∈ log`) to the two
   rejection-sampling callees (`sample_ext_n`, `pcs_betas`), decoupling this module from any
   specific `SampleBound` witness predicate while remaining monotone (`PcsFriCalleesG.mono`).
3. **Pure oracle mirror helpers & fuel/trace agreement:** provides `chSampleGlFuelGWithLog_mono`
   and `chSampleGlFuelGWithLog_eq_of_le`, input-length and query-index invariants for `*G`/`*GF`,
   `mmcsVerifyMultiG_eq_one_of_natV`, automatic `Refine.Mmcs.LeafNative` extraction from
   `queryLoop` acceptance, `pcsFriVerifyGF_one`, and `pcsFriVerifyGWithLog_mem`.
4. **Main refinements:**
   - `pcs_fri_verify_refinesGF`: for any `fuel : Nat`, proves `Heap.Extends h h'`,
     `pinning = 0 ∨ pinning = 1`, `pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins`, and
     whenever `r = .field 1`, `Refine.LenientG.pcsFriVerifyGF G fuel ... = 1` together with (when
     `fuel ≤ 64`) `CompressWrapPureG.pcsFriVerifyG G ... = 1` and
     `∀ e ∈ (CallsLogBase.pcsFriVerifyGWithLog G ...).2, e ∈ log`.
   - `pcs_fri_verify_refinesG`: strict `fuel = 64` specialization targeting
     `CompressWrapPureG.pcsFriVerifyG G` and `CallsLogBase.pcsFriVerifyGWithLog G` unconditionally.

All declarations carry explicit binders (no section `variable`s). -/

set_option autoImplicit false

namespace RefineG.PcsFri

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library.List
open StarkWire CompressWrapPure CompressWrapPureG CallsLogBase
open Oracle.ObsFnGBridge Refine.LenientG
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open Refine (Canon natV natCast_inj u64V U64Ok extV ExtOk RepBytes RepNatList RepU64List
  RepU64List3 RepMerkleCap RepMerkleCapList RepExtList RepExtListList RepCommitStepList
  RepOptIdxList RepFriProof listTy digestPTy FieldArgsBounded callBound
  repMerkleCap_mono repMerkleCapList_mono repU64List_mono repU64List3_mono
  repBatchOpeningList_mono repCommitStepList_mono repExtList_mono repExtListList_mono
  repOptIdxList_mono repNatList_mono)
open Refine.Pcs (RepRound RepPrep RepU8List RepBitListList PcsWf PinsFit
  pinStage1 pinPrep pcsObs pcsMaxW pcsMaxOpen obsOnes PrepRows IndicesShape RowsNarrow
  pcsEntryLeaves length_at bytes_nil concat_bytes len_eq sub_eval add_eval isZero_one lt_one
  prep_count_refines collect_heights_desc_obs tensor_num_challenges_refines heights_fit_obs
  heights_all_obs heights_prep_obs heights_max_obs build_init_buckets_obs natList_store_nil
  batchOpenings_cons batchOpenings_nil batchOpening_mk u64List3_store_nil prep_shape
  extList_inv extListList_inv capsL_eq openingsL_eq stepsL_eq natListLen_toL
  u64ListLen_toL merkleCapListLen_toL batchOpeningListLen_toL commitStepListLen_toL
  countBound_lt_p canon_of_lt32 tncFuel_le tnc_canon rows_lt heightsFit_one heightsFit_le
  heightsMax_le mem_heightsPrep mem_collectHeightsDesc heightsDesc_collectHeightsDesc
  bucketsDesc_buildInitBuckets sibs_len onesList onesList_one onesList_len arities_eq_ones
  sum_arities obsLogArities_eq batchOpening_lens commitStep_lens queryLoop_rows
  indicesShape_mono dropIndexBits_shape leavesOk_of cap_mmcs rows3_mmcs bitss_mmcs
  digestBytesEq_le rowsU_flatten_len validBits_of takeBits_len takeBits_sub byteBitsOnto_bits
  repRound_mono repPrep_mono repU8List_mono repBitListList_mono
  repBucketList_mono repHeightInfoList_mono)

/-! ## Section 1: Static Oracle-Freeness of Hash-Free Callees -/

private def pcsFriSafeNames : List String :=
  [ "Pcs::flatten2", "Pcs::rollin", "Pcs::fri_fold2", "Pcs::recon_evals", "Pcs::verify_query",
    "Goldilocks::gl_eq", "Goldilocks::eg_eq", "Pcs::eg3_eq", "Goldilocks::gl_inv_nonzero",
    "Goldilocks::eg_inv_nonzero", "Pcs::eg3_inv_nonzero", "Goldilocks::eg_sub", "Pcs::eg3_sub",
    "Pcs::glist_rev", "Pcs::exp_by_bits", "Pcs::finalize_buckets", "Pcs::open_prep_3pt",
    "Pcs::open_prep", "Pcs::open_prep_batch", "Pcs::ro_fold_1pt", "Pcs::bucket_update_1pt",
    "Pcs::open_quotient", "Pcs::ro_fold_3pt", "Pcs::bucket_update_3pt", "Pcs::open_batch_3pt",
    "Goldilocks::eg_add", "Pcs::eg3_add", "ProofDeserialize::limb_to_field", "Pcs::ro_fold_2pt",
    "Pcs::bucket_update_2pt", "Pcs::open_batch_2pt", "Pcs::verify_one_query",
    "Pcs::peel_step_sibs", "Pcs::query_loop", "Pcs::extract_step_sibs",
    "StarkVerifier::two_adic_gen", "Pcs::build_height_infos", "Pcs::build_init_buckets",
    "Lists::drop", "Pcs::drop_index_bits", "Pcs::heights_max", "Pcs::heights_prep",
    "Pcs::heights_all", "Pcs::heights_fit", "StarkVerifier::snoc_b8", "Pcs::obs_log_arities",
    "Pcs::take_ext_list", "Goldilocks::gl_add", "Goldilocks::gl_sub", "Goldilocks::gl_mul",
    "Goldilocks::eg_mul", "Pcs::eg3_mul", "Pcs::scale_ext_list", "Pcs::tensor_weights_loop",
    "Pcs::tensor_weights", "Pcs::tensor_num_challenges_loop", "Pcs::tensor_num_challenges",
    "Pcs::openings_at_height", "Pcs::max_openings_across_heights", "Pcs::max2",
    "Pcs::round_max_width", "UInt32::compact", "UInt32::from_fields", "UInt32::less_than_fields",
    "Pcs::insert_height_desc", "Pcs::collect_heights_desc", "Lists::concat", "Pcs::prep_onto",
    "Goldilocks::gl_lt_p", "UInt8::to_field", "Goldilocks::gl_val", "UInt8::range_pair",
    "UInt8::from_fields", "Goldilocks::gl_to_bytes", "StarkVerifier::b8_onto", "Pcs::ext_row_onto",
    "Pcs::points_onto", "Pcs::round_onto", "Pcs::prep_count", "Fields::is_zero", "Lists::length",
    "Pcs::append_pin_rows" ]

private theorem pcsFriSafe_closed :
    ClosedSafe MultiStarkSource.Aggregate.source.program (· ∈ pcsFriSafeNames) :=
  closedSafe_of_checkClosedSafeKeys (by decide +kernel)

private theorem dropPlain {G : ByteOracleFn} {name : String}
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hmem : name ∈ pcsFriSafeNames)
    (ev : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs :=
  (obsFnG_v6_toObsFn_of_closedSafe_plain (s := MultiStarkSource.Aggregate.source)
    pcsFriSafe_closed hmem ev).1

private theorem dropInst {G : ByteOracleFn} {name : String} (base : String)
    {args : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {cs : List (Call F)} {log : List V6Entry}
    (hroot : v6IsOracle name = false)
    (hparse : (match Instance.ofSymbol name with
      | .ok k => k.name == base
      | .error _ => false) = true)
    (hmem : base ∈ pcsFriSafeNames)
    (ev : ObsFnV6 W G name args h r h' cs log) :
    ObsFn W name args h r h' cs :=
  (obsFnG_v6_toObsFn_of_closedSafe (s := MultiStarkSource.Aggregate.source)
    pcsFriSafe_closed hroot
    (fun k hk => by rw [hk] at hparse; rwa [beq_iff_eq.mp hparse]) ev).1

local macro "dp%" e:term : term => `(dropPlain (by decide) $e)

private theorem dropLenCap {G : ByteOracleFn} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G
      MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<&[[Field; 8]; 4]>>»
      args h r h' cs log) :
    ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<&Lists::Node<&[[Field; 8]; 4]>>»
      args h r h' cs :=
  dropInst "Lists::length" (by decide +kernel) (by decide +kernel) (by decide) ev

private theorem dropLenU64 {G : ByteOracleFn} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>»
      args h r h' cs log) :
    ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::length<[Field; 8]>»
      args h r h' cs :=
  dropInst "Lists::length" (by decide +kernel) (by decide +kernel) (by decide) ev

private theorem dropLenBo {G : ByteOracleFn} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G
      MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::BatchMultiOpening>»
      args h r h' cs log) :
    ObsFn W
      MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::BatchMultiOpening>»
      args h r h' cs :=
  dropInst "Lists::length" (by decide +kernel) (by decide +kernel) (by decide) ev

private theorem dropLenStep {G : ByteOracleFn} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G
      MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::CommitPhaseMultiStep>»
      args h r h' cs log) :
    ObsFn W
      MultiStarkSource.Aggregate.Obs.Names.«Lists::length<ProofDeserialize::CommitPhaseMultiStep>»
      args h r h' cs :=
  dropInst "Lists::length" (by decide +kernel) (by decide +kernel) (by decide) ev

private theorem dropConcatField {G : ByteOracleFn} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} {log : List V6Entry}
    (ev : ObsFnV6 W G MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>»
      args h r h' cs log) :
    ObsFn W MultiStarkSource.Aggregate.Obs.Names.«Lists::concat<Field>»
      args h r h' cs :=
  dropInst "Lists::concat" (by decide +kernel) (by decide +kernel) (by decide) ev

/-! ## Section 2: Hash-Calling Callee Bundle -/

/-- `ObsFnV6 W G` refinements and query-trace membership contracts for the 6 hash-calling direct
callees of `Pcs::pcs_fri_verify` (`Pcs::sample_ext_n`, `Pcs::pcs_betas`, `Pcs::pcs_check_witness`,
`Pcs::sample_query_indices`, `Mmcs::mmcs_verify_multi`, `Pcs::verify_commit_multi`).

The two rejection-sampling fields (`sampleExtN`, `pcsBetas`) receive sub-derivation membership in
the ambient `(cs, log)` so they can be instantiated from any monotone `SampleBound` hypothesis on
`cs` and/or `log` without coupling to its internal definition. -/
structure PcsFriCalleesG (G : ByteOracleFn) (fuel : Nat) (cs : List (Call F))
    (log : List V6Entry) : Prop where
  sampleExtN :
    ∀ {n : Nat} {st : ChallengerState} {vi vo r : SourceValue F}
      {h h' : Heap F} {cs' : List (Call F)} {log' : List V6Entry},
      (∀ c ∈ cs', c ∈ cs) → (∀ e ∈ log', e ∈ log) →
      RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 60 →
      (st.output = .nil ∨ byteListLen st.input = 32) → Canon n →
      ObsFnV6 W G "Pcs::sample_ext_n" [vi, vo, natV n] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      Heap.Extends h h' ∧ (sampleExtNGF G fuel st n).ok = 1 ∧
        (∃ vl vi' vo', r = .tuple [vl, vi', vo'] ∧
          RepExtList h' (sampleExtNGF G fuel st n).vals vl ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.input vi' ∧
          RepBytes h' (sampleExtNGF G fuel st n).state.output vo') ∧
        (fuel ≤ 64 → ∀ e ∈ (sampleExtNGWithLog G st n).2, e ∈ log')
  pcsBetas :
    ∀ {comms : MerkleCapList} {input : ByteList} {ws : U64List} {bits : Nat}
      {vi vc vw r : SourceValue F} {h h' : Heap F}
      {cs' : List (Call F)} {log' : List V6Entry},
      (∀ c ∈ cs', c ∈ cs) → (∀ e ∈ log', e ∈ log) →
      RepBytes h input vi → RepMerkleCapList h comms vc → RepU64List h ws vw →
      bits ≤ 32 → u64ListLen ws = merkleCapListLen comms → byteListLen input < 2 ^ 60 →
      ObsFnV6 W G "Pcs::pcs_betas" [vi, vc, vw, natV bits] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      Heap.Extends h h' ∧ (pcsBetasGF G fuel input comms ws bits).ok = 1 ∧
        (∃ vb vi', r = .tuple [vb, vi'] ∧
          RepExtList h' (pcsBetasGF G fuel input comms ws bits).vals vb ∧
          RepBytes h' (pcsBetasGF G fuel input comms ws bits).state.input vi') ∧
        (fuel ≤ 64 → ∀ e ∈ (pcsBetasGWithLog G input comms ws bits).2, e ∈ log')
  pcsCheckWitness :
    ∀ {input : ByteList} {w : U64Bytes} {bits : Nat} {vi r : SourceValue F}
      {h h' : Heap F} {cs' : List (Call F)} {log' : List V6Entry},
      RepBytes h input vi → U64Ok w → bits ≤ 32 → byteListLen input + 8 < 2 ^ 64 →
      ObsFnV6 W G "Pcs::pcs_check_witness" [vi, u64V w, natV bits] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      Heap.Extends h h' ∧ (pcsCheckWitnessG G input w bits).ok = 1 ∧
        (∃ vi' vo', r = .tuple [vi', vo'] ∧
          RepBytes h' (pcsCheckWitnessG G input w bits).state.input vi' ∧
          RepBytes h' (pcsCheckWitnessG G input w bits).state.output vo') ∧
        ∀ e ∈ (pcsCheckWitnessGWithLog G input w bits).2, e ∈ log'
  sampleQueryIndices :
    ∀ {st : ChallengerState} {n g : Nat} {vi vo r : SourceValue F}
      {h h' : Heap F} {cs' : List (Call F)} {log' : List V6Entry},
      RepBytes h st.input vi → RepBytes h st.output vo → byteListLen st.input < 2 ^ 64 →
      Canon n → g ≤ 32 →
      ObsFnV6 W G "Pcs::sample_query_indices" [vi, vo, natV n, natV g] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      Heap.Extends h h' ∧ RepBitListList h' (sampleQueryIndicesG G st n g) r ∧
        ∀ e ∈ (sampleQueryIndicesGWithLog G st n g).2, e ∈ log'
  mmcsVerifyMulti :
    ∀ {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
      {indices : BitListList} {proof : DigestBytesList} {lm : Nat}
      {cp rp lp ip pp r : SourceValue F} {h h' : Heap F}
      {cs' : List (Call F)} {log' : List V6Entry},
      Refine.Mmcs.RepDigestList h cap cp → Refine.Mmcs.RepU64List3 h rows rp →
      RepNatList h lhs lp → Refine.Mmcs.RepBitListList h indices ip →
      Refine.Mmcs.RepDigestList h proof pp → Canon lm →
      Refine.Mmcs.LeavesOk indices rows → Refine.Mmcs.ListsCanon rows indices proof →
      ObsFnV6 W G "Mmcs::mmcs_verify_multi" [cp, rp, lp, ip, pp, natV lm] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      Heap.Extends h h' ∧
        (r = .field 1 →
          mmcsVerifyMultiG G cap rows lhs indices proof lm = 1 ∧
          ∀ e ∈ (mmcsVerifyMultiGWithLog G cap rows lhs indices proof lm).2, e ∈ log')
  verifyCommitMulti :
    ∀ {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
      {indices : BitListList} {logCur : Nat} {v1 v2 v3 v4 r : SourceValue F}
      {h h' : Heap F} {cs' : List (Call F)} {log' : List V6Entry},
      RepCommitStepList h steps v1 → RepMerkleCapList h comms v2 → RepU64List3 h allRows v3 →
      RepBitListList h indices v4 → Canon logCur → comms.toL.length = steps.toL.length →
      steps.toL.length ≤ logCur →
      (∀ st ∈ steps.toL, extGlListListLen st.siblingValues < Refine.p) →
      bitListListLen indices < Refine.p → IndicesShape 32 indices → RowsNarrow allRows →
      u64List3Len allRows < Refine.p →
      (∀ st ∈ steps.toL, Canon (digestBytesListLen st.openingProof)) →
      ObsFnV6 W G "Pcs::verify_commit_multi" [v1, v2, v3, v4, natV logCur] h r h' cs' log' →
      FieldArgsBounded cs' callBound →
      r = .field 1 →
        verifyCommitMultiG G steps comms allRows indices logCur 1 = 1 ∧
        (∀ st ∈ steps.toL, st.logArity = 1) ∧
        ∀ e ∈ (verifyCommitMultiGWithLog G steps comms allRows indices logCur 1).2, e ∈ log'

/-- `PcsFriCalleesG` restricts along inclusion of the ambient call list and oracle trace. -/
theorem PcsFriCalleesG.mono {G : ByteOracleFn} {fuel : Nat}
    {cs₁ cs₂ : List (Call F)} {log₁ log₂ : List V6Entry}
    (hcs : ∀ c ∈ cs₁, c ∈ cs₂) (hlog : ∀ e ∈ log₁, e ∈ log₂)
    (C : PcsFriCalleesG G fuel cs₂ log₂) : PcsFriCalleesG G fuel cs₁ log₁ where
  sampleExtN h1 h2 := C.sampleExtN (fun c hc => hcs c (h1 c hc)) (fun e he => hlog e (h2 e he))
  pcsBetas h1 h2 := C.pcsBetas (fun c hc => hcs c (h1 c hc)) (fun e he => hlog e (h2 e he))
  pcsCheckWitness := C.pcsCheckWitness
  sampleQueryIndices := C.sampleQueryIndices
  mmcsVerifyMulti := C.mmcsVerifyMulti
  verifyCommitMulti := C.verifyCommitMulti

/-! ## Section 3: Fuel/Trace Agreement and Oracle Mirror Invariants -/

/-- If `chSampleGlFuelG G k st` accepts and `k ≤ k'`, `chSampleGlFuelGWithLog` produces the exact
same output and query trace at fuels `k` and `k'`. -/
theorem chSampleGlFuelGWithLog_mono {G : ByteOracleFn} : ∀ {k k' : Nat} {st : ChallengerState},
    k ≤ k' → (chSampleGlFuelG G k st).ok = 1 →
    chSampleGlFuelGWithLog G k' st = chSampleGlFuelGWithLog G k st
  | 0, _, _, _, hok => by simp [chSampleGlFuelG] at hok
  | _ + 1, 0, _, hle, _ => by omega
  | k + 1, k' + 1, st, hle, hok => by
    unfold chSampleGlFuelGWithLog logBind
    unfold chSampleGlFuelG at hok
    have h1 := (chSample8GWithLog_tracksV6 st).val_eq G
    dsimp only at hok ⊢
    rw [h1]
    split at hok <;> rename_i hc
    · simp only [hc, ↓reduceIte]
    · simp only [hc]
      rw [chSampleGlFuelGWithLog_mono (by omega) hok]

/-- Whenever `fuel ≤ 64` and `chSampleGlFuelG G fuel st` accepts, `chSampleGlFuelGWithLog G fuel st`
equals the strict `chSampleGlGWithLog G st` (both output and query trace). -/
theorem chSampleGlFuelGWithLog_eq_of_le {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hle : fuel ≤ 64) (hok : (chSampleGlFuelG G fuel st).ok = 1) :
    chSampleGlFuelGWithLog G fuel st = chSampleGlGWithLog G st :=
  (chSampleGlFuelGWithLog_mono hle hok).symm

/-- `mmcsVerifyMultiG` returns `0` or `1`. -/
theorem mmcsVerifyMultiG_le (G : ByteOracleFn) (cap : DigestBytesList) (rows : U64List3)
    (lhs : NatList) (idx : BitListList) (proof : DigestBytesList) (lm : Nat) :
    mmcsVerifyMultiG G cap rows lhs idx proof lm ≤ 1 := by
  unfold mmcsVerifyMultiG
  dsimp only []
  repeat' split
  all_goals first | omega | exact digestBytesEq_le _ _

/-- Helper turning `r = natV (mmcsVerifyMultiG ...)` and `r = .field 1` into `mmcsVerifyMultiG = 1`. -/
theorem mmcsVerifyMultiG_eq_one_of_natV {G : ByteOracleFn} {cap : DigestBytesList}
    {rows : U64List3} {lhs : NatList} {idx : BitListList} {proof : DigestBytesList} {lm : Nat}
    {r : SourceValue F} (hr : r = natV (mmcsVerifyMultiG G cap rows lhs idx proof lm))
    (h1 : r = .field 1) : mmcsVerifyMultiG G cap rows lhs idx proof lm = 1 := by
  rw [hr] at h1
  have hle := mmcsVerifyMultiG_le G cap rows lhs idx proof lm
  exact natCast_inj (by unfold Canon Refine.p; show _ < 18446744069414584321; omega)
    (by unfold Canon Refine.p; show 1 < 18446744069414584321; omega)
    (by simpa [natV] using h1)

private theorem chSample8G_input_len {G : ByteOracleFn} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32) :
    byteListLen (chSample8G G st).state.input = 32 := by
  rcases hs with ho | hi
  · simp only [chSample8G, ho, CompressWrapSpec.byteListLen_digest32Onto, byteListLen]
  · cases ho : st.output with
    | nil => simp only [chSample8G, ho, CompressWrapSpec.byteListLen_digest32Onto, byteListLen]
    | cons _ _ => simpa only [chSample8G, ho] using hi

private theorem chSampleGlFuelG_input_len {G : ByteOracleFn} :
    ∀ (fuel : Nat) {st : ChallengerState},
      (st.output = .nil ∨ byteListLen st.input = 32) →
      (chSampleGlFuelG G fuel st).ok = 1 →
      byteListLen (chSampleGlFuelG G fuel st).state.input = 32
  | 0, _, _, hok => by simp [chSampleGlFuelG] at hok
  | fuel + 1, st, hs, hok => by
    unfold chSampleGlFuelG at hok ⊢
    dsimp only at hok ⊢
    split at hok <;> rename_i hc
    · simpa only [hc, ↓reduceIte] using chSample8G_input_len hs
    · simp only [hc]
      exact chSampleGlFuelG_input_len fuel (.inr (chSample8G_input_len hs)) hok

private theorem chSampleExtGF_input_len {G : ByteOracleFn} {fuel : Nat} {st : ChallengerState}
    (hs : st.output = .nil ∨ byteListLen st.input = 32)
    (hok : (chSampleExtGF G fuel st).ok = 1) :
    byteListLen (chSampleExtGF G fuel st).state.input = 32 := by
  have o0 := chSampleGlGF_ok01 G fuel st
  unfold chSampleExtGF at hok ⊢
  dsimp only at hok ⊢
  rcases o0 with e0 | e0
  · simp [e0] at hok
  · simp only [e0, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hok ⊢
    rcases chSampleGlGF_ok01 G fuel (chSampleGlGF G fuel st).state with e1 | e1
    · simp [e1] at hok
    · simp only [e1, Nat.one_ne_zero, ↓reduceIte] at hok ⊢
      rcases chSampleGlGF_ok01 G fuel (chSampleGlGF G fuel (chSampleGlGF G fuel st).state).state
        with e2 | e2
      · simp [e2] at hok
      · simp only [e2, Nat.one_ne_zero, ↓reduceIte]
        have l0 := chSampleGlFuelG_input_len fuel hs e0
        have l1 := chSampleGlFuelG_input_len fuel (.inr l0) e1
        exact chSampleGlFuelG_input_len fuel (.inr l1) e2

private theorem chSampleExtGF_ok01 (G : ByteOracleFn) (fuel : Nat) (st : ChallengerState) :
    (chSampleExtGF G fuel st).ok = 0 ∨ (chSampleExtGF G fuel st).ok = 1 := by
  unfold chSampleExtGF; dsimp only
  split
  · exact .inl rfl
  · split
    · exact .inl rfl
    · split <;> [exact .inl rfl; exact .inr rfl]

private theorem sampleExtNGF_inv {G : ByteOracleFn} {fuel : Nat} :
    ∀ (n : Nat) {st : ChallengerState},
      byteListLen st.input < 2 ^ 60 →
      (st.output = .nil ∨ byteListLen st.input = 32) →
      (sampleExtNGF G fuel st n).ok = 1 →
      byteListLen (sampleExtNGF G fuel st n).state.input < 2 ^ 60 ∧
        ((sampleExtNGF G fuel st n).state.output = .nil ∨
          byteListLen (sampleExtNGF G fuel st n).state.input = 32)
  | 0, _, hl, ho, _ => ⟨hl, ho⟩
  | n + 1, st, _, ho, hok => by
    unfold sampleExtNGF at hok ⊢
    dsimp only at hok ⊢
    rcases chSampleExtGF_ok01 G fuel st with e0 | e0
    · simp [e0] at hok
    · simp only [e0, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hok ⊢
      have l0 := chSampleExtGF_input_len ho e0
      exact sampleExtNGF_inv n (by omega) (.inr l0) hok

private theorem pcsCheckWitnessG_inv {G : ByteOracleFn} {input : ByteList} {w : U64Bytes}
    {bits : Nat} (hl : byteListLen input + 8 < 2 ^ 64)
    (hok : (pcsCheckWitnessG G input w bits).ok = 1) :
    byteListLen (pcsCheckWitnessG G input w bits).state.input < 2 ^ 64 ∧
      ((pcsCheckWitnessG G input w bits).state.output = .nil ∨
        byteListLen (pcsCheckWitnessG G input w bits).state.input = 32) := by
  unfold pcsCheckWitnessG at hok ⊢
  split
  · simp_all
  · split
    · split
      · simp_all
      · dsimp only; exact ⟨by omega, .inl rfl⟩
    · dsimp only [chSampleBitsG]
      have l0 := chSample8G_input_len (G := G) (st := { input := snocU64 input w, output := .nil })
        (.inl rfl)
      exact ⟨by omega, .inr l0⟩

private theorem pcsCheckWitnessG_ok01 (G : ByteOracleFn) (input : ByteList) (w : U64Bytes)
    (bits : Nat) : (pcsCheckWitnessG G input w bits).ok = 0 ∨
      (pcsCheckWitnessG G input w bits).ok = 1 := by
  unfold pcsCheckWitnessG
  split
  · exact .inl rfl
  · split
    · split <;> [exact .inl rfl; exact .inr rfl]
    · dsimp only; split <;> [exact .inr rfl; exact .inl rfl]

private theorem pcsBetasGF_inv {G : ByteOracleFn} {fuel : Nat} :
    ∀ (comms : MerkleCapList) {input : ByteList} {ws : U64List} {bits : Nat},
      byteListLen input < 2 ^ 60 →
      (pcsBetasGF G fuel input comms ws bits).ok = 1 →
      byteListLen (pcsBetasGF G fuel input comms ws bits).state.input < 2 ^ 60 ∧
        extGlListLen (pcsBetasGF G fuel input comms ws bits).vals = merkleCapListLen comms
  | .nil, _, .nil, _, hl, _ => ⟨hl, rfl⟩
  | .nil, _, .cons _ _, _, _, hok => by simp [pcsBetasGF] at hok
  | .cons _ _, _, .nil, _, _, hok => by simp [pcsBetasGF] at hok
  | .cons c rest, input, .cons w wrest, bits, hl, hok => by
    unfold pcsBetasGF at hok ⊢
    dsimp only at hok ⊢
    rcases pcsCheckWitnessG_ok01 G (snocCap input c) w bits with h1 | h1'
    · simp [h1] at hok
    · simp only [h1', Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hok ⊢
      rcases chSampleExtGF_ok01 G fuel (pcsCheckWitnessG G (snocCap input c) w bits).state
        with e2 | e2
      · simp [e2] at hok
      · simp only [e2, Nat.one_ne_zero, ↓reduceIte] at hok ⊢
        have hcap := Refine.Transcript.len_snocCap_le input c
        have hpw := (pcsCheckWitnessG_inv (by omega) h1').2
        have hsb := chSampleExtGF_input_len hpw e2
        obtain ⟨hl', hlen'⟩ := pcsBetasGF_inv rest (by omega) hok
        exact ⟨hl', by simp only [extGlListLen, merkleCapListLen, hlen']⟩

private theorem chSampleBitsG_bits (G : ByteOracleFn) (st : ChallengerState) (n : Nat) :
    (∀ b ∈ Refine.Pcs.bitsL (chSampleBitsG G st n).bits, b < 2) ∧
      bitListLen (chSampleBitsG G st n).bits ≤ n := by
  refine ⟨fun b hb => ?_, takeBits_len _ _⟩
  exact byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _ (byteBitsOnto_bits _ _
    (byteBitsOnto_bits _ _ (by simp [Refine.Pcs.bitsL])))) b (takeBits_sub _ _ b hb)

private theorem sampleQueryIndicesG_len (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      bitListListLen (sampleQueryIndicesG G st n g) = n
  | 0, _, _ => by simp [sampleQueryIndicesG, bitListListLen]
  | n + 1, st, g => by
    simp only [sampleQueryIndicesG, bitListListLen, sampleQueryIndicesG_len G n]; omega

private theorem sampleQueryIndicesG_shape (G : ByteOracleFn) :
    ∀ (n : Nat) (st : ChallengerState) (g : Nat),
      IndicesShape g (sampleQueryIndicesG G st n g)
  | 0, _, _ => fun _ hbs => by simp [sampleQueryIndicesG, Refine.Pcs.bitssL] at hbs
  | n + 1, st, g => fun bs hbs => by
    simp only [sampleQueryIndicesG, Refine.Pcs.bitssL, List.mem_cons] at hbs
    rcases hbs with rfl | hbs
    · obtain ⟨h2, hl⟩ := chSampleBitsG_bits G st g
      exact ⟨validBits_of _ h2, hl⟩
    · exact sampleQueryIndicesG_shape G n _ g bs hbs

private theorem len_obsOnes : ∀ (inp : ByteList) (cs : MerkleCapList),
    byteListLen (obsOnes inp cs) = byteListLen inp + 8 * cs.toL.length
  | _, .nil => by simp [obsOnes, MerkleCapList.toL]
  | _, .cons _ _ => by
    simp only [obsOnes, MerkleCapList.toL, List.length_cons, len_obsOnes, snocU64,
      CompressWrapSpec.byteListLen_append, CompressWrapSpec.byteListLen_u64BytesOnto, byteListLen]
    omega

private theorem len_extRowOnto_singleton (e : ExtGl) :
    byteListLen (extRowOnto (.cons e .nil) .nil) = 24 := by
  simp [extRowOnto, byteListLen]

/-! ## Section 4: Automatic `LeafNative` Bounds from `queryLoop` Acceptance -/

private theorem roundMaxWidth_ge_acc : ∀ (r : OpenedRound) (acc : Nat),
    acc ≤ roundMaxWidth r acc
  | .nil, _ => Nat.le_refl _
  | .cons .nil rest, acc => roundMaxWidth_ge_acc rest acc
  | .cons (.cons row0 _) rest, acc => by
    simp only [roundMaxWidth]
    exact le_trans (by unfold max2Nat; split <;> omega) (roundMaxWidth_ge_acc rest _)

private theorem roundMaxWidth_head : ∀ (r : OpenedRound) (acc : Nat) {row0 : ExtGlList}
    {tail : ExtGlListList}, (.cons row0 tail) ∈ r.toL → extGlListLen row0 ≤ roundMaxWidth r acc
  | .nil, _, _, _, hm => by simp [OpenedRound.toL] at hm
  | .cons m rest, acc, row0, tail, hm => by
    simp only [OpenedRound.toL, List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact le_trans (by unfold max2Nat; split <;> omega) (roundMaxWidth_ge_acc rest _)
    · cases m with
      | nil => exact roundMaxWidth_head rest acc hm
      | cons _ _ => exact roundMaxWidth_head rest _ hm

private theorem bucketUpdate1pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz ws : ExtGlList}, (bucketUpdate1pt bs lh px pz ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz
  | .nil, _, _, _, _, h => (h rfl).elim
  | .cons b rest, lh, px, pz, ws, h => by
    unfold bucketUpdate1pt at h
    split at h
    · cases how : b.openWs with
      | nil => simp [how] at h
      | cons _ _ =>
        simp only [how] at h
        by_cases hne : (u64ListLen px != extGlListLen pz) = true
        · simp [hne] at h
        · simpa using hne
    · exact bucketUpdate1pt_len h

private theorem bucketUpdate2pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 ws : ExtGlList}, (bucketUpdate2pt bs lh px pz0 pz1 ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, h => (h rfl).elim
  | .cons b rest, lh, px, pz0, pz1, ws, h => by
    unfold bucketUpdate2pt at h
    split at h
    · cases how : b.openWs with
      | nil => simp [how] at h
      | cons _ ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons _ _ =>
          simp only [how] at h
          by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1) = true
          · simp [hne] at h
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
            exact hne.1
    · exact bucketUpdate2pt_len h

private theorem bucketUpdate3pt_len : ∀ {bs : BucketList} {lh : Nat} {px : U64List}
    {pz0 pz1 pz2 ws : ExtGlList}, (bucketUpdate3pt bs lh px pz0 pz1 pz2 ws).ok ≠ 0 →
    u64ListLen px = extGlListLen pz0
  | .nil, _, _, _, _, _, _, h => (h rfl).elim
  | .cons b rest, lh, px, pz0, pz1, pz2, ws, h => by
    unfold bucketUpdate3pt at h
    split at h
    · cases how : b.openWs with
      | nil => simp [how] at h
      | cons _ ow1 =>
        cases ow1 with
        | nil => simp [how] at h
        | cons _ ow2 =>
          cases ow2 with
          | nil => simp [how] at h
          | cons _ _ =>
            simp only [how] at h
            by_cases hne : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
                u64ListLen px != extGlListLen pz2) = true
            · simp [hne] at h
            · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hne
              exact hne.1.1
    · exact bucketUpdate3pt_len h

private theorem openBatch2pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {B : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ B) →
    (openBatch2pt bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ B
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch2pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, B, hB, h => by
    cases rows with
    | nil => exact (h rfl).elim
    | cons px br =>
      cases opened with
      | nil => exact (h rfl).elim
      | cons mat op =>
        match mat with
        | .cons pz0 (.cons pz1 .nil) =>
          simp only [openBatch2pt] at h
          split at h
          · exact (h rfl).elim
          · rename_i h1
            simp only [beq_iff_eq] at h1
            obtain ⟨hl, hall⟩ := openBatch2pt_rows_bound rest
              (fun r0 tl hm => hB r0 tl (by simp [OpenedRound.toL, hm])) h
            have hpx : px.toL.length ≤ B := by
              rw [← u64ListLen_toL, bucketUpdate2pt_len h1]
              exact hB pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
            refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hpx
            · exact hall r hr
        | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact (h rfl).elim

private theorem openBatch3pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {B : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ B) →
    (openBatch3pt bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ B
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openBatch3pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, B, hB, h => by
    cases rows with
    | nil => exact (h rfl).elim
    | cons px br =>
      cases opened with
      | nil => exact (h rfl).elim
      | cons mat op =>
        match mat with
        | .cons pz0 (.cons pz1 (.cons pz2 .nil)) =>
          simp only [openBatch3pt] at h
          split at h
          · exact (h rfl).elim
          · rename_i h1
            simp only [beq_iff_eq] at h1
            obtain ⟨hl, hall⟩ := openBatch3pt_rows_bound rest
              (fun r0 tl hm => hB r0 tl (by simp [OpenedRound.toL, hm])) h
            have hpx : px.toL.length ≤ B := by
              rw [← u64ListLen_toL, bucketUpdate3pt_len h1]
              exact hB pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
            refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hpx
            · exact hall r hr
        | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
        | .cons _ (.cons _ (.cons _ (.cons _ _))) => exact (h rfl).elim

private theorem openQuotient_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {B : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ B) →
    (openQuotient bs lb lds rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ B
  | .nil, _, _, rows, opened, _, _, _, h => by
    cases rows <;> cases opened <;> simp [openQuotient, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, rows, opened, ws, B, hB, h => by
    cases rows with
    | nil => exact (h rfl).elim
    | cons px br =>
      cases opened with
      | nil => exact (h rfl).elim
      | cons mat op =>
        match mat with
        | .cons pz0 .nil =>
          simp only [openQuotient] at h
          split at h
          · exact (h rfl).elim
          · rename_i h1
            simp only [beq_iff_eq] at h1
            obtain ⟨hl, hall⟩ := openQuotient_rows_bound rest
              (fun r0 tl hm => hB r0 tl (by simp [OpenedRound.toL, hm])) h
            have hpx : px.toL.length ≤ B := by
              rw [← u64ListLen_toL, bucketUpdate1pt_len h1]
              exact hB pz0 .nil (by simp [OpenedRound.toL])
            refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hpx
            · exact hall r hr
        | .nil | .cons _ (.cons _ _) => exact (h rfl).elim

private theorem openPrep_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {B : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ B) →
    (openPrep bs lb lds pis rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ B
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;>
      simp [openPrep, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, .nil, _, _, _, _, _, h => (h rfl).elim
  | .cons ld rest, bs, lb, .cons .noIdx pirest, rows, opened, ws, B, hB, h => by
    obtain ⟨hl, hall⟩ := openPrep_rows_bound rest hB h
    exact ⟨by simp [NatList.toL]; omega, hall⟩
  | .cons ld rest, bs, lb, .cons (.someIdx _) pirest, rows, opened, ws, B, hB, h => by
    cases rows with
    | nil => exact (h rfl).elim
    | cons px br =>
      cases opened with
      | nil => exact (h rfl).elim
      | cons mat op =>
        match mat with
        | .cons pz0 (.cons pz1 .nil) =>
          simp only [openPrep] at h
          split at h
          · exact (h rfl).elim
          · rename_i h1
            simp only [beq_iff_eq] at h1
            obtain ⟨hl, hall⟩ := openPrep_rows_bound rest
              (fun r0 tl hm => hB r0 tl (by simp [OpenedRound.toL, hm])) h
            have hpx : px.toL.length ≤ B := by
              rw [← u64ListLen_toL, bucketUpdate2pt_len h1]
              exact hB pz0 (.cons pz1 .nil) (by simp [OpenedRound.toL])
            refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hpx
            · exact hall r hr
        | .nil | .cons _ .nil | .cons _ (.cons _ (.cons _ _)) => exact (h rfl).elim

private theorem openPrep3pt_rows_bound : ∀ (lds : NatList) {bs : BucketList} {lb : Nat}
    {pis : OptIdxList} {rows : U64ListList} {opened : OpenedRound} {ws : ExtGlList} {B : Nat},
    (∀ row0 tail, (.cons row0 tail) ∈ opened.toL → extGlListLen row0 ≤ B) →
    (openPrep3pt bs lb lds pis rows opened ws).ok ≠ 0 →
    rows.toL.length ≤ lds.toL.length ∧ ∀ row ∈ rows.toL, row.toL.length ≤ B
  | .nil, _, _, pis, rows, opened, _, _, _, h => by
    cases pis <;> cases rows <;> cases opened <;>
      simp [openPrep3pt, U64ListList.toL, NatList.toL] at h ⊢
  | .cons ld rest, bs, lb, .nil, _, _, _, _, _, h => (h rfl).elim
  | .cons ld rest, bs, lb, .cons .noIdx pirest, rows, opened, ws, B, hB, h => by
    obtain ⟨hl, hall⟩ := openPrep3pt_rows_bound rest hB h
    exact ⟨by simp [NatList.toL]; omega, hall⟩
  | .cons ld rest, bs, lb, .cons (.someIdx _) pirest, rows, opened, ws, B, hB, h => by
    cases rows with
    | nil => exact (h rfl).elim
    | cons px br =>
      cases opened with
      | nil => exact (h rfl).elim
      | cons mat op =>
        match mat with
        | .cons pz0 (.cons pz1 (.cons pz2 .nil)) =>
          simp only [openPrep3pt] at h
          split at h
          · exact (h rfl).elim
          · rename_i h1
            simp only [beq_iff_eq] at h1
            obtain ⟨hl, hall⟩ := openPrep3pt_rows_bound rest
              (fun r0 tl hm => hB r0 tl (by simp [OpenedRound.toL, hm])) h
            have hpx : px.toL.length ≤ B := by
              rw [← u64ListLen_toL, bucketUpdate3pt_len h1]
              exact hB pz0 (.cons pz1 (.cons pz2 .nil)) (by simp [OpenedRound.toL])
            refine ⟨by simp [U64ListList.toL, NatList.toL]; omega, fun r hr => ?_⟩
            rcases List.mem_cons.mp hr with rfl | hr
            · exact hpx
            · exact hall r hr
        | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
        | .cons _ (.cons _ (.cons _ (.cons _ _))) => exact (h rfl).elim

private theorem leafNative_of_bound {q : U64ListList} {N B : Nat}
    (hl : q.toL.length ≤ N) (hw : ∀ r ∈ q.toL, r.toL.length ≤ B)
    (hprod : N * B < 2 ^ 61) : Refine.Mmcs.LeafNative q := by
  unfold Refine.Mmcs.LeafNative
  rw [rowsU_flatten_len]
  have hsum : ∀ (xs : List U64List), (∀ r ∈ xs, r.toL.length ≤ B) →
      (xs.map fun r => r.toL.length).sum ≤ xs.length * B := by
    intro xs
    induction xs with
    | nil => intro _; simp
    | cons x xs ih =>
      intro hall
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
      have hx := hall x List.mem_cons_self
      have hxs := ih (fun r hr => hall r (List.mem_cons_of_mem _ hr))
      omega
  have := hsum q.toL hw
  have := Nat.mul_le_mul_right B hl
  omega

private theorem verifyOneQuery_rows_native {idxBits : BitList} {r1 r2 rq rp : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lg lf mla pin : Nat} {betas fp : ExtGlList}
    (hN : lds.toL.length < 2 ^ 28) (hW : pcsMaxW s1 s2 qO po < 2 ^ 32)
    (hok : (verifyOneQuery idxBits r1 r2 rq rp qSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0) :
    Refine.Mmcs.LeafNative r1 ∧ Refine.Mmcs.LeafNative r2 ∧ Refine.Mmcs.LeafNative rq ∧
      (∀ rd, po = .somePreprocessed rd → Refine.Mmcs.LeafNative rp) := by
  unfold verifyOneQuery at hok
  dsimp only at hok
  set b1 := if (pin == 1) = true then openBatch3pt initBuckets lb lds r1 s1 colWs
    else openBatch2pt initBuckets lb lds r1 s1 colWs
  split at hok; · exact (hok rfl).elim
  set b2 := openBatch2pt b1.buckets lb lds r2 s2 colWs
  split at hok; · exact (hok rfl).elim
  set b3 := openQuotient b2.buckets lb lds rq qO colWs
  split at hok; · exact (hok rfl).elim
  set b4 := openPrepBatch b3.buckets rp po pis lds lb colWs pin
  split at hok; · exact (hok rfl).elim
  rename_i hb1 hb2 hb3 hb4
  simp only [beq_iff_eq] at hb1 hb2 hb3 hb4
  have hpo : roundMaxWidth qO (roundMaxWidth s2 (roundMaxWidth s1 0)) ≤ pcsMaxW s1 s2 qO po := by
    cases po with
    | noPreprocessed => exact Nat.le_refl _
    | somePreprocessed _ => exact roundMaxWidth_ge_acc _ _
  have h2 := roundMaxWidth_ge_acc s2 (roundMaxWidth s1 0)
  have h3 := roundMaxWidth_ge_acc qO (roundMaxWidth s2 (roundMaxWidth s1 0))
  have hW_s1 : ∀ row0 tail, (.cons row0 tail) ∈ s1.toL →
      extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := fun _ _ hm => by
    have := roundMaxWidth_head s1 0 hm; omega
  have hW_s2 : ∀ row0 tail, (.cons row0 tail) ∈ s2.toL →
      extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := fun _ _ hm => by
    have := roundMaxWidth_head s2 (roundMaxWidth s1 0) hm; omega
  have hW_qO : ∀ row0 tail, (.cons row0 tail) ∈ qO.toL →
      extGlListLen row0 ≤ pcsMaxW s1 s2 qO po := fun _ _ hm => by
    have := roundMaxWidth_head qO (roundMaxWidth s2 (roundMaxWidth s1 0)) hm; omega
  have hprod : lds.toL.length * pcsMaxW s1 s2 qO po < 2 ^ 61 := by
    have := Nat.mul_le_mul (show lds.toL.length ≤ 2 ^ 28 - 1 by omega)
      (show pcsMaxW s1 s2 qO po ≤ 2 ^ 32 - 1 by omega)
    omega
  refine ⟨?_, ?_, ?_, fun rd hrd => ?_⟩
  · dsimp only [b1] at hb1
    by_cases hp : (pin == 1) = true
    · simp only [hp, ↓reduceIte] at hb1
      obtain ⟨hl, hw⟩ := openBatch3pt_rows_bound lds hW_s1 hb1
      exact leafNative_of_bound hl hw hprod
    · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hb1
      obtain ⟨hl, hw⟩ := openBatch2pt_rows_bound lds hW_s1 hb1
      exact leafNative_of_bound hl hw hprod
  · obtain ⟨hl, hw⟩ := openBatch2pt_rows_bound lds hW_s2 hb2
    exact leafNative_of_bound hl hw hprod
  · obtain ⟨hl, hw⟩ := openQuotient_rows_bound lds hW_qO hb3
    exact leafNative_of_bound hl hw hprod
  · subst hrd
    have hW_rd : ∀ row0 tail, (.cons row0 tail) ∈ rd.toL →
        extGlListLen row0 ≤ pcsMaxW s1 s2 qO (.somePreprocessed rd) :=
      fun _ _ hm => roundMaxWidth_head rd _ hm
    dsimp only [b4, openPrepBatch] at hb4
    split at hb4
    · obtain ⟨hl, hw⟩ := openPrep3pt_rows_bound lds hW_rd hb4
      exact leafNative_of_bound hl hw hprod
    · obtain ⟨hl, hw⟩ := openPrep_rows_bound lds hW_rd hb4
      exact leafNative_of_bound hl hw hprod

private theorem queryLoop_rows_native : ∀ (indices : BitListList) {s1r s2r qr pr : U64List3}
    {stepSibs : OpenedRound} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList}
    {s1 s2 qO : OpenedRound} {po : PreprocessedOpt} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb lg lf mla pin : Nat} {betas fp : ExtGlList},
    lds.toL.length < 2 ^ 28 → pcsMaxW s1 s2 qO po < 2 ^ 32 →
    (queryLoop indices s1r s2r qr pr stepSibs arities initBuckets heightInfos colWs s1 s2 qO
      po pis lds zeta lb lg lf mla betas fp pin z0).ok ≠ 0 →
    (∀ q ∈ s1r.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ s2r.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ q ∈ qr.toL, Refine.Mmcs.LeafNative q) ∧
      (∀ rd, po = .somePreprocessed rd → ∀ q ∈ pr.toL, Refine.Mmcs.LeafNative q)
  | .nil, s1r, s2r, qr, pr, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h => by
    cases s1r <;> cases s2r <;> cases qr <;> cases pr <;>
      simp [queryLoop, U64List3.toL] at h ⊢
  | .cons idxb irest, s1r, s2r, qr, pr, stepSibs, arities, initBuckets, heightInfos, colWs,
      s1, s2, qO, po, pis, lds, zeta, z0, lb, lg, lf, mla, pin, betas, fp, hN, hW, h => by
    cases s1r with | nil => exact (h rfl).elim | cons r1 s1rest =>
    cases s2r with | nil => exact (h rfl).elim | cons r2 s2rest =>
    cases qr with | nil => exact (h rfl).elim | cons rq qrest =>
    cases po with
    | noPreprocessed =>
      simp only [queryLoop, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
      split at h; · exact (h rfl).elim
      split at h; · exact (h rfl).elim
      rename_i _ hq
      obtain ⟨n1, n2, nq, -⟩ := verifyOneQuery_rows_native hN hW hq
      obtain ⟨t1, t2, tq, -⟩ := queryLoop_rows_native irest hN hW h
      exact ⟨fun q hq => (List.mem_cons.mp hq).elim (· ▸ n1) (t1 q),
        fun q hq => (List.mem_cons.mp hq).elim (· ▸ n2) (t2 q),
        fun q hq => (List.mem_cons.mp hq).elim (· ▸ nq) (tq q),
        fun _ hc => by cases hc⟩
    | somePreprocessed rd =>
      cases pr with | nil => exact (h rfl).elim | cons rp rprest =>
      simp only [queryLoop, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at h
      split at h; · exact (h rfl).elim
      split at h; · exact (h rfl).elim
      rename_i _ hq
      obtain ⟨n1, n2, nq, np⟩ := verifyOneQuery_rows_native hN hW hq
      obtain ⟨t1, t2, tq, tp⟩ := queryLoop_rows_native irest hN hW h
      exact ⟨fun q hq => (List.mem_cons.mp hq).elim (· ▸ n1) (t1 q),
        fun q hq => (List.mem_cons.mp hq).elim (· ▸ n2) (t2 q),
        fun q hq => (List.mem_cons.mp hq).elim (· ▸ nq) (tq q),
        fun _ _ q hq => (List.mem_cons.mp hq).elim (· ▸ np rd rfl) (tp rd rfl q)⟩

/-! ## Section 5: `pcsFriVerifyGF` Acceptance and `pcsFriVerifyGWithLog` Coverage -/

/-- Acceptance assembly for `Refine.LenientG.pcsFriVerifyGF` at `logFinalPolyLen = 0`,
`maxLogArity = 1`. -/
theorem pcsFriVerifyGF_one {G : ByteOracleFn} {fuel : Nat} {pzi : ByteList}
    {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {opening : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl}
    {lb nq cpb qpb pin : Nat} {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut}
    {indices : BitListList} {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList}
    {prows : U64List3} {qLoop : QueryLoopOut}
    (hcolD : colRes = sampleExtNGF G fuel ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po)))
    (hopenD : openRes = sampleExtNGF G fuel colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)))
    (hbetaD : betaRes = pcsBetasGF G fuel openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb)
    (hqpwD : qpwRes = pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings) opening.queryPowWitness qpb)
    (hidxD : indices = sampleQueryIndicesG G qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)))
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings = 3 + Refine.Pcs.prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = 1)
    (hk : tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) < 33)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) < 33)
    (hfit : heightsFit lds lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMultiG G s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm2 : mmcsVerifyMultiG G s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm3 : mmcsVerifyMultiG G qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
      mmcsVerifyMultiG G pc boP.openedValues (heightsPrep lds lb pis)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
            heightsMax (heightsPrep lds lb pis)))
        boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1)
    (hqlD : qLoop = queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) (lb + 0) 1
      betaRes.vals opening.finalPoly pin z0)
    (hql : qLoop.ok = 1)
    (hvc : verifyCommitMultiG G opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
      indices (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) 1 = 1) :
    pcsFriVerifyGF G fuel pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb 0 1 nq cpb qpb
      pin z0 = 1 := by
  subst hcolD hopenD hbetaD hqpwD hidxD hqlD
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) ≥ 33) := by
    omega
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := by omega
  unfold pcsFriVerifyGF pcsFriTailG
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hk' hcol hopen hbeta hqpw hm1 hm2 hm3 hprep hql hvc
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, pow2NatExact, Refine.Pcs.prepCnt, hk', hcol, hopen, hbeta, hqpw,
      hg', hfit, hio, hm1, hm2, hm3, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]
  | somePreprocessed _ =>
    obtain ⟨boP, rfl, rfl, hmp⟩ := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, pow2NatExact, Refine.Pcs.prepCnt, hk', hcol, hopen, hbeta, hqpw,
      hg', hfit, hio, hm1, hm2, hm3, hmp, hql, hvc, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.one_ne_zero, beq_iff_eq]

private theorem pcsFriVerifyGWithLog_mem {G : ByteOracleFn} {pzi : ByteList}
    {s1 s2 q : OpenedRound} {po : PreprocessedOpt} {opening : FriProof}
    {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList} {zeta z0 : ExtGl}
    {lb nq cpb qpb pin : Nat} {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut}
    {indices : BitListList} {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList}
    {prows : U64List3} {qLoop : QueryLoopOut} {log : List V6Entry}
    (hcolD : sampleExtNG G ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po)) = colRes)
    (hopenD : sampleExtNG G colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)) = openRes)
    (hbetaD : pcsBetasG G openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb = betaRes)
    (hqpwD : pcsCheckWitnessG G (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings)
      opening.queryPowWitness qpb = qpwRes)
    (hidxD : sampleQueryIndicesG G qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = indices)
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings = 3 + Refine.Pcs.prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = 1)
    (hk : tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) < 33)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) < 33)
    (hfit : heightsFit lds lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMultiG G s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm2 : mmcsVerifyMultiG G s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm3 : mmcsVerifyMultiG G qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
      mmcsVerifyMultiG G pc boP.openedValues (heightsPrep lds lb pis)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
            heightsMax (heightsPrep lds lb pis)))
        boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1 ∧
      ∀ e ∈ (mmcsVerifyMultiGWithLog G pc boP.openedValues (heightsPrep lds lb pis)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
            heightsMax (heightsPrep lds lb pis)))
        boP.openingProof (heightsMax (heightsPrep lds lb pis))).2, e ∈ log)
    (hqlD : queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) (lb + 0) 1
      betaRes.vals opening.finalPoly pin z0 = qLoop)
    (hql : qLoop.ok = 1)
    (hlogCol : ∀ e ∈ (sampleExtNGWithLog G ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po))).2, e ∈ log)
    (hlogOpen : ∀ e ∈ (sampleExtNGWithLog G colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin))).2, e ∈ log)
    (hlogBeta : ∀ e ∈ (pcsBetasGWithLog G openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb).2, e ∈ log)
    (hlogQpw : ∀ e ∈ (pcsCheckWitnessGWithLog G (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings)
      opening.queryPowWitness qpb).2, e ∈ log)
    (hlogIdx : ∀ e ∈ (sampleQueryIndicesGWithLog G qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).2, e ∈ log)
    (hlogM1 : ∀ e ∈ (mmcsVerifyMultiGWithLog G s1c boS1.openedValues (heightsAll lds lb) indices
      boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).2, e ∈ log)
    (hlogM2 : ∀ e ∈ (mmcsVerifyMultiGWithLog G s2c boS2.openedValues (heightsAll lds lb) indices
      boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).2, e ∈ log)
    (hlogM3 : ∀ e ∈ (mmcsVerifyMultiGWithLog G qc boQ.openedValues (heightsAll lds lb) indices
      boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).2, e ∈ log)
    (hlogVc : ∀ e ∈ (verifyCommitMultiGWithLog G opening.commitPhaseOpenings
      opening.commitPhaseCommits qLoop.allRows indices
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) 1).2, e ∈ log) :
    ∀ e ∈ (pcsFriVerifyGWithLog G pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb 0 1
      nq cpb qpb pin z0).2, e ∈ log := by
  have hcol1 : (sampleExtNGWithLog G ⟨byteListAppend pzi (pcsObs s1 s2 q po), .nil⟩
      (tensorNumChallenges (pcsMaxW s1 s2 q po))).1 = colRes :=
    ((sampleExtNGWithLog_tracksV6 _ _).val_eq G).trans hcolD
  have hopen1 : (sampleExtNGWithLog G colRes.state
      (tensorNumChallenges (pcsMaxOpen lds lb po pis pin))).1 = openRes :=
    ((sampleExtNGWithLog_tracksV6 _ _).val_eq G).trans hopenD
  have hbeta1 : (pcsBetasGWithLog G openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb).1 = betaRes :=
    ((pcsBetasGWithLog_tracksV6 _ _ _ _).val_eq G).trans hbetaD
  have hqpw1 : (pcsCheckWitnessGWithLog G (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings)
      opening.queryPowWitness qpb).1 = qpwRes :=
    ((pcsCheckWitnessGWithLog_tracksV6 _ _ _).val_eq G).trans hqpwD
  have hidx1 : (sampleQueryIndicesGWithLog G qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).1 = indices :=
    ((sampleQueryIndicesGWithLog_tracksV6 _ _ _).val_eq G).trans hidxD
  have hm1_1 : (mmcsVerifyMultiGWithLog G s1c boS1.openedValues (heightsAll lds lb) indices
      boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).1 = 1 :=
    ((mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G).trans hm1
  have hm2_1 : (mmcsVerifyMultiGWithLog G s2c boS2.openedValues (heightsAll lds lb) indices
      boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).1 = 1 :=
    ((mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G).trans hm2
  have hm3_1 : (mmcsVerifyMultiGWithLog G qc boQ.openedValues (heightsAll lds lb) indices
      boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0))).1 = 1 :=
    ((mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G).trans hm3
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) +
      tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := by omega
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) ≥ 33) := by
    omega
  intro e he
  unfold pcsFriVerifyGWithLog at he
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hk' hcol1 hopen1 hbeta1 hqpw1 hidx1 hm1_1 hm2_1 hm3_1
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hprep hqlD hlogCol hlogOpen hlogBeta hlogQpw
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, h3, h4, pow2NatSmall, Refine.Pcs.prepCnt, hk', hcol1, hopen1, hbeta1, hqpw1,
      hidx1, hm1_1, hm2_1, hm3_1, hcol, hopen, hbeta, hqpw, hg', hfit, hio, hqlD, hql,
      logPure, logBind, List.mem_append, List.not_mem_nil, bne_self_eq_false, Bool.false_eq_true,
      ↓reduceIte, Nat.one_ne_zero, beq_iff_eq, false_or] at he
    rcases he with h | h | h | h | h | h | h | h | h
    · exact hlogCol e h
    · exact hlogOpen e h
    · exact hlogBeta e h
    · exact hlogQpw e h
    · exact hlogIdx e h
    · exact hlogM1 e h
    · exact hlogM2 e h
    · exact hlogM3 e h
    · exact hlogVc e h
  | somePreprocessed _ =>
    obtain ⟨boP, rfl, rfl, hmp, hlogMp⟩ := hprep
    have hmp_1 : (mmcsVerifyMultiGWithLog G pc boP.openedValues (heightsPrep lds lb pis)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
            heightsMax (heightsPrep lds lb pis)))
        boP.openingProof (heightsMax (heightsPrep lds lb pis))).1 = 1 :=
      ((mmcsVerifyMultiGWithLog_tracksV6 _ _ _ _ _ _).val_eq G).trans hmp
    rw [hio] at h2
    simp only [h1, h2, h3, h4, pow2NatSmall, Refine.Pcs.prepCnt, hk', hcol1, hopen1, hbeta1, hqpw1,
      hidx1, hm1_1, hm2_1, hm3_1, hmp_1, hcol, hopen, hbeta, hqpw, hg', hfit, hio, hqlD, hql,
      logBind, logMap, List.mem_append, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq] at he
    rcases he with h | h | h | h | h | h | h | h | h | h
    · exact hlogCol e h
    · exact hlogOpen e h
    · exact hlogBeta e h
    · exact hlogQpw e h
    · exact hlogIdx e h
    · exact hlogM1 e h
    · exact hlogM2 e h
    · exact hlogM3 e h
    · exact hlogMp e h
    · exact hlogVc e h

/-! ## Section 6: Oracle-Parametric Refinement of `Pcs::pcs_fri_verify` -/

local macro "inCs%" hcl:ident : term =>
  `(fun _ hc => by rw [$hcl:ident]; simp only [List.mem_append, List.mem_cons, hc, true_or, or_true])

local macro "inLog%" hlg:ident : term =>
  `(fun _ he => by rw [$hlg:ident]; simp only [List.mem_append, he, true_or, or_true])

local macro "liftLog%" hlg:ident p:term : term =>
  `(by have _hl := $p; rw [$hlg:ident]; simp only [List.mem_append, _hl, true_or, or_true])

set_option maxRecDepth 4000 in
/-- **Oracle-parametric, fuel-parameterized refinement of `Pcs::pcs_fri_verify`:** every
`ObsFnV6 W G` derivation on represented arguments establishes `Heap.Extends h h'`,
`pinning ∈ {0, 1}`, and `PinsFit` under pinning; whenever it returns `1`, the lenient mirror
`Refine.LenientG.pcsFriVerifyGF G fuel` accepts, and when `fuel ≤ 64`, the strict mirror
`CompressWrapPureG.pcsFriVerifyG G` also accepts and every query recorded by
`CallsLogBase.pcsFriVerifyGWithLog G` occurs in `log`. -/
theorem pcs_fri_verify_refinesGF {G : ByteOracleFn} {fuel : Nat}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (C : PcsFriCalleesG G fuel cs log)
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hnq : Canon numQueries)
    (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32) (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound)
    (ob : ObsFnV6 W G "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs log) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
        (fuel ≤ 64 →
          pcsFriVerifyG G postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
            (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
            zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
          ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
            qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
            logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0).2,
            e ∈ log)) := by
  have extAll := obsFnG_v6_heap_extends ob
  let L := pcsEntryLeaves
  obtain ⟨x_cpc, x_pw, x_io, x_cpo, x_fp, x_qpw, m1, cs1, lg1, s1v, pov,
    vlc, m2, cs2, lg2, vz1, m3, cs3, lg3, vsub1, vlpw, m4, cs4, lg4,
    vlio, v3pc, m5, cs5, lg5, m6, vpc', cs6, lg6, vz2, m7, cs7, lg7,
    vsub2, vlcpo, m8, cs8, lg8, vfe, vfpn, vobs, m9, cs9, lg9,
    vro2, m10, cs10, lg10, vro1, m11, cs11, lg11, vpro, m12, cs12, lg12, m13,
    vin0, m14, cs14, lg14, vhs, m15, cs15, lg15, m16,
    vw0, m17, cs17, lg17, vw1, m18, cs18, lg18, vw2, m19, cs19, lg19,
    vw, m20, cs20, lg20, vmo, m21, cs21, lg21, vk1, m22, cs22, lg22,
    vk2, m23, cs23, lg23, vklt, m23b, cs23b, lg23b, vksum, m24, cs24, lg24, m25,
    vcol, vin1, vout1, m26, cs26, lg26, vopen, vin2, vout2,
    vcw, m27, cs27, lg27, vow, m28, cs28, lg28, m29, cs29, lg29,
    vbetas, vin3, vin4, m30, cs30, lg30, verow, m31, cs31, lg31, m32,
    vola, m33, cs33, lg33, m34, cs34, lg34, vin5, vout5,
    vgmax, vlt, m35, cs35, lg35, vhf, m36, cs36, lg36, vidx, m37, cs37, lg37,
    io1, io2, io3, s1rows, s1proof, s2rows, s2proof, qrows, qproof,
    vhall, m38, cs38, lg38, vm1, m39, cs39, lg39, vm2, m40, cs40, lg40,
    vm3, m41, cs41, lg41, vprows, m42, cs42, lg42, vib, m43, cs43, lg43,
    vhi, m44, cs44, lg44, vss, m45, cs45, lg45, vfri, m46, cs46, lg46, cs47, lg47,
    hopeq, seg1, evLenC, evLenPw, opS1, evZ1, hz1, evLenIo, evPC, opA3, hio3, evLenCpo, opS2, evZ2,
    hz2, ldfp, ldfpn, rfl, evPO, evRO1, evRO2, evRO3, evCat, rfl, evCH, evW0, evW1, evW2, seg2,
    evMO, evK1, evK2, opK, evKLt, hkLt1, rfl, evS1, evS2, evTW1, evTW2, evB, rfl, evER, evCat2,
    evOLA, evPW, opG, evLt, hlt1, evHF, hhf1, evSQ, ldio, ldio1, ldio2, evHA, evM1, hm1, evM2, hm2,
    evM3, hm3, seg3, evIB, evHI, evES, evQL, evVC, hcl, hlg⟩ :=
    MultiStarkSource.Aggregate.Obs.«Pcs::pcs_fri_verify».obsG rfl ob
  have bnd : ∀ {l : List (Call F)}, (∀ c ∈ l, c ∈ cs) → FieldArgsBounded l callBound :=
    fun s => hb.mono s
  obtain ⟨a1, a2, a3, a4, a5, hopv, hcpcR, hpwR, hioR, hcpoR, hfpR, hqpwOk⟩ := hop
  rw [hopv] at hopeq
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hopeq
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hopeq
  obtain ⟨wfS1, wfS2, wfQ, wfP, wfF, wfL⟩ := wf
  obtain ⟨wfC, wfW, wfIO, wfSt, wfFP, -⟩ := wfF
  -- Pinned rounds
  have key : Heap.Extends h m1 ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      RepRound m1 (pinStage1 pinning stage1 mainPins) s1v ∧
      RepPrep m1 (pinPrep pinning prepOpt fixedPins) pov := by
    rcases seg1 with ⟨hp0, hres, rfl, rfl, -⟩ |
      ⟨v, m, cs', _, hp0, hp1, hpov, lfp, hres, evap, rfl, rfl, -⟩ |
      ⟨rd, v1, m1', cs1', _, v2, m2', cs2', _, hp0, hp1, hne, hpov, evap1, hres, evap2,
        rfl, rfl, -⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 0 :=
        natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp0)
      subst this
      exact ⟨Heap.Extends.refl _, .inl rfl, by simp, by simpa [pinStage1] using hs1,
        by simpa [pinPrep] using hpo⟩
    · simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hres
      obtain ⟨rfl, rfl⟩ := hres
      have : pinning = 1 :=
        natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp1)
      subst this
      cases prepOpt with
      | somePreprocessed rd =>
        obtain ⟨q', hq', -⟩ := hpo; rw [hq'] at hpov; simp at hpov
      | noPreprocessed =>
        rcases extListList_inv hfp lfp with ⟨rfl, -⟩ | ⟨_, _, _, _, _, he, _⟩
        swap; · simp at he
        obtain ⟨ext1, hok, hrep⟩ := L.appendPinRows hs1 hmp (dp% evap) (bnd (inCs% hcl))
        refine ⟨ext1, .inr rfl, fun _ => ⟨hok, rfl⟩, by simpa [pinStage1] using hrep, ?_⟩
        simpa [pinPrep, Refine.RepPrepOpt] using hpov
    · have : pinning = 1 :=
        natCast_inj hpin (by simp [Canon, Refine.p]) (by simpa using Value.field.inj hp1)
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
        obtain ⟨ext1, hok1, hrep1⟩ := L.appendPinRows hrr hfp (dp% evap1) (bnd (inCs% hcl))
        obtain ⟨ext2, hok2, hrep2⟩ := L.appendPinRows (repRound_mono ext1 hs1)
          (repExtListList_mono ext1 hmp) (dp% evap2) (bnd (inCs% hcl))
        refine ⟨ext1.trans ext2, .inr rfl, fun _ => ⟨hok2, hok1⟩,
          by simpa [pinStage1] using hrep2, ?_⟩
        simp only [pinPrep, ↓reduceIte]
        exact ⟨_, rfl, repRound_mono ext2 hrep1⟩
  obtain ⟨ext1, hpin01, hfit, hS1, hPO⟩ := key
  refine ⟨extAll, hpin01, hfit, fun hr1 => ?_⟩
  have hcpLt := wfC.1; rw [capsL_eq] at hcpLt
  have hpwLt := wfW.1
  have hioLt := wfIO.1; rw [openingsL_eq] at hioLt
  have hstLt := wfSt.1; rw [stepsL_eq] at hstLt
  have hldLt := wfL.1
  have hldR : RepU8List h logDegrees vld := hld
  -- Proof shape and length checks
  obtain ⟨rfl, rfl⟩ := length_at (listTy digestPTy) (by decide +kernel) (dropLenCap evLenC)
    (repMerkleCapList_mono ext1 hcpcR)
  obtain ⟨rfl, rfl⟩ := length_at (.array .field 8) (by decide +kernel) (dropLenU64 evLenPw)
    (repU64List_mono ext1 hpwR)
  obtain rfl := sub_eval opS1
  subst hz1
  obtain ⟨hz1', rfl⟩ := isZero_one (dp% evZ1)
  have hpwEq := len_eq hpwLt hcpLt hz1'
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::BatchMultiOpening" [])
    (by decide +kernel) (dropLenBo evLenIo) (repBatchOpeningList_mono ext1 hioR)
  obtain ⟨rfl, rfl⟩ := prep_count_refines hPO (dp% evPC)
  obtain rfl := add_eval opA3
  have hioEq :
      opening.inputOpenings.toL.length = 3 + Refine.Pcs.prepCnt (pinPrep pinning prepOpt fixedPins) := by
    have hcl3 : Refine.Pcs.prepCnt (pinPrep pinning prepOpt fixedPins) ≤ 1 := by
      unfold Refine.Pcs.prepCnt; split <;> omega
    have hc : Canon (3 + Refine.Pcs.prepCnt (pinPrep pinning prepOpt fixedPins)) := by
      unfold Canon Refine.p; show _ < 18446744069414584321; omega
    apply natCast_inj (lt_trans hioLt countBound_lt_p) hc
    have := Value.field.inj hio3; rw [this]; push_cast; rfl
  obtain ⟨rfl, rfl⟩ := length_at (.named "ProofDeserialize::CommitPhaseMultiStep" [])
    (by decide +kernel) (dropLenStep evLenCpo) (repCommitStepList_mono ext1 hcpoR)
  obtain rfl := sub_eval opS2
  subst hz2
  obtain ⟨hz2', rfl⟩ := isZero_one (dp% evZ2)
  have hcpoEq := len_eq hstLt hcpLt hz2'
  rcases extList_inv (repExtList_mono ext1 hfpR) ldfp with ⟨-, he⟩ |
    ⟨fe, fs, q1, hfpEq, he, hfe, hfs⟩
  · simp at he
  simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at he
  obtain ⟨rfl, rfl⟩ := he
  rcases extList_inv hfs ldfpn with ⟨rfl, -⟩ | ⟨_, _, _, _, he, _⟩
  swap; · simp at he
  -- Opened values absorbed onto transcript
  have e13 : Heap.Extends h (m7 ++ [.construct
      MultiStarkSource.Aggregate.Obs.Names.«Lists::Node<Field>» "Nil" []]) :=
    ext1.trans (Heap.Extends.snoc _ _)
  obtain ⟨x12, hpro⟩ := L.prepOnto (repPrep_mono (Heap.Extends.snoc _ _) hPO) (bytes_nil m7)
    (dp% evPO) (bnd (inCs% hcl))
  obtain ⟨x11, hro1⟩ := L.roundOnto (repRound_mono (e13.trans x12) hq) hpro
    (dp% evRO1) (bnd (inCs% hcl))
  obtain ⟨x10, hro2⟩ := L.roundOnto (repRound_mono ((e13.trans x12).trans x11) hs2) hro1
    (dp% evRO2) (bnd (inCs% hcl))
  obtain ⟨x9, hro3⟩ := L.roundOnto
    (repRound_mono (((Heap.Extends.snoc _ _).trans x12).trans (x11.trans x10)) hS1) hro2
    (dp% evRO3) (bnd (inCs% hcl))
  have e9 : Heap.Extends h m9 := (((e13.trans x12).trans x11).trans x10).trans x9
  obtain ⟨x14, hin0⟩ := concat_bytes (dropConcatField evCat) (RepBytes.mono e9 hin) hro3
  have e14 := e9.trans x14
  obtain ⟨x15, hhs⟩ := collect_heights_desc_obs logBlowup hlb logDegrees
    (repU8List_mono (e14.trans (Heap.Extends.snoc _ _)) hldR) (natList_store_nil m14) (dp% evCH)
  have e15 := (e14.trans (Heap.Extends.snoc _ _)).trans x15
  have e0 : (.field 0 : SourceValue F) = natV 0 := by simp [natV]
  rw [e0] at evW0 evMO
  have rows (r' : OpenedRound) (hw : Refine.ProofDes.OpenedRoundWf Refine.ProofDes.countBound r') :
      ∀ mat ∈ r'.toL, ∀ row ∈ mat.toL, extGlListLen row < Refine.p :=
    fun mat hm row hr => lt_trans (rows_lt hw mat hm row hr) countBound_lt_p
  have y7 : Heap.Extends m7 m9 :=
    (((Heap.Extends.snoc _ _).trans x12).trans x11).trans x10 |>.trans x9
  have y9 : Heap.Extends m9 m15 := x14.trans ((Heap.Extends.snoc _ _).trans x15)
  obtain ⟨rfl, rfl, hw0⟩ := L.roundMaxWidth (repRound_mono (y7.trans y9) hS1)
    (by norm_num) (rows _ wfS1) (dp% evW0) (bnd (inCs% hcl))
  obtain ⟨rfl, rfl, hw1⟩ := L.roundMaxWidth (repRound_mono e15 hs2) hw0
    (rows _ wfS2) (dp% evW1) (bnd (inCs% hcl))
  obtain ⟨rfl, rfl, hw2⟩ := L.roundMaxWidth (repRound_mono e15 hq) hw1
    (rows _ wfQ) (dp% evW2) (bnd (inCs% hcl))
  have hW : vw = natV (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) ∧
      pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins) < 2 ^ 32 ∧ m20 = m19 := by
    rcases prep_shape (repPrep_mono (y7.trans y9) hPO) with ⟨hP, hv⟩ | ⟨rd, a, hP, hv, hrd⟩
    · rw [hP]
      rcases seg2 with ⟨-, rfl, rfl, -, -⟩ | ⟨pr, cs', _, hne, hpo2, -, -, -⟩
      · exact ⟨rfl, hw2, rfl⟩
      · rw [hv] at hpo2; simp at hpo2
    · rw [hP] at wfP; rw [hP]
      rcases seg2 with ⟨hpo2, -, -, -, -⟩ | ⟨pr, cs', _, hne, hpo2, evw, hcs2, -⟩
      · rw [hv] at hpo2; simp at hpo2
      · rw [hv] at hpo2
        simp only [Value.construct.injEq, List.cons.injEq, and_true, true_and] at hpo2
        subst hpo2
        obtain ⟨rfl, rfl, hw3⟩ := L.roundMaxWidth hrd hw2 (rows _ wfP) (dp% evw)
          (bnd (fun _ hc => by
            rw [hcl, hcs2]; simp only [List.mem_append, List.mem_cons, hc, true_or, or_true]))
        exact ⟨rfl, hw3, rfl⟩
  obtain ⟨rfl, hWlt, rfl⟩ := hW
  have hldLen : natListLen logDegrees < 2 ^ 56 := by rw [natListLen_toL]; exact hldLt
  obtain ⟨rfl, rfl, hmoLt⟩ := L.maxOpenings hhs hlb (repU8List_mono e15 hldR)
    (repPrep_mono (y7.trans y9) hPO) (repOptIdxList_mono e15 hpi)
    hpin01 (by norm_num) hldLen (dp% evMO) (bnd (inCs% hcl))
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hWlt) (dp% evK1)
  obtain ⟨rfl, rfl⟩ := tensor_num_challenges_refines (canon_of_lt32 hmoLt) (dp% evK2)
  obtain rfl := add_eval opK
  subst hkLt1
  have hk33C : Canon (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2
      qOpened (pinPrep pinning prepOpt fixedPins)) +
      tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
        (pinPrep pinning prepOpt fixedPins) prepIndices pinning)) := by
    have h1 := tncFuel_le 32 (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)) 1 0
    have h2 := tncFuel_le 32 (pcsMaxOpen logDegrees logBlowup
      (pinPrep pinning prepOpt fixedPins) prepIndices pinning) 1 0
    unfold Canon Refine.p tensorNumChallenges; show _ < 18446744069414584321; omega
  have hkSumN : (.field (((tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2
      qOpened (pinPrep pinning prepOpt fixedPins)) : Nat) : F) +
      ((tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
        (pinPrep pinning prepOpt fixedPins) prepIndices pinning) : Nat) : F)) : SourceValue F) =
      natV (tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)) +
        tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
          (pinPrep pinning prepOpt fixedPins) prepIndices pinning)) := by simp [natV]
  rw [show maxOpeningsAcrossHeights (collectHeightsDesc logDegrees logBlowup .nil) logBlowup
      logDegrees (pinPrep pinning prepOpt fixedPins) prepIndices pinning 0 =
      pcsMaxOpen logDegrees logBlowup (pinPrep pinning prepOpt fixedPins) prepIndices pinning
      from rfl] at evKLt
  rw [hkSumN, show (.field 33 : SourceValue F) = natV 33 by simp [natV]] at evKLt
  obtain ⟨hk33, -, -, hm23b⟩ := lt_one hk33C
    (by unfold Canon Refine.p; show 33 < 18446744069414584321; omega) (dp% evKLt)
  subst m23b
  -- Folding height bound `< 33` (extracted before `pcs_check_witness` to bound `obsOnes`)
  obtain rfl := add_eval opG
  subst hlt1
  have h33 : (.field 33 : SourceValue F) = natV 33 := by simp [natV]
  have hgN : (.field (((opening.commitPhaseCommits.toL.length : Nat) : F) + (logBlowup : F)) :
      SourceValue F) = natV (opening.commitPhaseCommits.toL.length + logBlowup) := by simp [natV]
  rw [h33, hgN] at evLt
  rw [hgN] at evHF evSQ evM1 evM2 evM3 seg3 evQL evVC
  have hgC : Canon (opening.commitPhaseCommits.toL.length + logBlowup) := by
    unfold Canon Refine.p; show _ < 18446744069414584321
    have := lt_trans hcpLt (show Refine.ProofDes.countBound < 2 ^ 57 by decide)
    omega
  obtain ⟨hg33, -, -, hm35⟩ := lt_one hgC
    (by unfold Canon Refine.p; show 33 < 18446744069414584321; omega) (dp% evLt)
  -- Tensor challenges
  let st0 : ChallengerState :=
    ⟨byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)), .nil⟩
  let kCol := tensorNumChallenges (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
    (pinPrep pinning prepOpt fixedPins))
  let kOpen := tensorNumChallenges (pcsMaxOpen logDegrees logBlowup
    (pinPrep pinning prepOpt fixedPins) prepIndices pinning)
  obtain ⟨x24, hcolOk, ⟨vl, vi', vo', heq1, hcolR, hin1R, hout1R⟩, hlogColFn⟩ :=
    C.sampleExtN (st := st0) (inCs% hcl) (inLog% hlg)
      (RepBytes.mono (((Heap.Extends.snoc _ _).trans x15).trans (Heap.Extends.snoc _ _)) hin0)
      (bytes_nil m23) hobs (.inl rfl) (tnc_canon _) evS1 (bnd (inCs% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq1
  obtain ⟨rfl, rfl, rfl⟩ := heq1
  obtain ⟨hl60_1, hout1⟩ := sampleExtNGF_inv kCol hobs (.inl rfl) hcolOk
  obtain ⟨x26, hopenOk, ⟨vl, vi', vo', heq2, hopenR, hin2R, hout2R⟩, hlogOpenFn⟩ :=
    C.sampleExtN (inCs% hcl) (inLog% hlg) hin1R hout1R hl60_1 hout1 (tnc_canon _) evS2
      (bnd (inCs% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq2
  obtain ⟨rfl, rfl, rfl⟩ := heq2
  obtain ⟨hl60_2, -⟩ := sampleExtNGF_inv kOpen hl60_1 hout1 hopenOk
  obtain ⟨x27, hcwR⟩ := L.tensorWeights (repExtList_mono x26 hcolR) hWlt (dp% evTW1)
    (bnd (inCs% hcl))
  obtain ⟨x28, hlowR⟩ := L.tensorWeights (repExtList_mono x27 hopenR) hmoLt (dp% evTW2)
    (bnd (inCs% hcl))
  have e28 : Heap.Extends h m28 :=
    (((e14.trans ((Heap.Extends.snoc _ _).trans x15)).trans (Heap.Extends.snoc _ _)).trans
      (x24.trans x26)).trans (x27.trans x28)
  -- Commit-phase betas and query proof-of-work
  have hlenW : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits := by
    rw [u64ListLen_toL, merkleCapListLen_toL, hpwEq]
  obtain ⟨x29, hbOk, ⟨vb, vi3, heq3, hbetR, hin3R⟩, hlogBetaFn⟩ :=
    C.pcsBetas (inCs% hcl) (inLog% hlg) (RepBytes.mono (x27.trans x28) hin2R)
      (repMerkleCapList_mono e28 hcpcR) (repU64List_mono e28 hpwR) hcb hlenW hl60_2 evB
      (bnd (inCs% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq3
  obtain ⟨rfl, rfl⟩ := heq3
  obtain ⟨hl60_3, hbLen⟩ := pcsBetasGF_inv opening.commitPhaseCommits hl60_2 hbOk
  have e29 := e28.trans x29
  obtain ⟨x31, hrowR⟩ := L.extRowOnto
    (repExtList_mono (e29.trans (Heap.Extends.snoc _ _)) hfpR) (bytes_nil m29) (dp% evER)
    (bnd (inCs% hcl))
  obtain ⟨x30, hin4R⟩ := concat_bytes (dropConcatField evCat2)
    (RepBytes.mono ((Heap.Extends.snoc _ _).trans x31) hin3R) hrowR
  have e30 := ((e29.trans (Heap.Extends.snoc _ _)).trans x31).trans x30
  obtain ⟨x33, holaR⟩ := L.obsLogArities hin4R (repMerkleCapList_mono e30 hcpcR) (dp% evOLA)
    (bnd (inCs% hcl))
  have hqpwLen : byteListLen (obsOnes (byteListAppend
      (pcsBetasGF G fuel (sampleExtNGF G fuel (sampleExtNGF G fuel st0 kCol).state
        kOpen).state.input opening.commitPhaseCommits opening.commitPowWitnesses
        commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits) + 8 < 2 ^ 64 := by
    rw [len_obsOnes, CompressWrapSpec.byteListLen_append, hfpEq, len_extRowOnto_singleton]; omega
  obtain ⟨x34, hqOk, ⟨vi5, vo5, heq4, hin5R, hout5R⟩, hlogQpw⟩ :=
    C.pcsCheckWitness holaR hqpwOk hqb hqpwLen evPW (bnd (inCs% hcl))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at heq4
  obtain ⟨rfl, rfl⟩ := heq4
  obtain ⟨hlen5, -⟩ := pcsCheckWitnessG_inv hqpwLen hqOk
  have e34 := (e30.trans x33).trans x34
  subst hm35
  rw [hnc] at evHF
  obtain ⟨rfl, rfl⟩ := heights_fit_obs logBlowup _ hlb (by omega) logDegrees
    (repU8List_mono e34 hldR) (lt_trans (by rw [natListLen_toL]; exact hldLt) countBound_lt_p)
    (dp% evHF)
  have hfit1 : heightsFit logDegrees logBlowup
      (opening.commitPhaseCommits.toL.length + logBlowup) = 1 := by
    have hle := heightsFit_le logDegrees logBlowup
      (opening.commitPhaseCommits.toL.length + logBlowup)
    exact natCast_inj (by unfold Canon Refine.p; show _ < 18446744069414584321; omega)
      (by unfold Canon Refine.p; show 1 < 18446744069414584321; omega)
      (by simpa using Value.field.inj hhf1)
  -- Query indices
  obtain ⟨x37, hidxR, hlogIdx⟩ :=
    C.sampleQueryIndices hin5R hout5R hlen5 hnq (by omega) evSQ (bnd (inCs% hcl))
  have e37 := e34.trans x37
  obtain ⟨bo1, io1', hioE, hbo1, hio1R⟩ :=
    batchOpenings_cons (repBatchOpeningList_mono e37 hioR) ldio
  obtain ⟨bo2, io2', rfl, hbo2, hio2R⟩ := batchOpenings_cons hio1R ldio1
  obtain ⟨bo3, io3', rfl, hbo3, hio3R⟩ := batchOpenings_cons hio2R ldio2
  obtain ⟨hr1R, hp1R⟩ := batchOpening_mk hbo1
  obtain ⟨hr2R, hp2R⟩ := batchOpening_mk hbo2
  obtain ⟨hr3R, hp3R⟩ := batchOpening_mk hbo3
  have hg32 : opening.commitPhaseCommits.toL.length + logBlowup ≤ 32 := by omega
  have hioWf : ∀ bo ∈ opening.inputOpenings.toL,
      Refine.ProofDes.BatchOpeningWf Refine.ProofDes.countBound bo :=
    fun bo hbo => wfIO.2 bo (by rw [openingsL_eq]; exact hbo)
  have hmem1 : bo1 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem2 : bo2 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  have hmem3 : bo3 ∈ opening.inputOpenings.toL := by rw [hioE]; simp [BatchMultiOpeningList.toL]
  obtain ⟨x38, hallR⟩ := heights_all_obs logBlowup hlb logDegrees
    (repU8List_mono e37 hldR) (dp% evHA)
  have x39 : Heap.Extends m38 m39 := obsFnG_v6_heap_extends evM1
  have x40 : Heap.Extends m39 m40 := obsFnG_v6_heap_extends evM2
  have x41 : Heap.Extends m40 m41 := obsFnG_v6_heap_extends evM3
  have e41 : Heap.Extends h m41 := (((e37.trans x38).trans x39).trans x40).trans x41
  have x3741 : Heap.Extends m37 m41 := ((x38.trans x39).trans x40).trans x41
  have hfitAll := heightsFit_one logDegrees logBlowup _ hfit1
  let indices := sampleQueryIndicesG G
    (pcsCheckWitnessG G (obsOnes (byteListAppend
      (pcsBetasGF G fuel (sampleExtNGF G fuel (sampleExtNGF G fuel st0 kCol).state
        kOpen).state.input opening.commitPhaseCommits opening.commitPowWitnesses
        commitPowBits).state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
      opening.queryPowWitness queryPowBits).state
    numQueries (opening.commitPhaseCommits.toL.length + logBlowup)
  -- Preprocessed rows (deferring `mmcsVerifyMulti` until `LeafNative` follows from `queryLoop`)
  have hprepPre : ∃ prowsV : U64List3, RepU64List3 m42 prowsV vprows ∧ Heap.Extends m41 m42 ∧
      ((∀ rd, pinPrep pinning prepOpt fixedPins = .somePreprocessed rd →
          ∀ q ∈ prowsV.toL, Refine.Mmcs.LeafNative q) →
        PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV fun boP =>
          mmcsVerifyMultiG G prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
            (dropIndexBits indices
              (opening.commitPhaseCommits.toL.length + logBlowup -
                heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
            boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1 ∧
          ∀ e ∈ (mmcsVerifyMultiGWithLog G prepCommit boP.openedValues
            (heightsPrep logDegrees logBlowup prepIndices)
            (dropIndexBits indices
              (opening.commitPhaseCommits.toL.length + logBlowup -
                heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
            boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices))).2,
            e ∈ lg42) := by
    rcases seg3 with ⟨hpo3, ld3, rfl, rfl, -, -⟩ |
      ⟨rd, io4, pr, pproof, vhp, ma, csa, _, vhm, mb, csb, _, vpidx, mc, csc, _,
        vsub, vmm, md, csd, lgd, hne, hpo3, ld3, ld4, evhp, evhm, opP, evdrop, evmm, hmm,
        rfl, rfl, hcs3, hlg3⟩
    · refine ⟨.nil, u64List3_store_nil m41, Heap.Extends.snoc _ _, fun _ => ?_⟩
      rcases prep_shape hPO with ⟨hP, -⟩ | ⟨rd, a, -, hv, -⟩
      · rw [hP]; exact ⟨batchOpenings_nil (repBatchOpeningList_mono x3741 hio3R) ld3, rfl⟩
      · rw [hv] at hpo3; simp at hpo3
    · rcases prep_shape hPO with ⟨-, hv⟩ | ⟨rd', a, hP, -, -⟩
      · exact absurd hv (hne [] rfl)
      · obtain ⟨boP, io4', rfl, hboP, hio4R⟩ :=
          batchOpenings_cons (repBatchOpeningList_mono x3741 hio3R) ld3
        have := batchOpenings_nil hio4R ld4
        subst this
        obtain ⟨hrPR, hpPR⟩ := batchOpening_mk hboP
        obtain ⟨xa, hphR⟩ := heights_prep_obs logBlowup hlb logDegrees
          (repU8List_mono e41 hldR) (repOptIdxList_mono e41 hpi) (dp% evhp)
        obtain ⟨rfl, hmC, rfl⟩ := heights_max_obs _ hphR (dp% evhm)
        have hmle : heightsMax (heightsPrep logDegrees logBlowup prepIndices) ≤
            opening.commitPhaseCommits.toL.length + logBlowup := by
          apply heightsMax_le; intro x hx
          obtain ⟨ld, hld', rfl⟩ := mem_heightsPrep _ _ _ x hx
          exact hfitAll ld hld'
        obtain rfl := sub_eval opP
        have hsubN : (.field (((opening.commitPhaseCommits.toL.length + logBlowup : Nat) : F) -
            ((heightsMax (heightsPrep logDegrees logBlowup prepIndices) : Nat) : F)) :
              SourceValue F) =
            natV (opening.commitPhaseCommits.toL.length + logBlowup -
              heightsMax (heightsPrep logDegrees logBlowup prepIndices)) := by
          simp only [natV, Nat.cast_sub hmle]
        rw [hsubN] at evdrop
        obtain ⟨xc, hdropR⟩ := L.dropIndexBits (repBitListList_mono (x3741.trans xa) hidxR)
          (by unfold Canon Refine.p at hgC ⊢; omega) (dp% evdrop)
          (bnd (fun _ hc => by
            rw [hcl, hcs3]; simp only [List.mem_append, List.mem_cons, hc, true_or, or_true]))
        have xd : Heap.Extends mc m42 := obsFnG_v6_heap_extends evmm
        refine ⟨boP.openedValues, repU64List3_mono ((xa.trans xc).trans xd) hrPR,
          (xa.trans xc).trans xd, fun hnatP => ?_⟩
        have hmemP : boP ∈ opening.inputOpenings.toL := by
          rw [hioE]; simp [BatchMultiOpeningList.toL]
        obtain ⟨-, hmmP⟩ := C.mmcsVerifyMulti
          (cap_mmcs (repMerkleCap_mono ((e41.trans xa).trans xc) hpc))
          (rows3_mmcs (repU64List3_mono (xa.trans xc) hrPR))
          (repNatList_mono xc hphR) (bitss_mmcs hdropR)
          (cap_mmcs (repMerkleCap_mono (xa.trans xc) hpPR)) hmC
          (leavesOk_of hg32 (dropIndexBits_shape _ _ _ (sampleQueryIndicesG_shape G numQueries _ _))
            (hnatP rd' hP))
          ⟨(batchOpening_lens (hioWf boP hmemP)).1,
            by rw [Refine.Pcs.dropIndexBits_len, sampleQueryIndicesG_len]; exact hnq,
            (batchOpening_lens (hioWf boP hmemP)).2⟩ evmm
          (bnd (fun _ hc => by
            rw [hcl, hcs3]; simp only [List.mem_append, List.mem_cons, hc, true_or, or_true]))
        obtain ⟨hmpOk, hmpLog⟩ := hmmP hmm
        rw [hP]
        exact ⟨boP, rfl, rfl, hmpOk, fun e he => liftLog% hlg3 (hmpLog e he)⟩
  obtain ⟨prowsV, hprowsR, x42, hprepFn⟩ := hprepPre
  have e42 := e41.trans x42
  have y29 : Heap.Extends m29 m42 := (Heap.Extends.snoc m29 _).trans x31 |>.trans x30
    |>.trans x33 |>.trans x34 |>.trans x37 |>.trans x3741 |>.trans x42
  have y28 : Heap.Extends m28 m42 := x29.trans y29
  have y15 : Heap.Extends m23 m42 := (Heap.Extends.snoc m23 _).trans x24 |>.trans x26 |>.trans x27
    |>.trans x28 |>.trans y28
  obtain ⟨x43, hibR⟩ := build_init_buckets_obs _ (repNatList_mono y15 hhs)
    (repExtList_mono y28 hlowR) (dp% evIB)
  have hhsB : ∀ x ∈ (collectHeightsDesc logDegrees logBlowup .nil).toL, logBlowup ≤ x ∧ x ≤ 32 := by
    intro x hx
    rcases mem_collectHeightsDesc _ _ _ x hx with h0 | ⟨ld, hld', rfl⟩
    · simp [NatList.toL] at h0
    · have := hfitAll ld hld'; omega
  obtain ⟨x44, hhiR⟩ := L.buildHeightInfos (repNatList_mono (y15.trans x43) hhs) hlb hzeta hhsB
    (dp% evHI) (bnd (inCs% hcl))
  obtain ⟨x45, hssR⟩ := L.extractStepSibs
    (repCommitStepList_mono ((e42.trans x43).trans x44) hcpoR) (dp% evES) (bnd (inCs% hcl))
  have y42 : Heap.Extends m42 m45 := (x43.trans x44).trans x45
  have y27 : Heap.Extends m27 m45 := (x28.trans y28).trans y42
  -- Query loop (evaluates before MMCS checks to discharge `LeafNative`)
  have hnR : commitStepListLen opening.commitPhaseOpenings =
      merkleCapListLen opening.commitPhaseCommits := by
    rw [commitStepListLen_toL, merkleCapListLen_toL, hcpoEq]
  have hbLen' := hbLen
  dsimp only [kCol, kOpen, pcsMaxOpen] at hbLen'
  obtain ⟨x46, hqlOk, hfriR⟩ := L.queryLoop
    (arities := onesList (commitStepListLen opening.commitPhaseOpenings))
    (repBitListList_mono (x3741.trans (x42.trans y42)) hidxR)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr1R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr2R)
    (repU64List3_mono (x38.trans x39 |>.trans x40 |>.trans x41 |>.trans x42 |>.trans y42) hr3R)
    (repU64List3_mono y42 hprowsR) hssR (repBucketList_mono (x44.trans x45) hibR)
    (repHeightInfoList_mono x45 hhiR) (repExtList_mono y27 hcwR)
    (repRound_mono ((y7.trans y9).trans (y15.trans y42)) hS1)
    (repRound_mono (e42.trans y42) hs2) (repRound_mono (e42.trans y42) hq)
    (repPrep_mono ((y7.trans y9).trans (y15.trans y42)) hPO)
    (repOptIdxList_mono (e42.trans y42) hpi) (repU8List_mono (e42.trans y42) hldR) hzeta hlb hgC
    (repExtList_mono (y29.trans y42) hbetR) hfe hpin01 hz0
    (onesList_one _) (by rw [onesList_len, hbLen', hnR])
    (by rw [sibs_len, hbLen', hnR]) hg32 (by rw [hbLen', merkleCapListLen_toL]; omega)
    (bucketsDesc_buildInitBuckets _ _ _ (heightsDesc_collectHeightsDesc _ _ _ _ trivial hfitAll))
    (dp% evQL) (bnd (inCs% hcl))
  have hlds28 : logDegrees.toL.length < 2 ^ 28 := by rw [← natListLen_toL, ← hnc]; exact hnc28
  obtain ⟨hnat1, hnat2, hnat3, hnatP⟩ :=
    queryLoop_rows_native _ hlds28 hWlt (by rw [hqlOk]; exact Nat.one_ne_zero)
  -- MMCS checks for stage 1, stage 2, quotient, and optional preprocessed round
  obtain ⟨-, hmm1Fn⟩ := C.mmcsVerifyMulti
    (cap_mmcs (repMerkleCap_mono (e37.trans x38) hs1c))
    (rows3_mmcs (repU64List3_mono x38 hr1R)) hallR
    (bitss_mmcs (repBitListList_mono x38 hidxR))
    (cap_mmcs (repMerkleCap_mono x38 hp1R)) hgC
    (leavesOk_of hg32 (sampleQueryIndicesG_shape G numQueries _ _) hnat1)
    ⟨(batchOpening_lens (hioWf bo1 hmem1)).1, by rw [sampleQueryIndicesG_len]; exact hnq,
      (batchOpening_lens (hioWf bo1 hmem1)).2⟩ evM1 (bnd (inCs% hcl))
  obtain ⟨hmm1, hlogM1⟩ := hmm1Fn hm1
  obtain ⟨-, hmm2Fn⟩ := C.mmcsVerifyMulti
    (cap_mmcs (repMerkleCap_mono ((e37.trans x38).trans x39) hs2c))
    (rows3_mmcs (repU64List3_mono (x38.trans x39) hr2R)) (repNatList_mono x39 hallR)
    (bitss_mmcs (repBitListList_mono (x38.trans x39) hidxR))
    (cap_mmcs (repMerkleCap_mono (x38.trans x39) hp2R)) hgC
    (leavesOk_of hg32 (sampleQueryIndicesG_shape G numQueries _ _) hnat2)
    ⟨(batchOpening_lens (hioWf bo2 hmem2)).1, by rw [sampleQueryIndicesG_len]; exact hnq,
      (batchOpening_lens (hioWf bo2 hmem2)).2⟩ evM2 (bnd (inCs% hcl))
  obtain ⟨hmm2, hlogM2⟩ := hmm2Fn hm2
  obtain ⟨-, hmm3Fn⟩ := C.mmcsVerifyMulti
    (cap_mmcs (repMerkleCap_mono (((e37.trans x38).trans x39).trans x40) hqc))
    (rows3_mmcs (repU64List3_mono ((x38.trans x39).trans x40) hr3R))
    (repNatList_mono (x39.trans x40) hallR)
    (bitss_mmcs (repBitListList_mono ((x38.trans x39).trans x40) hidxR))
    (cap_mmcs (repMerkleCap_mono ((x38.trans x39).trans x40) hp3R)) hgC
    (leavesOk_of hg32 (sampleQueryIndicesG_shape G numQueries _ _) hnat3)
    ⟨(batchOpening_lens (hioWf bo3 hmem3)).1, by rw [sampleQueryIndicesG_len]; exact hnq,
      (batchOpening_lens (hioWf bo3 hmem3)).2⟩ evM3 (bnd (inCs% hcl))
  obtain ⟨hmm3, hlogM3⟩ := hmm3Fn hm3
  have hprepM := hprepFn hnatP
  -- Commit-phase Merkle openings
  have hstWf : ∀ st ∈ opening.commitPhaseOpenings.toL,
      Refine.ProofDes.CommitStepWf Refine.ProofDes.countBound st :=
    fun st hst => wfSt.2 st (by rw [stepsL_eq]; exact hst)
  obtain ⟨hvc, hAr, hlogVc⟩ := C.verifyCommitMulti
    (repCommitStepList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpoR)
    (repMerkleCapList_mono (((e42.trans x43).trans x44).trans (x45.trans x46)) hcpcR) hfriR
    (repBitListList_mono ((x3741.trans (x42.trans y42)).trans x46) hidxR) hgC hcpoEq.symm
    (by omega) (fun st hst => (commitStep_lens (hstWf st hst)).1)
    (by rw [sampleQueryIndicesG_len]; exact hnq)
    (indicesShape_mono hg32 (sampleQueryIndicesG_shape G numQueries _ _))
    (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).1
    (lt_of_le_of_lt (queryLoop_rows _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).2
      (by rw [sampleQueryIndicesG_len]; exact hnq))
    (fun st hst => (commitStep_lens (hstWf st hst)).2) evVC (bnd (inCs% hcl)) hr1
  have hOO : ∀ X, obsLogArities X opening.commitPhaseOpenings = obsOnes X opening.commitPhaseCommits :=
    fun X => obsLogArities_eq _ X _ hAr hnR
  have hG : sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0) =
      opening.commitPhaseCommits.toL.length + logBlowup := by
    simp only [sum_arities _ hAr, hnR, merkleCapListLen_toL, Nat.add_zero]
  have hArE := arities_eq_ones _ hAr
  have hioLen : batchOpeningListLen opening.inputOpenings =
      3 + Refine.Pcs.prepCnt (pinPrep pinning prepOpt fixedPins) := by
    rw [hioE] at hioEq ⊢; rw [batchOpeningListLen_toL]
    simpa [BatchMultiOpeningList.toL] using hioEq
  have hfpLen : extGlListLen opening.finalPoly = 1 := by rw [hfpEq]; rfl
  have hprepOk : PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV fun boP =>
      mmcsVerifyMultiG G prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
        (dropIndexBits indices
          (opening.commitPhaseCommits.toL.length + logBlowup -
            heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
        boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1 := by
    cases hP : pinPrep pinning prepOpt fixedPins with
    | noPreprocessed => simpa [hP, PrepRows] using hprepM
    | somePreprocessed _ =>
      rw [hP] at hprepM
      obtain ⟨boP, rfl, rfl, hmp, -⟩ := hprepM
      exact ⟨boP, rfl, rfl, hmp⟩
  have hGF1 : pcsFriVerifyGF G fuel postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
      zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 := by
    refine pcsFriVerifyGF_one (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3')
      (prows := prowsV) rfl rfl rfl rfl rfl hlenW hioLen hnR hfpLen hk33 hcolOk hopenOk hbOk
      ?_ ?_ ?_ hioE ?_ ?_ ?_ ?_ rfl ?_ ?_
    · rw [hOO]; exact hqOk
    · rw [hG]; exact hg33
    · rw [hG]; exact hfit1
    · rw [hG, hOO]; exact hmm1
    · rw [hG, hOO]; exact hmm2
    · rw [hG, hOO]; exact hmm3
    · rw [hG, hOO]; exact hprepOk
    · rw [hG, hOO, hArE]; simpa [st0, hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hqlOk
    · rw [hG, hOO, hArE]; simpa [st0, hfpEq, pcsMaxOpen, pcsMaxW, pcsObs] using hvc
  refine ⟨hGF1, fun hle => ?_⟩
  refine ⟨(pcsFriVerifyGF_eq_pureG_of_le hle (by rw [hGF1]; exact Nat.one_ne_zero)).trans hGF1, ?_⟩
  let colRes := sampleExtNGF G fuel st0 kCol
  let openRes := sampleExtNGF G fuel colRes.state kOpen
  let betaRes := pcsBetasGF G fuel openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits
  let qpwRes := pcsCheckWitnessG G (obsOnes (byteListAppend betaRes.state.input
    (extRowOnto opening.finalPoly .nil)) opening.commitPhaseCommits)
    opening.queryPowWitness queryPowBits
  let g := opening.commitPhaseCommits.toL.length + logBlowup
  let qLoop := queryLoop indices bo1.openedValues bo2.openedValues bo3.openedValues prowsV
    (extractStepSibs opening.commitPhaseOpenings)
    (onesList (commitStepListLen opening.commitPhaseOpenings))
    (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil)
      (tensorWeights openRes.vals (pcsMaxOpen logDegrees logBlowup
        (pinPrep pinning prepOpt fixedPins) prepIndices pinning)))
    (buildHeightInfos (collectHeightsDesc logDegrees logBlowup .nil) logBlowup zeta)
    (tensorWeights colRes.vals (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins)))
    (pinStage1 pinning stage1 mainPins) stage2 qOpened (pinPrep pinning prepOpt fixedPins)
    prepIndices logDegrees zeta logBlowup g logBlowup 1 betaRes.vals (.cons fe .nil) pinning z0
  have hcolEq : sampleExtNG G st0 kCol = colRes :=
    sampleExtNGF_eq_pureG_of_le hle (fun h => Nat.one_ne_zero (hcolOk.symm.trans h))
  have hopenEq : sampleExtNG G colRes.state kOpen = openRes :=
    sampleExtNGF_eq_pureG_of_le hle (fun h => Nat.one_ne_zero (hopenOk.symm.trans h))
  have hbetaEq : pcsBetasG G openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses commitPowBits = betaRes :=
    pcsBetasGF_eq_pureG_of_le hle (fun h => Nat.one_ne_zero (hbOk.symm.trans h))
  have hprepLog : PrepRows (pinPrep pinning prepOpt fixedPins) io3' prowsV fun boP =>
      mmcsVerifyMultiG G prepCommit boP.openedValues (heightsPrep logDegrees logBlowup prepIndices)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0) -
            heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
        boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 1 ∧
      ∀ e ∈ (mmcsVerifyMultiGWithLog G prepCommit boP.openedValues
        (heightsPrep logDegrees logBlowup prepIndices)
        (dropIndexBits indices
          (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0) -
            heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
        boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices))).2,
        e ∈ log := by
    cases hP : pinPrep pinning prepOpt fixedPins with
    | noPreprocessed => simpa [hP, PrepRows] using hprepM
    | somePreprocessed _ =>
      rw [hP] at hprepM
      obtain ⟨boP, rfl, rfl, hmp, hmpL⟩ := hprepM
      exact ⟨boP, rfl, rfl, by rw [hG]; exact hmp,
        fun e he => liftLog% hlg (hmpL e (by rw [hG] at he; exact he))⟩
  have hqLoopEq : queryLoop indices bo1.openedValues bo2.openedValues bo3.openedValues prowsV
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc logDegrees logBlowup .nil)
        (tensorWeights openRes.vals (pcsMaxOpen logDegrees logBlowup
          (pinPrep pinning prepOpt fixedPins) prepIndices pinning)))
      (buildHeightInfos (collectHeightsDesc logDegrees logBlowup .nil) logBlowup zeta)
      (tensorWeights colRes.vals (pcsMaxW (pinStage1 pinning stage1 mainPins) stage2 qOpened
        (pinPrep pinning prepOpt fixedPins)))
      (pinStage1 pinning stage1 mainPins) stage2 qOpened (pinPrep pinning prepOpt fixedPins)
      prepIndices logDegrees zeta logBlowup
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (logBlowup + 0))
      (logBlowup + 0) 1 betaRes.vals opening.finalPoly pinning z0 = qLoop := by
    rw [hG, hArE, hfpEq, Nat.add_zero]
  exact pcsFriVerifyGWithLog_mem (boS1 := bo1) (boS2 := bo2) (boQ := bo3) (io3 := io3')
    (prows := prowsV) (colRes := colRes) (openRes := openRes) (betaRes := betaRes)
    (qpwRes := qpwRes) (indices := indices) (qLoop := qLoop)
    hcolEq hopenEq hbetaEq (by rw [hOO]) (by rw [hG])
    hlenW hioLen hnR hfpLen hk33 hcolOk hopenOk hbOk hqOk
    (by rw [hG]; exact hg33) (by rw [hG]; exact hfit1) hioE
    (by rw [hG]; exact hmm1) (by rw [hG]; exact hmm2) (by rw [hG]; exact hmm3)
    hprepLog hqLoopEq hqlOk
    (fun e he => liftLog% hlg (hlogColFn hle e he))
    (fun e he => liftLog% hlg (hlogOpenFn hle e he))
    (fun e he => liftLog% hlg (hlogBetaFn hle e he))
    (fun e he => liftLog% hlg (hlogQpw e (by rw [hOO] at he; exact he)))
    (fun e he => liftLog% hlg (hlogIdx e (by rw [hG] at he; exact he)))
    (fun e he => liftLog% hlg (hlogM1 e (by rw [hG] at he; exact he)))
    (fun e he => liftLog% hlg (hlogM2 e (by rw [hG] at he; exact he)))
    (fun e he => liftLog% hlg (hlogM3 e (by rw [hG] at he; exact he)))
    (fun e he => liftLog% hlg (hlogVc e (by rw [hG] at he; exact he)))

/-- **Strict `fuel = 64` specialization of `pcs_fri_verify_refinesGF`:** targets
`CompressWrapPureG.pcsFriVerifyG G` and guarantees every query of
`CallsLogBase.pcsFriVerifyGWithLog G` is logged in `log`. -/
theorem pcs_fri_verify_refinesG {G : ByteOracleFn}
    {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta z0 : ExtGl}
    {numCircuits logBlowup numQueries commitPowBits queryPowBits pinning : Nat}
    {mainPins fixedPins : ExtGlListList}
    {vin vs1 vs2 vq vpo vop vs1c vs2c vqc vpc vpi vld vmp vfp r : SourceValue F}
    {h h' : Heap F} {cs : List (Call F)} {log : List V6Entry}
    (C : PcsFriCalleesG G 64 cs log)
    (hin : RepBytes h postZetaInput vin) (hs1 : RepRound h stage1 vs1)
    (hs2 : RepRound h stage2 vs2) (hq : RepRound h qOpened vq) (hpo : RepPrep h prepOpt vpo)
    (hop : RepFriProof h opening vop) (hs1c : RepMerkleCap h s1c vs1c)
    (hs2c : RepMerkleCap h s2c vs2c) (hqc : RepMerkleCap h qc vqc)
    (hpc : RepMerkleCap h prepCommit vpc) (hpi : RepOptIdxList h prepIndices vpi)
    (hld : RepU8List h logDegrees vld) (hzeta : ExtOk zeta) (hz0 : ExtOk z0)
    (hmp : RepExtListList h mainPins vmp) (hfp : RepExtListList h fixedPins vfp)
    (hnc : numCircuits = natListLen logDegrees) (hnc28 : numCircuits < 2 ^ 28)
    (hlb : logBlowup < 2 ^ 32) (hnq : Canon numQueries)
    (hcb : commitPowBits ≤ 32) (hqb : queryPowBits ≤ 32) (hpin : Canon pinning)
    (wf : PcsWf (pinStage1 pinning stage1 mainPins) stage2 qOpened
      (pinPrep pinning prepOpt fixedPins) opening logDegrees)
    (hobs : byteListLen (byteListAppend postZetaInput (pcsObs (pinStage1 pinning stage1 mainPins)
      stage2 qOpened (pinPrep pinning prepOpt fixedPins))) < 2 ^ 60)
    (hb : FieldArgsBounded cs callBound)
    (ob : ObsFnV6 W G "Pcs::pcs_fri_verify"
      [vin, vs1, vs2, vq, vpo, vop, vs1c, vs2c, vqc, vpc, vpi, vld, extV zeta, natV numCircuits,
        natV logBlowup, natV numQueries, natV commitPowBits, natV queryPowBits, natV pinning,
        extV z0, vmp, vfp] h r h' cs log) :
    Heap.Extends h h' ∧ (pinning = 0 ∨ pinning = 1) ∧
      (pinning = 1 → PinsFit stage1 prepOpt mainPins fixedPins) ∧
      (r = .field 1 →
        pcsFriVerifyG G postZetaInput (pinStage1 pinning stage1 mainPins) stage2 qOpened
          (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices logDegrees
          zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0 = 1 ∧
        ∀ e ∈ (pcsFriVerifyGWithLog G postZetaInput (pinStage1 pinning stage1 mainPins) stage2
          qOpened (pinPrep pinning prepOpt fixedPins) opening s1c s2c qc prepCommit prepIndices
          logDegrees zeta logBlowup 0 1 numQueries commitPowBits queryPowBits pinning z0).2,
          e ∈ log) := by
  obtain ⟨ext, h01, hfit, hok⟩ := pcs_fri_verify_refinesGF C hin hs1 hs2 hq hpo hop hs1c hs2c hqc
    hpc hpi hld hzeta hz0 hmp hfp hnc hnc28 hlb hnq hcb hqb hpin wf hobs hb ob
  exact ⟨ext, h01, hfit, fun hr1 => (hok hr1).2 (Nat.le_refl 64)⟩

/-- info: 'RefineG.PcsFri.pcs_fri_verify_refinesGF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_fri_verify_refinesGF

/-- info: 'RefineG.PcsFri.pcs_fri_verify_refinesG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcs_fri_verify_refinesG

end RefineG.PcsFri
