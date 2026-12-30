import IxCCAiur.Compression.Refine.Aggr.FixedBindingPrim
import IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution

/-! # Unified functional specification and refinement for fixed-key aggregation shapes

Completes the claim-preimage refinement of `MultiStark::ix_aggr` across all 19 shapes
(`0..18`) against `AggregatePure` and `AggregateSpec`:

* Shapes `0–1` (`aggr_wrap`): single child (`FixedParent.Child`).
* Shapes `2–5` (`aggr_pair`): full flat-pair fold (`PairFlatRel`), including axiom merge,
  all six canonical/optional trees, disjointness, disjoint union, and assumption difference,
  yielding `Aggr.JoinRel`.
* Shapes `6–9` (`aggr_pair_structural`): full structural Merkle pair fold
  (`PairStructuralRel`), including axiom merge, distinct child roots, `aggrNodeHash` output
  root, optional assumption trees, and `aggrAssertStructuralDifference`.
* Shapes `10–12` (range shapes): reused directly from `FixedRangeExecution.Result`.
* Shapes `13–14` (`aggr_discharge_binding`): `DischargeBindingRel` (`validator 4 → 3`).
* Shape `15` (`aggr_cross_binding`): `CrossBindingRel` (13-role literal class,
  `validator ∈ {3, 5} → 5`, axiom merge, distinct roots, unconditional claims).
* Shape `16` (`aggr_catalog_join`): `CatalogJoinRel` (sorted union of unconditional
  `CheckEnv` validator `3`/`5` and `Catalog` claims).
* Shape `17` (`aggr_dynamic_link`): `DynamicLinkSpec` (external key decoding,
  `ReadSystemAdmissible`, `Shape17SecurityEnvelopeOk`, `DynamicLinkStatement` decode,
  claim-limb equality, codec arity, and optional slot-1 `BridgeCertSpec`).
* Shape `18` (`aggr_discharge_eval`): `DischargeEvalSpec` (Mode 2 `@Eq` check record and
  Mode 3a linked-circuit discharge, with exact transition and isolation guarantees for
  validators `10` and `11` and refusal of standard validators `{3, 4, 5}`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 80000000

namespace Refine.Aggr.FixedShapesSpec

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPure AggregatePure WireBridge
open MultiStarkSource.Aggregate (W)
open MultiStarkSource.Aggregate.Leaf (Stream)
open MultiStarkSource.Aggregate.Sample (stream_mono)
open MultiStarkSource.Transfer
open Refine.Aggregation
open Refine.Lenient (SampleBound)
open Refine.Aggr (WordsCanon wordsV_inj keyDigest_canon addrWords_canon)
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Aggr.FixedDispatch (lookup_of_match)
open Refine.Aggr.FixedParent (Child tag)
open Refine.Aggr.FixedBindingPrim
  (load_preimage_obs load_canonical_tree_obs load_optional_tree_obs assert_axioms_merge_obs
   assert_structural_difference_refines' aggrParseCheckEnv_validator_mem
   aggrParseCheckEnv_refuses_10_11 evalAssumedBindingBit evalDischargeValidatorStep
   eval_discharge_validator_step eval_discharge_validator_10 eval_discharge_validator_11
   DischargeBindingRel CrossBindingRel CatalogJoinRel BridgeCertRel DynamicLinkExtRel
   DischargeEvalMode2 DischargeEvalMode3a DischargeEvalRel
   discharge_binding cross_binding catalog_join dynamic_link discharge_eval)
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open private reachable from IxCCAiur.Compression.Refine.StarkVerifier.FixedSource

set_option hygiene false in
local macro "trace_part" : tactic => `(tactic| (
  intro x hx
  rw [trace]
  repeat first
    | exact hx
    | apply List.mem_cons_of_mem
    | exact List.mem_append_left _ hx
    | apply List.mem_append_right))

/-! ## Section 1: Shared-helper check for the pair controllers -/

/-- Direct callees transferred from `s.world` to `W` for `aggr_pair` and `aggr_pair_structural`. -/
def pairHelpers : List String :=
  ["StarkIO::read_byte_stream", "Blake3::hash", "Blake3::pack_digest", "Bytes::address_eq",
   "Aggregation::aggr_load_preimage", "Aggregation::aggr_parse_check_env",
   "Aggregation::aggr_assert_same_context_base", "Aggregation::aggr_assert_axioms_merge",
   "Aggregation::aggr_load_canonical_tree", "Aggregation::aggr_load_optional_tree",
   "Aggregation::aggr_assert_disjoint", "Aggregation::aggr_assert_disjoint_union",
   "Aggregation::aggr_assert_difference", "Aggregation::aggr_node_hash",
   "Aggregation::aggr_assert_structural_difference"]

/-- Decidable source check combining range execution, binding primitives, and pair helpers. -/
def check (s : Source F) : Bool :=
  FixedRangeExecution.check s &&
  FixedBindingPrim.check s &&
  sharedCalls s MultiStarkSource.Aggregate.source (pairHelpers ++ reachable pairHelpers)

private theorem movePair {s : Source F} {name : String} {args : List (SourceValue F)}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (ok : sharedCalls s MultiStarkSource.Aggregate.source (pairHelpers ++ reachable pairHelpers) = true)
    (ob : ObsFn s.world name args h r t cs) (mem : name ∈ pairHelpers) :
    ObsFn W name args h r t cs :=
  obs_of_sharedCalls ok (List.mem_append_left _ mem) ob

/-! ## Section 2: Full pair-shape relations (Shapes 2–5 and 6–9) -/

/-- Full pure preimage relation for Shapes 2–5 (`Aggregation::aggr_pair`). -/
def PairFlatRel (l r o : List UInt8) : Prop :=
  let pL := aggrParseCheckEnv (ofBytes l)
  let pR := aggrParseCheckEnv (ofBytes r)
  let pO := aggrParseCheckEnv (ofBytes o)
  pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
  aggrAssertSameContextBase pL.ctx pR.ctx = 1 ∧
  aggrAssertSameContextBase pL.ctx pO.ctx = 1 ∧
  (∃ tl tr to_ : List UInt8,
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) ∧
  ∃ (tLS tRS tLA tRA tOS tOA : List UInt8) (SL SR AL AR SO AO : DigestBytesList),
    aggrCheckCanonicalTree pL.root (ofBytes tLS) = ⟨1, SL, .nil⟩ ∧
    aggrCheckCanonicalTree pR.root (ofBytes tRS) = ⟨1, SR, .nil⟩ ∧
    aggrCheckOptionalTree pL.assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
    aggrCheckOptionalTree pR.assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
    aggrCheckCanonicalTree pO.root (ofBytes tOS) = ⟨1, SO, .nil⟩ ∧
    aggrCheckOptionalTree pO.assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
    aggrAssertDisjoint SL AL = 1 ∧ aggrAssertDisjoint SR AR = 1 ∧
    aggrAssertDisjointUnion SL SR SO = 1 ∧ aggrAssertDifference AL AR SL AO = 1

/-- Two-child observation bundled with `PairFlatRel`. -/
def PairFlat (s : Source F) (lk rk dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (keyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (keyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (keyDigest o) ∧ PairFlatRel l r o

/-- Full pure preimage relation for Shapes 6–9 (`Aggregation::aggr_pair_structural`). -/
def PairStructuralRel (l r o : List UInt8) : Prop :=
  let pL := aggrParseCheckEnv (ofBytes l)
  let pR := aggrParseCheckEnv (ofBytes r)
  let pO := aggrParseCheckEnv (ofBytes o)
  pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
  aggrAssertSameContextBase pL.ctx pR.ctx = 1 ∧
  aggrAssertSameContextBase pL.ctx pO.ctx = 1 ∧
  (∃ tl tr to_ : List UInt8,
    aggrAssertAxiomsMerge pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) ∧
  pL.root ≠ pR.root ∧ pO.root = aggrNodeHash pL.root pR.root ∧
  ∃ (tLA tRA tOA : List UInt8) (AL AR AO : DigestBytesList) (paths : PathTable),
    aggrCheckOptionalTree pL.assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
    aggrCheckOptionalTree pR.assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
    aggrCheckOptionalTree pO.assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
    aggrAssertStructuralDifference AL AR pL.root pR.root AO paths = 1

/-- Two-child observation bundled with `PairStructuralRel`. -/
def PairStructural (s : Source F) (lk rk dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (keyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (keyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (keyDigest o) ∧ PairStructuralRel l r o

private theorem repCtx_mono {h h' : Heap F} {c : CheckEnvCtx} {v : SourceValue F}
    (ext : Heap.Extends h h') (hc : RepCtx h c v) : RepCtx h' c v := by
  obtain ⟨sp, bn, ax, rfl, hsp, hbn, hax, hv⟩ := hc
  exact ⟨sp, bn, ax, rfl, hsp.mono ext, hbn.mono ext, hax.mono ext, hv⟩

/-- Full refinement of `Aggregation::aggr_pair` (Shapes 2–5). -/
theorem pair_flat {s : Source F} {lk rk dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)}
    (pairOk : FixedPair.check s = true)
    (sharedOk : sharedCalls s MultiStarkSource.Aggregate.source
      (pairHelpers ++ reachable pairHelpers) = true)
    (ob : ObsFn s.world "Aggregation::aggr_pair" [lk, rk, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    PairFlat s lk rk dv da vi ai ad od h cs := by
  simp only [FixedPair.check, Bool.and_eq_true] at pairOk
  cases FixedPair.Paths.«Aggregation::aggr_pair».obs (lookup_of_match pairOk.1.1.2) ob
  rename_i dispatchL dispatchR loadL parseL loadR parseR _ _ readO hash pack outEq
    parseO compareR compareO hax tLS tRS tLA tRA tOS tOA disjL disjR dunion diff _ _ trace
  obtain ⟨-, l, -, sL, dL, -⟩ := load_preimage_obs (movePair sharedOk loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePL, okL, cvL, rvL, avL, htvL, hctxL, hrtL, hasmL⟩ :=
    parse_check_env_refines sL (movePair sharedOk parseL (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvL
  obtain ⟨hcvL_eq, rfl, rfl⟩ := htvL
  rw [← hcvL_eq] at hctxL
  have hctxL_c := hctxL
  obtain ⟨_, _, oaL, hcvL', -, -, hoaL, -⟩ := hctxL_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvL'
  obtain ⟨-, -, rfl, -⟩ := hcvL'
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (movePair sharedOk loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, cvR, rvR, avR, htvR, hctxR, hrtR, hasmR⟩ :=
    parse_check_env_refines sR (movePair sharedOk parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨hcvR_eq, rfl, rfl⟩ := htvR
  rw [← hcvR_eq] at hctxR
  have hctxR_c := hctxR
  obtain ⟨_, _, oaR, hcvR', -, -, hoaR, -⟩ := hctxR_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvR'
  obtain ⟨-, -, rfl, -⟩ := hcvR'
  obtain ⟨eRO1, o, olen, sO0⟩ := Refine.Outer.read_byte_stream_bounded
    (movePair sharedOk readO (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eRO2, digO⟩ := pack_hash_spec sO0 (lt_of_le_of_lt olen (by decide))
    (movePair sharedOk hash (by decide +kernel)).erase
    (movePair sharedOk pack (by decide +kernel)).erase
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines (stream_mono eRO2 sO0) (movePair sharedOk parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨hcvO_eq, rfl, rfl⟩ := htvO
  rw [← hcvO_eq] at hctxO
  have hctxO_c := hctxO
  obtain ⟨_, _, oaO, hcvO', -, -, hoaO, -⟩ := hctxO_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvO'
  obtain ⟨-, -, rfl, -⟩ := hcvO'
  have eLtoR := eLR.trans ePR
  have eRtoO := eRO1.trans (eRO2.trans ePO)
  have eLtoO := eLtoR.trans eRtoO
  obtain ⟨hBaseR, rfl⟩ := assert_same_context_base_refines (repCtx_mono eLtoO hctxL) (repCtx_mono eRtoO hctxR)
    (movePair sharedOk compareR (by decide +kernel))
  obtain ⟨hBaseO, rfl⟩ := assert_same_context_base_refines (repCtx_mono eLtoO hctxL) hctxO
    (movePair sharedOk compareO (by decide +kernel))
  obtain ⟨eAx, tl, tr, to_, haxOk⟩ := assert_axioms_merge_obs
    (hoaL.mono eLtoO) (hoaR.mono eRtoO) hoaO (movePair sharedOk hax (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨e1, tbLS, SL, hLS, rLS⟩ := load_canonical_tree_obs (hrtL.mono (eLtoO.trans eAx))
    (movePair sharedOk tLS (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e2, tbRS, SR, hRS, rRS⟩ := load_canonical_tree_obs
    (hrtR.mono (eRtoO.trans (eAx.trans e1)))
    (movePair sharedOk tRS (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e3, tbLA, AL, hLA, rLA⟩ := load_optional_tree_obs
    (hasmL.mono (eLtoO.trans (eAx.trans (e1.trans e2))))
    (movePair sharedOk tLA (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e4, tbRA, AR, hRA, rRA⟩ := load_optional_tree_obs
    (hasmR.mono (eRtoO.trans (eAx.trans (e1.trans (e2.trans e3)))))
    (movePair sharedOk tRA (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e5, tbOS, SO, hOS, rOS⟩ := load_canonical_tree_obs
    (hrtO.mono (eAx.trans (e1.trans (e2.trans (e3.trans e4)))))
    (movePair sharedOk tOS (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e6, tbOA, AO, hOA, rOA⟩ := load_optional_tree_obs
    (hasmO.mono (eAx.trans (e1.trans (e2.trans (e3.trans (e4.trans e5))))))
    (movePair sharedOk tOA (by decide +kernel)) (bound.mono (by trace_part))
  have rLS' := repAL_mono (e2.trans (e3.trans (e4.trans (e5.trans e6)))) rLS
  have rRS' := repAL_mono (e3.trans (e4.trans (e5.trans e6))) rRS
  have rLA' := repAL_mono (e4.trans (e5.trans e6)) rLA
  have rRA' := repAL_mono (e5.trans e6) rRA
  have rOS' := repAL_mono e6 rOS
  obtain ⟨hdL, rfl⟩ := assert_disjoint_refines' rLS' rLA'
    (movePair sharedOk disjL (by decide +kernel))
  obtain ⟨hdR, rfl⟩ := assert_disjoint_refines' rRS' rRA'
    (movePair sharedOk disjR (by decide +kernel))
  obtain ⟨hdu, rfl⟩ := assert_disjoint_union_refines' rLS' rRS' rOS'
    (movePair sharedOk dunion (by decide +kernel))
  obtain ⟨hdf, rfl⟩ := assert_difference_refines' rLA' rRA' rLS' rOA
    (movePair sharedOk diff (by decide +kernel))
  rw [dL] at dispatchL; rw [dR] at dispatchR
  exact ⟨l, rb, o, _, _, _, _, dispatchL, dispatchR, by trace_part, by trace_part,
    outEq.symm.trans digO, okL, okR, okO, hBaseR, hBaseO, ⟨tl, tr, to_, haxOk⟩,
    tbLS, tbRS, tbLA, tbRA, tbOS, tbOA, ofL SL, ofL SR, ofL AL, ofL AR, ofL SO, ofL AO,
    hLS, hRS, hLA, hRA, hOS, hOA, hdL, hdR, hdu, hdf⟩

/-- Full refinement of `Aggregation::aggr_pair_structural` (Shapes 6–9). -/
theorem pair_structural {s : Source F} {lk rk dv da vi ai ad od r : SourceValue F}
    {h t : Heap F} {cs : List (Call F)}
    (pairOk : FixedPair.check s = true)
    (sharedOk : sharedCalls s MultiStarkSource.Aggregate.source
      (pairHelpers ++ reachable pairHelpers) = true)
    (ob : ObsFn s.world "Aggregation::aggr_pair_structural"
      [lk, rk, dv, da, vi, ai, ad, od] h r t cs)
    (bound : FieldArgsBounded cs callBound) :
    PairStructural s lk rk dv da vi ai ad od h cs := by
  simp only [FixedPair.check, Bool.and_eq_true] at pairOk
  cases FixedPair.Paths.«Aggregation::aggr_pair_structural».obs (lookup_of_match pairOk.1.2) ob
  rename_i dispatchL dispatchR loadL parseL loadR parseR _ _ readO hash pack outEq
    parseO compareR compareO hax eqRt eqRt0 hnh eqORt eqORt1 tLA tRA tOA sdiff _ _ trace
  obtain ⟨-, l, -, sL, dL, -⟩ := load_preimage_obs (movePair sharedOk loadL (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePL, okL, cvL, rvL, avL, htvL, hctxL, hrtL, hasmL⟩ :=
    parse_check_env_refines sL (movePair sharedOk parseL (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvL
  obtain ⟨hcvL_eq, rfl, rfl⟩ := htvL
  rw [← hcvL_eq] at hctxL
  have hctxL_c := hctxL
  obtain ⟨_, _, oaL, hcvL', -, -, hoaL, -⟩ := hctxL_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvL'
  obtain ⟨-, -, rfl, -⟩ := hcvL'
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (movePair sharedOk loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, cvR, rvR, avR, htvR, hctxR, hrtR, hasmR⟩ :=
    parse_check_env_refines sR (movePair sharedOk parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨hcvR_eq, rfl, rfl⟩ := htvR
  rw [← hcvR_eq] at hctxR
  have hctxR_c := hctxR
  obtain ⟨_, _, oaR, hcvR', -, -, hoaR, -⟩ := hctxR_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvR'
  obtain ⟨-, -, rfl, -⟩ := hcvR'
  obtain ⟨eRO1, o, olen, sO0⟩ := Refine.Outer.read_byte_stream_bounded
    (movePair sharedOk readO (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eRO2, digO⟩ := pack_hash_spec sO0 (lt_of_le_of_lt olen (by decide))
    (movePair sharedOk hash (by decide +kernel)).erase
    (movePair sharedOk pack (by decide +kernel)).erase
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines (stream_mono eRO2 sO0) (movePair sharedOk parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨hcvO_eq, rfl, rfl⟩ := htvO
  rw [← hcvO_eq] at hctxO
  have hctxO_c := hctxO
  obtain ⟨_, _, oaO, hcvO', -, -, hoaO, -⟩ := hctxO_c
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at hcvO'
  obtain ⟨-, -, rfl, -⟩ := hcvO'
  have eLtoR := eLR.trans ePR
  have eRtoO := eRO1.trans (eRO2.trans ePO)
  have eLtoO := eLtoR.trans eRtoO
  obtain ⟨hBaseR, rfl⟩ := assert_same_context_base_refines (repCtx_mono eLtoO hctxL) (repCtx_mono eRtoO hctxR)
    (movePair sharedOk compareR (by decide +kernel))
  obtain ⟨hBaseO, rfl⟩ := assert_same_context_base_refines (repCtx_mono eLtoO hctxL) hctxO
    (movePair sharedOk compareO (by decide +kernel))
  obtain ⟨eAx, tl, tr, to_, haxOk⟩ := assert_axioms_merge_obs
    (hoaL.mono eLtoO) (hoaR.mono eRtoO) hoaO (movePair sharedOk hax (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨hrtV, rfl⟩ := address_eq_refines (hrtL.mono (eLtoO.trans eAx))
    (hrtR.mono (eRtoO.trans eAx)) (movePair sharedOk eqRt (by decide +kernel))
  have hrtNe : (aggrParseCheckEnv (ofBytes l)).root ≠ (aggrParseCheckEnv (ofBytes rb)).root := by
    intro heq; simp [heq, Refine.Aggregation.digestBytesEq_eq, eqRt0] at hrtV
  obtain ⟨eNh, hnode⟩ := node_hash_refines (hrtL.mono (eLtoO.trans eAx))
    (hrtR.mono (eRtoO.trans eAx)) (movePair sharedOk hnh (by decide +kernel))
  obtain ⟨hrtOV, rfl⟩ := address_eq_refines (hrtO.mono (eAx.trans eNh)) hnode
    (movePair sharedOk eqORt (by decide +kernel))
  have hrtOEq : (aggrParseCheckEnv (ofBytes o)).root =
      aggrNodeHash (aggrParseCheckEnv (ofBytes l)).root (aggrParseCheckEnv (ofBytes rb)).root := by
    have h1 := eq_one_of_natV (digestBytesEq_01 _ _) (hrtOV.symm.trans eqORt1)
    exact (CompressWrapSpec.digestBytesEq_eq_one_iff _ _).mp h1
  obtain ⟨e1, tbLA, AL, hLA, rLA⟩ := load_optional_tree_obs
    (hasmL.mono (eLtoO.trans (eAx.trans eNh)))
    (movePair sharedOk tLA (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e2, tbRA, AR, hRA, rRA⟩ := load_optional_tree_obs
    (hasmR.mono (eRtoO.trans (eAx.trans (eNh.trans e1))))
    (movePair sharedOk tRA (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨e3, tbOA, AO, hOA, rOA⟩ := load_optional_tree_obs
    (hasmO.mono (eAx.trans (eNh.trans (e1.trans e2))))
    (movePair sharedOk tOA (by decide +kernel)) (bound.mono (by trace_part))
  have hsLA : AggregateSpec.StrictSorted (ofL AL) := by
    have hs := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tbLA) (by rw [hLA])
    simpa [hLA] using hs.2.1
  have hsRA : AggregateSpec.StrictSorted (ofL AR) := by
    have hs := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tbRA) (by rw [hRA])
    simpa [hRA] using hs.2.1
  obtain ⟨-, paths, hsd⟩ := assert_structural_difference_refines' hsLA hsRA
    (repAL_mono (e2.trans e3) rLA) (repAL_mono e3 rRA)
    (hrtL.mono (eLtoO.trans (eAx.trans (eNh.trans (e1.trans (e2.trans e3))))))
    (hrtR.mono (eRtoO.trans (eAx.trans (eNh.trans (e1.trans (e2.trans e3))))))
    rOA (movePair sharedOk sdiff (by decide +kernel)) (bound.mono (by trace_part))
  rw [dL] at dispatchL; rw [dR] at dispatchR
  exact ⟨l, rb, o, _, _, _, _, dispatchL, dispatchR, by trace_part, by trace_part,
    outEq.symm.trans digO, okL, okR, okO, hBaseR, hBaseO, ⟨tl, tr, to_, haxOk⟩,
    hrtNe, hrtOEq, tbLA, tbRA, tbOA, ofL AL, ofL AR, ofL AO, paths, hLA, hRA, hOA, hsd⟩

/-! ## Section 3: Heap-free child-upgraded shape specifications (`0..18`) -/

/-- Two verified `FixedParent.Child` preimages linked to an output preimage by `Rel`. -/
def TwoChildSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words)
    (left right : Bool) (Rel : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∃ l r o : List UInt8, od = keyDigest o ∧
    Child kb ap ad left (keyDigest l) ∧ Child kb ap ad right (keyDigest r) ∧ Rel l r o

/-- Child-upgraded specification for a Shape 17 bridge certificate. -/
def BridgeCertSpec (kb : ByteArray) (ap : AllowedParams) (ad : Digest32Words)
    (spec binding certConst : DigestBytes) : Prop :=
  ∃ (kind : Bool) (l : List UInt8),
    Child kb ap ad kind (keyDigest l) ∧ BridgeCertRel spec binding certConst l

/-- Child-upgraded specification for Shapes 2–5 (`aggr_pair`). -/
def PairFlatSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  TwoChildSpec kb ap ad od left right PairFlatRel

/-- Child-upgraded specification for Shapes 6–9 (`aggr_pair_structural`). -/
def PairStructuralSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  TwoChildSpec kb ap ad od left right PairStructuralRel

/-- Child-upgraded specification for Shapes 13–14 (`aggr_discharge_binding`). -/
def DischargeBindingSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words)
    (left : Bool) : Prop :=
  TwoChildSpec kb ap ad od left false DischargeBindingRel

/-- Child-upgraded specification for Shape 15 (`aggr_cross_binding`). -/
def CrossBindingSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words) : Prop :=
  TwoChildSpec kb ap ad od true true CrossBindingRel

/-- Child-upgraded specification for Shape 16 (`aggr_catalog_join`). -/
def CatalogJoinSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words) : Prop :=
  TwoChildSpec kb ap ad od true true CatalogJoinRel

/-- Child-upgraded specification for Shape 17 (`aggr_dynamic_link`). -/
def DynamicLinkSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words) : Prop :=
  ∃ (o : List UInt8) (vkBytes claimBytes : ByteArray),
    od = keyDigest o ∧ DynamicLinkExtRel vkBytes claimBytes o ∧
    let pDL := aggrParseDynamicLink (ofBytes o)
    match pDL.bridge with
    | .noBridge => True
    | .someBridge spec binding _ codec certConst =>
      aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
      BridgeCertSpec kb ap ad spec binding certConst

/-- Child-upgraded specification for Shape 18 (`aggr_discharge_eval`). -/
def DischargeEvalSpec (kb : ByteArray) (ap : AllowedParams) (ad od : Digest32Words) : Prop :=
  ∃ lk rk : Bool, TwoChildSpec kb ap ad od lk rk (DischargeEvalRel rk)

/-- Complete per-shape semantic specification for all 19 shapes `0..18` of `MultiStark::ix_aggr`. -/
def ShapeSpec (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams)
    (ad od : Digest32Words) : Nat → Prop
  | 0 => Child kb ap ad false od
  | 1 => Child kb ap ad true od
  | 2 => PairFlatSpec kb ap ad od false false
  | 3 => PairFlatSpec kb ap ad od false true
  | 4 => PairFlatSpec kb ap ad od true false
  | 5 => PairFlatSpec kb ap ad od true true
  | 6 => PairStructuralSpec kb ap ad od false false
  | 7 => PairStructuralSpec kb ap ad od false true
  | 8 => PairStructuralSpec kb ap ad od true false
  | 9 => PairStructuralSpec kb ap ad od true true
  | 10 => FixedRangeExecution.Result kb tbl ap ad od 10
  | 11 => FixedRangeExecution.Result kb tbl ap ad od 11
  | 12 => FixedRangeExecution.Result kb tbl ap ad od 12
  | 13 => DischargeBindingSpec kb ap ad od false
  | 14 => DischargeBindingSpec kb ap ad od true
  | 15 => CrossBindingSpec kb ap ad od
  | 16 => CatalogJoinSpec kb ap ad od
  | 17 => DynamicLinkSpec kb ap ad od
  | 18 => DischargeEvalSpec kb ap ad od
  | _ => False

/-- Strengthened `Observed` extending `FixedRangeExecution.Observed` with `ShapeSpec`. -/
def Observed (s : Source F) (kb : ByteArray) (tbl : FlatIxvmTables) (ad od : Digest32Words)
    (r : SourceValue F) (t : Heap F) (cs : List (Call F)) : Prop :=
  ∃ blob : List UInt8, blob.length = 80 ∧ ad = keyDigest blob ∧
    Canon (indexAt blob 32) ∧ Canon (indexAt blob 72) ∧
    ∃ (shape : Nat) (m : Heap F) (calls : List (Call F)), shape < 19 ∧ calls ⊆ cs ∧
      (⟨FixedEntry.name shape, FixedEntry.args shape blob (wordsV od), m⟩ : Call F) ∈ cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape blob (wordsV od)) m r t calls ∧
      FixedRangeExecution.Observed s kb tbl ad od r t cs ∧
      ShapeSpec kb tbl (params blob) ad od shape

/-- `Observed` directly implies `FixedRangeExecution.Observed`. -/
theorem observed_implies_rangeExecution {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F} {cs : List (Call F)}
    (ho : Observed s kb tbl ad od r t cs) :
    FixedRangeExecution.Observed s kb tbl ad od r t cs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hre, _⟩ := ho
  exact hre

private theorem fixedSource_of_programChecks {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    (checks : FixedVerifier.programChecks s kb tbl = true) :
    Refine.StarkVerifier.FixedSource.check s = true := by
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks,
    FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, shared⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := checks
  exact shared

private theorem upgrade_two {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {cs trace : List (Call F)}
    {lk rk : Bool} {u : Heap F} {Rel : List UInt8 → List UInt8 → List UInt8 → Prop}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (dv : WordsCanon ap.ixvmVkDigest) (da : WordsCanon ap.selfVkDigest)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs)
    (sub : trace ⊆ cs)
    (htwo : ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [tag lk, .field 0, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest,
         natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] u (wordsV (keyDigest l)) m cl ∧
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [tag rk, .field 1, wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest,
         natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] m (wordsV (keyDigest r)) n cr ∧
      cl ⊆ trace ∧ cr ⊆ trace ∧ wordsV od = wordsV (keyDigest o) ∧ Rel l r o) :
    TwoChildSpec kb ap ad od lk rk Rel := by
  obtain ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo, hrel⟩ := htwo
  obtain ⟨dl, el, clc, chl⟩ := FixedParent.child checks valid table klen dv da vi ai auth lk hl
    (bound.mono (List.Subset.trans il sub)) (samples.mono fun _ hx => sub (il hx))
  obtain ⟨dr, er, crc, chr⟩ := FixedParent.child checks valid table klen dv da vi ai auth rk hr
    (bound.mono (List.Subset.trans ir sub)) (samples.mono fun _ hx => sub (ir hx))
  rw [← wordsV_inj (keyDigest_canon l) clc el] at chl
  rw [← wordsV_inj (keyDigest_canon r) crc er] at chr
  exact ⟨l, r, o, wordsV_inj output (keyDigest_canon o) eo, chl, chr, hrel⟩

/-! ## Section 4: Top-level extraction across all 19 shapes -/

/-- Extract the full 19-shape `Observed` specification from a `FixedParent.Execution` and
a 64-step sampling bound. -/
theorem extract {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (code : check s = true)
    (run : FixedParent.Execution s kb tbl ad od h r t cs)
    (samples : SampleBound 64 cs) :
    Observed s kb tbl ad od r t cs := by
  obtain ⟨c1, pairShared⟩ := Bool.and_eq_true_iff.mp code
  obtain ⟨rangeOk, bindOk⟩ := Bool.and_eq_true_iff.mp c1
  have hre := FixedRangeExecution.extract rangeOk run samples
  have hre_c := hre
  obtain ⟨blob, hlen, had, hvi, hai, shape, m, calls, hlt, hsub, hmem, hobs, hwhole, hrange, _⟩ := hre_c
  have pairOk : FixedPair.check s = true := by
    simp only [FixedRangeExecution.check, FixedParent.check, Bool.and_eq_true] at rangeOk
    exact rangeOk.1.1.1.1.2
  refine ⟨blob, hlen, had, hvi, hai, shape, m, calls, hlt, hsub, hmem, hobs, hre, ?_⟩
  subst had
  have args := run.args.mono hsub
  have draws : SampleBound 64 calls := samples.mono fun _ hx => hsub hx
  have up := fun (lk rk : Bool) {u : Heap F} {Rel : List UInt8 → List UInt8 → List UInt8 → Prop} =>
    upgrade_two (ap := params blob) (lk := lk) (rk := rk) (u := u) (Rel := Rel)
      run.checks run.valid run.table run.klen (addrWords_canon _) (addrWords_canon _)
      hvi hai run.auth run.output run.args samples hsub
  interval_cases shape
  · exact hwhole (by decide)
  · exact hwhole (by decide)
  · exact up false false (pair_flat pairOk pairShared hobs args)
  · exact up false true (pair_flat pairOk pairShared hobs args)
  · exact up true false (pair_flat pairOk pairShared hobs args)
  · exact up true true (pair_flat pairOk pairShared hobs args)
  · exact up false false (pair_structural pairOk pairShared hobs args)
  · exact up false true (pair_structural pairOk pairShared hobs args)
  · exact up true false (pair_structural pairOk pairShared hobs args)
  · exact up true true (pair_structural pairOk pairShared hobs args)
  · exact hrange (by decide) (by decide)
  · exact hrange (by decide) (by decide)
  · exact hrange (by decide) (by decide)
  · exact up false false (discharge_binding bindOk hobs args)
  · exact up true false (discharge_binding bindOk hobs args)
  · exact up true true (cross_binding bindOk hobs args)
  · exact up true true (catalog_join bindOk hobs args)
  · obtain ⟨o, vkB, cb, eo, hext, hbr⟩ :=
      dynamic_link bindOk (fixedSource_of_programChecks run.checks) hobs args draws
    refine ⟨o, vkB, cb, wordsV_inj run.output (keyDigest_canon o) eo, hext, ?_⟩
    dsimp only at hbr ⊢
    generalize (aggrParseDynamicLink (ofBytes o)).bridge = br at hbr ⊢
    cases br with
    | noBridge => trivial
    | someBridge _ _ _ _ _ =>
      obtain ⟨har, k, l, _, _, bcalls, child, hbsub, hbrel⟩ := hbr
      obtain ⟨dl, el, clc, chl⟩ := FixedParent.child (ap := params blob)
        run.checks run.valid run.table run.klen (addrWords_canon _) (addrWords_canon _)
        hvi hai run.auth k child
        (run.args.mono (List.Subset.trans hbsub hsub)) (samples.mono fun _ hx => hsub (hbsub hx))
      rw [← wordsV_inj (keyDigest_canon l) clc el] at chl
      exact ⟨har, k, l, chl, hbrel⟩
  · obtain ⟨lk, rk, l, rb, o, _, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩ :=
      discharge_eval bindOk hobs args
    exact ⟨lk, rk, up lk rk ⟨l, rb, o, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩⟩

/-- Replay-checked wrapper around `extract`. -/
theorem of_replay {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (code : check s = true)
    (run : FixedParent.Execution s kb tbl ad od h r t cs)
    (samples : FixedSamples.check cs = true) :
    Observed s kb tbl ad od r t cs :=
  extract code run (FixedSamples.bound samples)

/-- Failure probability bound matching `FixedRangeExecution.covered_miss_le`. -/
theorem covered_miss_le {α : Type} {c : OracleComp ByteAns α} {Q : Nat}
    (hc : c.QueryBound Q) :
    prob (fun _ l => ∃ s kb tbl ad od h r t cs, check s = true ∧
      FixedParent.Execution s kb tbl ad od h r t cs ∧
      FixedSamples.Covered l cs ∧ ¬ Observed s kb tbl ad od r t cs) c [] ≤
      (Q : ℝ) ^ 2 / 2 ^ 257 := by
  refine le_trans (prob_mono_of_outcome ?_) (FixedSamples.covered_failure_le hc)
  rintro _ _ _ ⟨_, _, _, _, _, _, _, _, cs, ok, run, cover, miss⟩
  exact ⟨cs, cover, fun samples => miss (extract ok run samples)⟩

/-! ## Section 5: Standalone per-shape & validator soundness/refusal corollaries -/

/-- `PairFlatRel` yields `Aggr.JoinRel` on the six verified sorted trees. -/
theorem pairFlatRel_joinRel {l r o : List UInt8} (h : PairFlatRel l r o) :
    ∃ (tLS tRS tLA tRA tOS tOA : List UInt8) (SL SR AL AR SO AO : DigestBytesList),
      aggrCheckCanonicalTree (aggrParseCheckEnv (ofBytes l)).root (ofBytes tLS) = ⟨1, SL, .nil⟩ ∧
      aggrCheckCanonicalTree (aggrParseCheckEnv (ofBytes r)).root (ofBytes tRS) = ⟨1, SR, .nil⟩ ∧
      aggrCheckOptionalTree (aggrParseCheckEnv (ofBytes l)).assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
      aggrCheckOptionalTree (aggrParseCheckEnv (ofBytes r)).assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
      aggrCheckCanonicalTree (aggrParseCheckEnv (ofBytes o)).root (ofBytes tOS) = ⟨1, SO, .nil⟩ ∧
      aggrCheckOptionalTree (aggrParseCheckEnv (ofBytes o)).assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
      _root_.Aggr.JoinRel
        (fun x => AggregateSpec.digestBytesListMem x SL)
        (fun x => AggregateSpec.digestBytesListMem x AL)
        (fun x => AggregateSpec.digestBytesListMem x SR)
        (fun x => AggregateSpec.digestBytesListMem x AR)
        (fun x => AggregateSpec.digestBytesListMem x SO)
        (fun x => AggregateSpec.digestBytesListMem x AO) := by
  obtain ⟨_, _, _, _, _, _, tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA, hdL, hdR, hdu, hdf⟩ := h
  have cLS := AggregateSpec.aggrCheckCanonicalTree_sound _ (ofBytes tLS) (by rw [hLS])
  have cRS := AggregateSpec.aggrCheckCanonicalTree_sound _ (ofBytes tRS) (by rw [hRS])
  have cLA := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tLA) (by rw [hLA])
  have cRA := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tRA) (by rw [hRA])
  simp only [hLS, hRS, hLA, hRA] at cLS cRS cLA cRA
  exact ⟨tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA,
    AggregateSpec.joinRel_of_aggrPair_checks cLS.2.1 cLA.1 cRS.2.1 cRA.1
      cLS.2.2.1 cLA.2.1 cRS.2.2.1 cRA.2.1 hdL hdR hdu hdf⟩

/-- `PairStructuralRel` yields left-assumption preservation and Merkle-path discharge into
the left child's root for every discharged right assumption. -/
theorem pairStructuralRel_sound {l r o : List UInt8} (h : PairStructuralRel l r o) :
    ∃ (AL AR AO : DigestBytesList),
      (∀ x, AggregateSpec.digestBytesListMem x AL → AggregateSpec.digestBytesListMem x AO) ∧
      (∀ x, AggregateSpec.digestBytesListMem x AR → ¬ AggregateSpec.digestBytesListMem x AO →
        AggregateSpec.AggrMerklePathTo (aggrParseCheckEnv (ofBytes l)).root (aggrLeafHash x)) ∧
      (∀ x, AggregateSpec.digestBytesListMem x AO →
        AggregateSpec.digestBytesListMem x AL ∨ AggregateSpec.digestBytesListMem x AR) := by
  obtain ⟨_, _, _, _, _, _, _, _, tLA, tRA, tOA, AL, AR, AO, paths, hLA, hRA, _, hsd⟩ := h
  have cLA := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tLA) (by rw [hLA])
  have cRA := AggregateSpec.aggrCheckOptionalTree_sound _ (ofBytes tRA) (by rw [hRA])
  simp only [hLA, hRA] at cLA cRA
  exact ⟨AL, AR, AO, AggregateSpec.aggrAssertStructuralDifference_sound cLA.1 cRA.1
    cLA.2.1 cRA.2.1 hsd⟩

/-- Flat pairs refuse validators `10` and `11` on all three claims. -/
theorem pairFlatRel_refuses_10_11 {l r o : List UInt8} (h : PairFlatRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 := by
  obtain ⟨hL, hR, hO, -⟩ := h
  exact ⟨(aggrParseCheckEnv_refuses_10_11 hL).1, (aggrParseCheckEnv_refuses_10_11 hL).2,
    (aggrParseCheckEnv_refuses_10_11 hR).1, (aggrParseCheckEnv_refuses_10_11 hR).2,
    (aggrParseCheckEnv_refuses_10_11 hO).1, (aggrParseCheckEnv_refuses_10_11 hO).2⟩

/-- Structural pairs refuse validators `10` and `11` on all three claims. -/
theorem pairStructuralRel_refuses_10_11 {l r o : List UInt8} (h : PairStructuralRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 := by
  obtain ⟨hL, hR, hO, -⟩ := h
  exact ⟨(aggrParseCheckEnv_refuses_10_11 hL).1, (aggrParseCheckEnv_refuses_10_11 hL).2,
    (aggrParseCheckEnv_refuses_10_11 hR).1, (aggrParseCheckEnv_refuses_10_11 hR).2,
    (aggrParseCheckEnv_refuses_10_11 hO).1, (aggrParseCheckEnv_refuses_10_11 hO).2⟩

/-- Shape 13–14 binding discharge enforces `validator 4 → 3` and refuses `10` and `11`. -/
theorem dischargeBindingRel_refuses_10_11 {l r o : List UInt8} (h : DischargeBindingRel l r o) :
    (aggrParseCheckEnv (ofBytes l)).ctx.validator = 4 ∧
    (aggrParseCheckEnv (ofBytes o)).ctx.validator = 3 ∧
    (aggrParseCheckEnv (ofBytes l)).ctx.validator ≠ 10 ∧
    (aggrParseCheckEnv (ofBytes l)).ctx.validator ≠ 11 := by
  obtain ⟨_, h4, _, _, _, _, hctx, -⟩ := h
  exact ⟨h4, by simp [hctx], by omega, by omega⟩

/-- Shape 15 cross-binding refuses assumed-binding validator `4` and evaluation validators `10`/`11`,
and always emits `validator = 5`. -/
theorem crossBindingRel_validators {l r o : List UInt8} (h : CrossBindingRel l r o) :
    let pL := aggrParseCheckEnv (ofBytes l)
    let pR := aggrParseCheckEnv (ofBytes r)
    let pO := aggrParseCheckEnv (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
    (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
    pL.ctx.validator ≠ 4 ∧ pR.ctx.validator ≠ 4 ∧
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator = 5 := by
  obtain ⟨_, _, _, hvL, hvR, bL, bR, _, _, _, _, _, _, hvO, -⟩ := h
  exact ⟨hvL, hvR, by omega, by omega, by omega, by omega, by omega, by omega, hvO⟩

/-- Shape 16 catalog join satisfies exact set union over the decoded left/right/output
catalog member lists. -/
theorem catalogJoinRel_member_iff {l r o : List UInt8} (h : CatalogJoinRel l r o) :
    ∃ (tbL tbR tbO : List UInt8) (L R O : DigestBytesList),
      aggrCatalogPart (keyDigest l) (ofBytes l) (ofBytes tbL) = ⟨1, L, .nil⟩ ∧
      aggrCatalogPart (keyDigest r) (ofBytes r) (ofBytes tbR) = ⟨1, R, .nil⟩ ∧
      aggrCheckCanonicalTree (aggrParseCatalog (ofBytes o)).members (ofBytes tbO) = ⟨1, O, .nil⟩ ∧
      ∀ x, AggregateSpec.digestBytesListMem x O ↔
        AggregateSpec.digestBytesListMem x L ∨ AggregateSpec.digestBytesListMem x R := by
  have hval : ∀ {dg pre tb L}, aggrCatalogPart dg pre tb = ⟨1, L, .nil⟩ →
      AggregateSpec.ValidDigestList L := by
    intro dg pre tb L hp
    unfold aggrCatalogPart at hp; dsimp only at hp
    split at hp
    · simp at hp
    · split at hp
      · simp at hp
      · split at hp
        · split at hp
          · simp at hp
          · split at hp
            · simp at hp
            · split at hp
              · simp at hp
              · cases hp
                exact ⟨CompressWrapSpec.validDigestBytes_digest32ToDigestBytes _, trivial⟩
        · split at hp
          · simp at hp
          · have hok : (aggrCheckCanonicalTree (aggrParseCatalog pre).members tb).ok = 1 := by
              rw [hp]
            have hs := AggregateSpec.aggrCheckCanonicalTree_sound _ _ hok
            dsimp only at hs
            rw [hp] at hs
            exact hs.2.1
  obtain ⟨_, tbL, tbR, tbO, L, R, O, hL, hR, hO, hu⟩ := h
  exact ⟨tbL, tbR, tbO, L, R, O, hL, hR, hO,
    AggregateSpec.aggrAssertUnion_sound (hval hL) (hval hR) hu⟩

/-- Shape 18 evaluation discharge obeys `evalDischargeValidatorStep`, preserves the
binding-assumption parity bit, and never outputs `{3, 4, 5, 10, 11}`. -/
theorem dischargeEvalRel_validator_step {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o) :
    let p0 := aggrParseEvalAssumed (ofBytes l)
    let pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
    evalDischargeValidatorStep p0.ctx.validator pOut.ctx.validator
      (pOut.linkedOpt != .none) (pOut.evalOpt == .none) ∧
    evalAssumedBindingBit pOut.ctx.validator = evalAssumedBindingBit p0.ctx.validator ∧
    pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5 ∧
    pOut.ctx.validator ≠ 10 ∧ pOut.ctx.validator ≠ 11 :=
  eval_discharge_validator_step h.1 h.2.1

/-- Shape 18 evaluation discharge removes exactly one leaf from the sorted evaluation-assumption
tree (`Aggr.EvalRemoveRel`). -/
theorem dischargeEvalRel_evalRemoveRel {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o) :
    let p0 := aggrParseEvalAssumed (ofBytes l)
    let pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
    ∃ (tb0 tbOut : List UInt8) (E0 EOut : DigestBytesList),
      aggrCheckCanonicalTree p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
      aggrCheckOptionalTree pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
      _root_.Aggr.EvalRemoveRel
        (fun x => AggregateSpec.digestBytesListMem x E0)
        (fun x => AggregateSpec.digestBytesListMem x EOut)
        (aggrExtractRemovedLeaf E0 EOut).removed := by
  obtain ⟨_, _, _, _, _, _, tb0, tbOut, _, E0, EOut, h0, hO, hrem, -⟩ := h
  have c0 := AggregateSpec.aggrCheckCanonicalTree_sound _ (ofBytes tb0) (by rw [h0])
  simp only [h0] at c0
  exact ⟨tb0, tbOut, E0, EOut, h0, hO,
    AggregateSpec.aggrExtractRemovedLeaf_sound E0 EOut c0.2.2.1 hrem⟩

/-- Shape 18 with child-0 validator `10` outputs only `12` (linked), `14` (unlinked final),
or `16` (unlinked partial). -/
theorem dischargeEvalRel_validator_10 {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h10 : (aggrParseEvalAssumed (ofBytes l)).ctx.validator = 10) :
    let pOut := aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag 10
    (pOut.ctx.validator = 12 ∧ ∃ x, pOut.linkedOpt = .some x) ∨
    (pOut.ctx.validator = 14 ∧ pOut.linkedOpt = .none ∧ pOut.evalOpt = .none) ∨
    (pOut.ctx.validator = 16 ∧ pOut.linkedOpt = .none ∧ ∃ x, pOut.evalOpt = .some x) :=
  eval_discharge_validator_10 (h10 ▸ h.2.1)

/-- Shape 18 with child-0 validator `11` outputs only `13` (linked), `15` (unlinked final),
or `17` (unlinked partial). -/
theorem dischargeEvalRel_validator_11 {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h11 : (aggrParseEvalAssumed (ofBytes l)).ctx.validator = 11) :
    let pOut := aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag 11
    (pOut.ctx.validator = 13 ∧ ∃ x, pOut.linkedOpt = .some x) ∨
    (pOut.ctx.validator = 15 ∧ pOut.linkedOpt = .none ∧ pOut.evalOpt = .none) ∨
    (pOut.ctx.validator = 17 ∧ pOut.linkedOpt = .none ∧ ∃ x, pOut.evalOpt = .some x) :=
  eval_discharge_validator_11 (h11 ▸ h.2.1)

/-- Shape 18 Mode 3a always sets `rk = true` and yields a linked output (`12` or `13`). -/
theorem dischargeEvalRel_mode3a_linked {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h3 : ∀ pLeaf, DischargeEvalMode2 (aggrParseEvalAssumed (ofBytes l))
      (aggrParseEvalDischargeOut (ofBytes o) (aggrParseEvalAssumed (ofBytes l)).tag
        (aggrParseEvalAssumed (ofBytes l)).ctx.validator) pLeaf r → False) :
    let p0 := aggrParseEvalAssumed (ofBytes l)
    let pOut := aggrParseEvalDischargeOut (ofBytes o) p0.tag p0.ctx.validator
    rk = true ∧ (∃ x, pOut.linkedOpt = .some x) ∧
    (pOut.ctx.validator = 12 ∨ pOut.ctx.validator = 13) := by
  obtain ⟨hin, hout, _, _, _, _, tb0, tbOut, lf, E0, EOut, _, _, _, _, _, hmode⟩ := h
  rcases hmode with hm2 | hm3
  · exact (h3 _ hm2).elim
  · obtain ⟨hrk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨pl, ol, hlm⟩, _⟩ := hm3
    have hsome : ∃ x, (aggrParseEvalDischargeOut (ofBytes o)
        (aggrParseEvalAssumed (ofBytes l)).tag
        (aggrParseEvalAssumed (ofBytes l)).ctx.validator).linkedOpt = .some x := by
      cases ho : (aggrParseEvalDischargeOut (ofBytes o)
          (aggrParseEvalAssumed (ofBytes l)).tag
          (aggrParseEvalAssumed (ofBytes l)).ctx.validator).linkedOpt with
      | none => rw [ho] at hlm; simp [aggrAssertLinkedMerge] at hlm
      | some x => exact ⟨x, rfl⟩
    have hiso := AggregateSpec.aggrParseEvalDischargeOut_isolation hout
    dsimp only at hiso
    rcases hiso.2.2.2.1 hsome with ⟨_, h12⟩ | ⟨_, h13⟩
    · exact ⟨hrk, hsome, Or.inl h12⟩
    · exact ⟨hrk, hsome, Or.inr h13⟩

/-- Standalone Shape 15 extraction from an `aggr_cross_binding` observation. -/
theorem crossBinding_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (dv : WordsCanon ap.ixvmVkDigest) (da : WordsCanon ap.selfVkDigest)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_cross_binding"
      [wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx, natV ap.aggrIdx,
       wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    CrossBindingSpec kb ap ad od :=
  upgrade_two checks valid table klen dv da vi ai auth output bound samples (List.Subset.refl _)
    (cross_binding bindOk ob bound)

/-- Standalone Shape 16 extraction from an `aggr_catalog_join` observation. -/
theorem catalogJoin_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (dv : WordsCanon ap.ixvmVkDigest) (da : WordsCanon ap.selfVkDigest)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_catalog_join"
      [wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx, natV ap.aggrIdx,
       wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    CatalogJoinSpec kb ap ad od :=
  upgrade_two checks valid table klen dv da vi ai auth output bound samples (List.Subset.refl _)
    (catalog_join bindOk ob bound)

/-- Standalone Shape 18 extraction from an `aggr_discharge_eval` observation. -/
theorem dischargeEval_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams} {ad od : Digest32Words} {h t : Heap F} {r : SourceValue F}
    {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (dv : WordsCanon ap.ixvmVkDigest) (da : WordsCanon ap.selfVkDigest)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_eval"
      [wordsV ap.ixvmVkDigest, wordsV ap.selfVkDigest, natV ap.verifyIdx, natV ap.aggrIdx,
       wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    DischargeEvalSpec kb ap ad od := by
  obtain ⟨lk, rk, l, rb, o, u, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩ :=
    discharge_eval bindOk ob bound
  exact ⟨lk, rk, upgrade_two checks valid table klen dv da vi ai auth output bound samples
    (List.Subset.refl _) ⟨l, rb, o, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩⟩

end Refine.Aggr.FixedShapesSpec
