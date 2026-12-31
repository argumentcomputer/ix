import IxCCAiur.Compression.Refine.Aggr.FixedBindingPrim
import IxCCAiur.Compression.Refine.Aggr.FixedRangeExecution

/-! # Unified functional specification and refinement for fixed-key 64-byte `B2M16` aggregation shapes

Completes the claim-preimage refinement of `MultiStark::ix_aggr` across all 19 shapes
(`0..18`) against the 64-byte `B2M16` pure mirrors (`Refine.Aggr.B2M16`, `Refine.Aggregation`,
`Refine.Aggr.FixedBindingPrim`) and `_root_.Aggr`:

* Shapes `0–1` (`aggr_wrap`): single child (`FixedParent.Child`).
* Shapes `2–5` (`aggr_pair`): full 64-byte flat-pair fold (`PairFlatRel`), including axiom merge,
  all six canonical/optional trees, disjointness, disjoint union, and assumption difference,
  yielding `_root_.Aggr.JoinRel`.
* Shapes `6–9` (`aggr_pair_structural`): full 64-byte structural Merkle pair fold
  (`PairStructuralRel`), including axiom merge, distinct child roots, `aggrNodeHash64` output
  root, optional assumption trees, and `aggrAssertStructuralDifference64`.
* Shapes `10–12` (range shapes): reused directly from `FixedRangeExecution.Result`.
* Shapes `13–14` (`aggr_discharge_binding`): `DischargeBindingRel` (`validator 4 → 3`).
* Shape `15` (`aggr_cross_binding`): `CrossBindingRel` (13-role literal class,
  `validator ∈ {3, 5} → 5`, axiom merge, distinct roots, unconditional claims).
* Shape `16` (`aggr_catalog_join`): `CatalogJoinRel` (sorted union of unconditional
  `CheckEnv` validator `3`/`5` and `Catalog` claims).
* Shape `17` (`aggr_dynamic_link`): `DynamicLinkSpec` (external key decoding,
  `ReadSystemAdmissible`, `Shape17SecurityEnvelopeOk`, `parseDynamicLink64` decode,
  claim-limb equality, codec arity, and optional slot-1 `BridgeCertSpec`).
* Shape `18` (`aggr_discharge_eval`): `DischargeEvalSpec` (Mode 2 `@Eq` check record and
  Mode 3a linked-circuit discharge, with exact transition and isolation guarantees for
  validators `10` and `11` and refusal of standard validators `{3, 4, 5}`).
-/

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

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
  (RepAL64 repAL64_mono StrictSorted64 aggrLeafHash64 aggrNodeHash64
   aggrCheckCanonicalTree64 aggrCheckCanonicalTree64_sound
   aggrCheckOptionalTree64 aggrCheckOptionalTree64_sound
   aggrAssertUnion64 aggrAssertUnion64_sound
   aggrAssertDisjoint64 aggrAssertDisjoint64_sound
   aggrAssertDisjointUnion64 aggrAssertDisjointUnion64_sound
   aggrAssertDifference64 aggrAssertDifference64_sound
   aggrAssertAxiomsMerge64
   PathTable64 AggrMerklePathTo64 aggrAssertStructuralDifference64
   aggrAssertStructuralDifference64_sound
   parse_check_env_refines assert_same_context_base_refines
   assert_disjoint_refines' assert_disjoint_union_refines' assert_difference_refines'
   node_hash_refines repCtx64_axioms
   flat_pair_tail_refines structural_pair_tail_refines)
open Refine.Aggr.B2M16
  (Addr64 RepAddr64 RepOptAddr64 RepCtx64 CheckEnvCtx64 AllowedParams64
   allowedV64 allowedA64 b2m16KeyDigest b2m16KeyDigest_canon
   parseCheckEnv64 assertSameContextBase64 pack_hash_b2m16_spec address64_eq_refines)
open Refine.Lenient (SampleBound)
open Refine.Aggr (WordsCanon wordsV_inj)
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Aggr.FixedDispatch (lookup_of_match)
open Refine.Aggr.FixedParent (Child tag)
open Refine.Aggr.FixedBindingPrim
  (load_preimage_obs
   parseCheckEnv64_validator_mem parseCheckEnv64_refuses_10_11
   parseCatalog64 aggrCatalogPart64 parseDynamicLink64
   parseEvalAssumed64 parseEvalDischargeOut64 parseEvalDischargeOut64_isolation
   aggrExtractRemovedLeaf64 aggrExtractRemovedLeaf64_sound
   aggrAssertLinkedMerge64
   evalAssumedBindingBit evalDischargeValidatorStep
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
  ["StarkIO::read_byte_stream", "B2M16::hash", "B2M16::pack_digest", "B2M16::address64_eq",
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

/-! ## Section 2: Full 64-byte pair-shape relations (Shapes 2–5 and 6–9) -/

/-- Full pure 64-byte preimage relation for Shapes 2–5 (`Aggregation::aggr_pair`). -/
def PairFlatRel (l r o : List UInt8) : Prop :=
  let pL := parseCheckEnv64 (ofBytes l)
  let pR := parseCheckEnv64 (ofBytes r)
  let pO := parseCheckEnv64 (ofBytes o)
  pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
  assertSameContextBase64 pL.ctx pR.ctx = 1 ∧
  assertSameContextBase64 pL.ctx pO.ctx = 1 ∧
  (∃ tl tr to_ : List UInt8,
    aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) ∧
  ∃ (tLS tRS tLA tRA tOS tOA : List UInt8) (SL SR AL AR SO AO : List Addr64),
    aggrCheckCanonicalTree64 pL.root (ofBytes tLS) = ⟨1, SL, .nil⟩ ∧
    aggrCheckCanonicalTree64 pR.root (ofBytes tRS) = ⟨1, SR, .nil⟩ ∧
    aggrCheckOptionalTree64 pL.assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
    aggrCheckOptionalTree64 pR.assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
    aggrCheckCanonicalTree64 pO.root (ofBytes tOS) = ⟨1, SO, .nil⟩ ∧
    aggrCheckOptionalTree64 pO.assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
    aggrAssertDisjoint64 SL AL = 1 ∧ aggrAssertDisjoint64 SR AR = 1 ∧
    aggrAssertDisjointUnion64 SL SR SO = 1 ∧ aggrAssertDifference64 AL AR SL AO = 1

/-- Two-child observation bundled with `PairFlatRel`. -/
def PairFlat (s : Source F) (lk rk dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ PairFlatRel l r o

/-- Full pure 64-byte preimage relation for Shapes 6–9 (`Aggregation::aggr_pair_structural`). -/
def PairStructuralRel (l r o : List UInt8) : Prop :=
  let pL := parseCheckEnv64 (ofBytes l)
  let pR := parseCheckEnv64 (ofBytes r)
  let pO := parseCheckEnv64 (ofBytes o)
  pL.ok = 1 ∧ pR.ok = 1 ∧ pO.ok = 1 ∧
  assertSameContextBase64 pL.ctx pR.ctx = 1 ∧
  assertSameContextBase64 pL.ctx pO.ctx = 1 ∧
  (∃ tl tr to_ : List UInt8,
    aggrAssertAxiomsMerge64 pL.ctx.axioms pR.ctx.axioms pO.ctx.axioms
      (ofBytes tl) (ofBytes tr) (ofBytes to_) = 1) ∧
  pL.root ≠ pR.root ∧ pO.root = aggrNodeHash64 pL.root pR.root ∧
  ∃ (tLA tRA tOA : List UInt8) (AL AR AO : List Addr64) (paths : PathTable64),
    aggrCheckOptionalTree64 pL.assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
    aggrCheckOptionalTree64 pR.assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
    aggrCheckOptionalTree64 pO.assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
    aggrAssertStructuralDifference64 AL AR pL.root pR.root AO paths = 1

/-- Two-child observation bundled with `PairStructuralRel`. -/
def PairStructural (s : Source F) (lk rk dv da vi ai ad od : SourceValue F)
    (h : Heap F) (cs : List (Call F)) : Prop :=
  ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [lk, .field 0, dv, da, vi, ai, ad] h (wordsV (b2m16KeyDigest l)) m cl ∧
    ObsFn s.world "Aggregation::aggr_child_check_env_digest"
      [rk, .field 1, dv, da, vi, ai, ad] m (wordsV (b2m16KeyDigest r)) n cr ∧
    cl ⊆ cs ∧ cr ⊆ cs ∧ od = wordsV (b2m16KeyDigest o) ∧ PairStructuralRel l r o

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
  have hoaL := repCtx64_axioms hctxL
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (movePair sharedOk loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, cvR, rvR, avR, htvR, hctxR, hrtR, hasmR⟩ :=
    parse_check_env_refines sR (movePair sharedOk parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨hcvR_eq, rfl, rfl⟩ := htvR
  rw [← hcvR_eq] at hctxR
  have hoaR := repCtx64_axioms hctxR
  obtain ⟨eRO1, o, olen, sO0⟩ := Refine.Outer.read_byte_stream_bounded
    (movePair sharedOk readO (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eRO2, digO⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt olen (by decide)) sO0
    (movePair sharedOk hash (by decide +kernel))
    (movePair sharedOk pack (by decide +kernel))
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines (stream_mono eRO2 sO0) (movePair sharedOk parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨hcvO_eq, rfl, rfl⟩ := htvO
  rw [← hcvO_eq] at hctxO
  have hoaO := repCtx64_axioms hctxO
  have eLtoR := eLR.trans ePR
  have eRtoO := eRO1.trans (eRO2.trans ePO)
  have eLtoO := eLtoR.trans eRtoO
  obtain ⟨hBaseR, rfl⟩ := assert_same_context_base_refines (hctxL.mono eLtoO) (hctxR.mono eRtoO)
    (movePair sharedOk compareR (by decide +kernel))
  obtain ⟨hBaseO, rfl⟩ := assert_same_context_base_refines (hctxL.mono eLtoO) hctxO
    (movePair sharedOk compareO (by decide +kernel))
  obtain ⟨-, w, hw⟩ := flat_pair_tail_refines hBaseR hBaseO
    (hoaL.mono eLtoO) (hoaR.mono eRtoO) hoaO
    (hrtL.mono eLtoO) (hrtR.mono eRtoO) hrtO
    (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
    (movePair sharedOk hax (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tLS (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tRS (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tLA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tRA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tOS (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tOA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk disjL (by decide +kernel))
    (movePair sharedOk disjR (by decide +kernel))
    (movePair sharedOk dunion (by decide +kernel))
    (movePair sharedOk diff (by decide +kernel))
  rw [dL] at dispatchL; rw [dR] at dispatchR
  exact ⟨l, rb, o, _, _, _, _, dispatchL, dispatchR, by trace_part, by trace_part,
    outEq.symm.trans digO, okL, okR, okO, hBaseR, hBaseO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hw.axiomsMerge⟩,
    w.leftSubjBytes, w.rightSubjBytes, w.leftAsmBytes, w.rightAsmBytes,
    w.outSubjBytes, w.outAsmBytes,
    w.leftSubjects, w.rightSubjects, w.leftAssumptions, w.rightAssumptions,
    w.outSubjects, w.outAssumptions,
    hw.leftSubj, hw.rightSubj, hw.leftAsm, hw.rightAsm, hw.outSubj, hw.outAsm,
    hw.disjointL, hw.disjointR, hw.disjointUnion, hw.diff⟩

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
  have hoaL := repCtx64_axioms hctxL
  obtain ⟨eLR, rb, -, sR, dR, -⟩ := load_preimage_obs (movePair sharedOk loadR (by decide +kernel))
    (bound.mono (by trace_part))
  obtain ⟨ePR, okR, cvR, rvR, avR, htvR, hctxR, hrtR, hasmR⟩ :=
    parse_check_env_refines sR (movePair sharedOk parseR (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvR
  obtain ⟨hcvR_eq, rfl, rfl⟩ := htvR
  rw [← hcvR_eq] at hctxR
  have hoaR := repCtx64_axioms hctxR
  obtain ⟨eRO1, o, olen, sO0⟩ := Refine.Outer.read_byte_stream_bounded
    (movePair sharedOk readO (by decide +kernel)) (bound.mono (by trace_part))
  obtain ⟨eRO2, digO⟩ := pack_hash_b2m16_spec (lt_of_le_of_lt olen (by decide)) sO0
    (movePair sharedOk hash (by decide +kernel))
    (movePair sharedOk pack (by decide +kernel))
  obtain ⟨ePO, okO, cvO, rvO, avO, htvO, hctxO, hrtO, hasmO⟩ :=
    parse_check_env_refines (stream_mono eRO2 sO0) (movePair sharedOk parseO (by decide +kernel))
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htvO
  obtain ⟨hcvO_eq, rfl, rfl⟩ := htvO
  rw [← hcvO_eq] at hctxO
  have hoaO := repCtx64_axioms hctxO
  have eLtoR := eLR.trans ePR
  have eRtoO := eRO1.trans (eRO2.trans ePO)
  have eLtoO := eLtoR.trans eRtoO
  obtain ⟨hBaseR, rfl⟩ := assert_same_context_base_refines (hctxL.mono eLtoO) (hctxR.mono eRtoO)
    (movePair sharedOk compareR (by decide +kernel))
  obtain ⟨hBaseO, rfl⟩ := assert_same_context_base_refines (hctxL.mono eLtoO) hctxO
    (movePair sharedOk compareO (by decide +kernel))
  obtain ⟨-, w, hw⟩ := structural_pair_tail_refines hBaseR hBaseO
    (hoaL.mono eLtoO) (hoaR.mono eRtoO) hoaO
    (hrtL.mono eLtoO) (hrtR.mono eRtoO) hrtO
    (hasmL.mono eLtoO) (hasmR.mono eRtoO) hasmO
    (movePair sharedOk hax (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk eqRt (by decide +kernel)) eqRt0
    (movePair sharedOk hnh (by decide +kernel))
    (movePair sharedOk eqORt (by decide +kernel)) eqORt1
    (movePair sharedOk tLA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tRA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk tOA (by decide +kernel)) (bound.mono (by trace_part))
    (movePair sharedOk sdiff (by decide +kernel)) (bound.mono (by trace_part))
  rw [dL] at dispatchL; rw [dR] at dispatchR
  exact ⟨l, rb, o, _, _, _, _, dispatchL, dispatchR, by trace_part, by trace_part,
    outEq.symm.trans digO, okL, okR, okO, hBaseR, hBaseO,
    ⟨w.leftAxBytes, w.rightAxBytes, w.outAxBytes, hw.axiomsMerge⟩,
    hw.rootsNe, hw.outRootEq,
    w.leftAsmBytes, w.rightAsmBytes, w.outAsmBytes,
    w.leftAssumptions, w.rightAssumptions, w.outAssumptions, w.paths,
    hw.leftAsm, hw.rightAsm, hw.outAsm, hw.diff⟩

/-! ## Section 3: Heap-free child-upgraded 64-byte shape specifications (`0..18`) -/

/-- Two verified `FixedParent.Child` preimages linked to an output preimage by `Rel`. -/
def TwoChildSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left right : Bool) (Rel : List UInt8 → List UInt8 → List UInt8 → Prop) : Prop :=
  ∃ l r o : List UInt8, od = b2m16KeyDigest o ∧
    Child kb ap ad left (b2m16KeyDigest l) ∧ Child kb ap ad right (b2m16KeyDigest r) ∧ Rel l r o

/-- Child-upgraded 64-byte specification for a Shape 17 bridge certificate. -/
def BridgeCertSpec (kb : ByteArray) (ap : AllowedParams64) (ad : Digest32Words)
    (spec binding certConst : Addr64) : Prop :=
  ∃ (kind : Bool) (l : List UInt8),
    Child kb ap ad kind (b2m16KeyDigest l) ∧ BridgeCertRel spec binding certConst l

/-- Child-upgraded specification for Shapes 2–5 (`aggr_pair`). -/
def PairFlatSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  TwoChildSpec kb ap ad od left right PairFlatRel

/-- Child-upgraded specification for Shapes 6–9 (`aggr_pair_structural`). -/
def PairStructuralSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left right : Bool) : Prop :=
  TwoChildSpec kb ap ad od left right PairStructuralRel

/-- Child-upgraded specification for Shapes 13–14 (`aggr_discharge_binding`). -/
def DischargeBindingSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words)
    (left : Bool) : Prop :=
  TwoChildSpec kb ap ad od left false DischargeBindingRel

/-- Child-upgraded specification for Shape 15 (`aggr_cross_binding`). -/
def CrossBindingSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words) : Prop :=
  TwoChildSpec kb ap ad od true true CrossBindingRel

/-- Child-upgraded specification for Shape 16 (`aggr_catalog_join`). -/
def CatalogJoinSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words) : Prop :=
  TwoChildSpec kb ap ad od true true CatalogJoinRel

/-- Child-upgraded 64-byte specification for Shape 17 (`aggr_dynamic_link`). -/
def DynamicLinkSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words) : Prop :=
  ∃ (o : List UInt8) (vkBytes claimBytes : ByteArray),
    od = b2m16KeyDigest o ∧ DynamicLinkExtRel vkBytes claimBytes o ∧
    let pDL := parseDynamicLink64 (ofBytes o)
    match pDL.bridge with
    | .noBridge => True
    | .someBridge spec binding _ codec certConst =>
      aggrAssertCodecArity codec pDL.pubInputs pDL.pubOutputs = 1 ∧
      BridgeCertSpec kb ap ad spec binding certConst

/-- Child-upgraded specification for Shape 18 (`aggr_discharge_eval`). -/
def DischargeEvalSpec (kb : ByteArray) (ap : AllowedParams64) (ad od : Digest32Words) : Prop :=
  ∃ lk rk : Bool, TwoChildSpec kb ap ad od lk rk (DischargeEvalRel rk)

/-- Complete per-shape semantic specification for all 19 shapes `0..18` of `MultiStark::ix_aggr`. -/
def ShapeSpec (kb : ByteArray) (tbl : FlatIxvmTables) (ap : AllowedParams64)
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
  ∃ blob : List UInt8, blob.length = 144 ∧ ad = b2m16KeyDigest blob ∧
    Canon (indexAt blob 64) ∧ Canon (indexAt blob 136) ∧
    ∃ (shape : Nat) (vAddr aAddr : SourceValue F) (m : Heap F) (calls : List (Call F)),
      shape < 19 ∧ calls ⊆ cs ∧
      RepAddr64 m (allowedV64 blob) vAddr ∧ RepAddr64 m (allowedA64 blob) aAddr ∧
      (⟨FixedEntry.name shape, FixedEntry.args shape vAddr aAddr blob (wordsV od), m⟩ : Call F) ∈ cs ∧
      ObsFn s.world (FixedEntry.name shape) (FixedEntry.args shape vAddr aAddr blob (wordsV od)) m r t calls ∧
      FixedRangeExecution.Observed s kb tbl ad od r t cs ∧
      ShapeSpec kb tbl (params blob) ad od shape

/-- `Observed` directly implies `FixedRangeExecution.Observed`. -/
theorem observed_implies_rangeExecution {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ad od : Digest32Words} {r : SourceValue F} {t : Heap F} {cs : List (Call F)}
    (ho : Observed s kb tbl ad od r t cs) :
    FixedRangeExecution.Observed s kb tbl ad od r t cs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hre, _⟩ := ho
  exact hre

private theorem fixedSource_of_programChecks {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    (checks : FixedVerifier.programChecks s kb tbl = true) :
    Refine.StarkVerifier.FixedSource.check s = true := by
  simp only [FixedVerifier.programChecks, FixedExecution.programChecks,
    FixedPolicy.programChecks, FixedBatch.sourceChecks, Bool.and_eq_true] at checks
  obtain ⟨⟨⟨⟨_, ⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, shared⟩, _⟩, _⟩, _⟩, _⟩⟩, _⟩, _⟩, _⟩ := checks
  exact shared

private theorem upgrade_two {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words} {dv da : SourceValue F}
    {cs trace : List (Call F)} {lk rk : Bool} {h u : Heap F}
    {Rel : List UInt8 → List UInt8 → List UInt8 → Prop}
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (hda : RepAddr64 h ap.selfVkAddr da)
    (ext : Heap.Extends h u)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs)
    (sub : trace ⊆ cs)
    (htwo : ∃ (l r o : List UInt8) (m n : Heap F) (cl cr : List (Call F)),
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [tag lk, .field 0, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] u
        (wordsV (b2m16KeyDigest l)) m cl ∧
      ObsFn s.world "Aggregation::aggr_child_check_env_digest"
        [tag rk, .field 1, dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad] m
        (wordsV (b2m16KeyDigest r)) n cr ∧
      cl ⊆ trace ∧ cr ⊆ trace ∧ wordsV od = wordsV (b2m16KeyDigest o) ∧ Rel l r o) :
    TwoChildSpec kb ap ad od lk rk Rel := by
  obtain ⟨l, r, o, m, n, cl, cr, hl, hr, il, ir, eo, hrel⟩ := htwo
  obtain ⟨dl, el, clc, chl⟩ := FixedParent.child checks valid table klen
    (hdv.mono ext) (hda.mono ext) vi ai auth lk hl
    (bound.mono (List.Subset.trans il sub)) (samples.mono fun _ hx => sub (il hx))
  obtain ⟨dr, er, crc, chr⟩ := FixedParent.child checks valid table klen
    (hdv.mono (ext.trans hl.heap_extends)) (hda.mono (ext.trans hl.heap_extends)) vi ai auth rk hr
    (bound.mono (List.Subset.trans ir sub)) (samples.mono fun _ hx => sub (ir hx))
  rw [← wordsV_inj (b2m16KeyDigest_canon l) clc el] at chl
  rw [← wordsV_inj (b2m16KeyDigest_canon r) crc er] at chr
  exact ⟨l, r, o, wordsV_inj output (b2m16KeyDigest_canon o) eo, chl, chr, hrel⟩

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
  obtain ⟨blob, hlen, had, hvi, hai, shape, vAddr, aAddr, m, calls, hlt, hsub,
    hvRep, haRep, hmem, hobs, hwhole, hrange, _⟩ := hre_c
  have pairOk : FixedPair.check s = true := by
    simp only [FixedRangeExecution.check, FixedParent.check, Bool.and_eq_true] at rangeOk
    exact rangeOk.1.1.1.1.2
  refine ⟨blob, hlen, had, hvi, hai, shape, vAddr, aAddr, m, calls, hlt, hsub,
    hvRep, haRep, hmem, hobs, hre, ?_⟩
  subst had
  have args := run.args.mono hsub
  have draws : SampleBound 64 calls := samples.mono fun _ hx => hsub hx
  have up := fun (lk rk : Bool) {u : Heap F} (ext : Heap.Extends m u)
      {Rel : List UInt8 → List UInt8 → List UInt8 → Prop} =>
    upgrade_two (ap := params blob) (lk := lk) (rk := rk) (h := m) (u := u) (Rel := Rel)
      run.checks run.valid run.table run.klen hvRep haRep ext
      hvi hai run.auth run.output run.args samples hsub
  interval_cases shape
  · exact hwhole (by decide)
  · exact hwhole (by decide)
  · exact up false false (Heap.Extends.refl _) (pair_flat pairOk pairShared hobs args)
  · exact up false true (Heap.Extends.refl _) (pair_flat pairOk pairShared hobs args)
  · exact up true false (Heap.Extends.refl _) (pair_flat pairOk pairShared hobs args)
  · exact up true true (Heap.Extends.refl _) (pair_flat pairOk pairShared hobs args)
  · exact up false false (Heap.Extends.refl _) (pair_structural pairOk pairShared hobs args)
  · exact up false true (Heap.Extends.refl _) (pair_structural pairOk pairShared hobs args)
  · exact up true false (Heap.Extends.refl _) (pair_structural pairOk pairShared hobs args)
  · exact up true true (Heap.Extends.refl _) (pair_structural pairOk pairShared hobs args)
  · exact hrange (by decide) (by decide)
  · exact hrange (by decide) (by decide)
  · exact hrange (by decide) (by decide)
  · exact up false false (Heap.Extends.refl _) (discharge_binding bindOk hobs args)
  · exact up true false (Heap.Extends.refl _) (discharge_binding bindOk hobs args)
  · exact up true true (Heap.Extends.refl _) (cross_binding bindOk hobs args)
  · exact up true true (Heap.Extends.refl _) (catalog_join bindOk hobs args)
  · obtain ⟨o, vkB, cb, eo, hext, hbr⟩ :=
      dynamic_link bindOk (fixedSource_of_programChecks run.checks) hobs args draws
    refine ⟨o, vkB, cb, wordsV_inj run.output (b2m16KeyDigest_canon o) eo, hext, ?_⟩
    dsimp only at hbr ⊢
    generalize (parseDynamicLink64 (ofBytes o)).bridge = br at hbr ⊢
    cases br with
    | noBridge => trivial
    | someBridge _ _ _ _ _ =>
      obtain ⟨har, k, l, u, _, bcalls, uExt, child, hbsub, hbrel⟩ := hbr
      obtain ⟨dl, el, clc, chl⟩ := FixedParent.child (ap := params blob)
        run.checks run.valid run.table run.klen (hvRep.mono uExt) (haRep.mono uExt)
        hvi hai run.auth k child
        (run.args.mono (List.Subset.trans hbsub hsub)) (samples.mono fun _ hx => hsub (hbsub hx))
      rw [← wordsV_inj (b2m16KeyDigest_canon l) clc el] at chl
      exact ⟨har, k, l, chl, hbrel⟩
  · obtain ⟨lk, rk, l, rb, o, u, m', n', cl, cr, uExt, hl, hr, il, ir, eo, hrel⟩ :=
      discharge_eval bindOk hobs args
    exact ⟨lk, rk, up lk rk uExt ⟨l, rb, o, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩⟩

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

/-- `PairFlatRel` yields `_root_.Aggr.JoinRel` on the six verified sorted 64-byte trees. -/
theorem pairFlatRel_joinRel {l r o : List UInt8} (h : PairFlatRel l r o) :
    ∃ (tLS tRS tLA tRA tOS tOA : List UInt8) (SL SR AL AR SO AO : List Addr64),
      aggrCheckCanonicalTree64 (parseCheckEnv64 (ofBytes l)).root (ofBytes tLS) = ⟨1, SL, .nil⟩ ∧
      aggrCheckCanonicalTree64 (parseCheckEnv64 (ofBytes r)).root (ofBytes tRS) = ⟨1, SR, .nil⟩ ∧
      aggrCheckOptionalTree64 (parseCheckEnv64 (ofBytes l)).assumptions (ofBytes tLA) = ⟨1, AL, .nil⟩ ∧
      aggrCheckOptionalTree64 (parseCheckEnv64 (ofBytes r)).assumptions (ofBytes tRA) = ⟨1, AR, .nil⟩ ∧
      aggrCheckCanonicalTree64 (parseCheckEnv64 (ofBytes o)).root (ofBytes tOS) = ⟨1, SO, .nil⟩ ∧
      aggrCheckOptionalTree64 (parseCheckEnv64 (ofBytes o)).assumptions (ofBytes tOA) = ⟨1, AO, .nil⟩ ∧
      _root_.Aggr.JoinRel (· ∈ SL) (· ∈ AL) (· ∈ SR) (· ∈ AR) (· ∈ SO) (· ∈ AO) := by
  obtain ⟨_, _, _, _, _, _, tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA, _, _, hdu, hdf⟩ := h
  have cLS := aggrCheckCanonicalTree64_sound (root := (parseCheckEnv64 (ofBytes l)).root)
    (bs := ofBytes tLS) (by rw [hLS])
  have cRS := aggrCheckCanonicalTree64_sound (root := (parseCheckEnv64 (ofBytes r)).root)
    (bs := ofBytes tRS) (by rw [hRS])
  have cLA := aggrCheckOptionalTree64_sound (o := (parseCheckEnv64 (ofBytes l)).assumptions)
    (bs := ofBytes tLA) (by rw [hLA])
  have cRA := aggrCheckOptionalTree64_sound (o := (parseCheckEnv64 (ofBytes r)).assumptions)
    (bs := ofBytes tRA) (by rw [hRA])
  simp only [hLS, hRS, hLA, hRA] at cLS cRS cLA cRA
  obtain ⟨_, huS⟩ := aggrAssertDisjointUnion64_sound cLS.2.1 cRS.2.1 hdu
  obtain ⟨hLp, hRd, hSub⟩ := aggrAssertDifference64_sound cLA.1 cRA.1 cLS.2.1 hdf
  exact ⟨tLS, tRS, tLA, tRA, tOS, tOA, SL, SR, AL, AR, SO, AO,
    hLS, hRS, hLA, hRA, hOS, hOA,
    { subjects_iff := huS
      left_preserved := hLp
      discharge_right := hRd
      assumptions_sub := hSub }⟩

/-- `PairStructuralRel` yields left-assumption preservation and 64-byte Merkle-path discharge into
the left child's root for every discharged right assumption. -/
theorem pairStructuralRel_sound {l r o : List UInt8} (h : PairStructuralRel l r o) :
    ∃ (AL AR AO : List Addr64),
      (∀ x ∈ AL, x ∈ AO) ∧
      (∀ x ∈ AR, x ∉ AO →
        AggrMerklePathTo64 (parseCheckEnv64 (ofBytes l)).root (aggrLeafHash64 x)) ∧
      (∀ x ∈ AO, x ∈ AL ∨ x ∈ AR) := by
  obtain ⟨_, _, _, _, _, _, _, _, tLA, tRA, tOA, AL, AR, AO, paths, hLA, hRA, _, hsd⟩ := h
  have cLA := aggrCheckOptionalTree64_sound (o := (parseCheckEnv64 (ofBytes l)).assumptions)
    (bs := ofBytes tLA) (by rw [hLA])
  have cRA := aggrCheckOptionalTree64_sound (o := (parseCheckEnv64 (ofBytes r)).assumptions)
    (bs := ofBytes tRA) (by rw [hRA])
  simp only [hLA, hRA] at cLA cRA
  exact ⟨AL, AR, AO, aggrAssertStructuralDifference64_sound cLA.1 cRA.1 hsd⟩

/-- Flat pairs refuse validators `10` and `11` on all three claims. -/
theorem pairFlatRel_refuses_10_11 {l r o : List UInt8} (h : PairFlatRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 := by
  obtain ⟨hL, hR, hO, -⟩ := h
  exact ⟨(parseCheckEnv64_refuses_10_11 hL).1, (parseCheckEnv64_refuses_10_11 hL).2,
    (parseCheckEnv64_refuses_10_11 hR).1, (parseCheckEnv64_refuses_10_11 hR).2,
    (parseCheckEnv64_refuses_10_11 hO).1, (parseCheckEnv64_refuses_10_11 hO).2⟩

/-- Structural pairs refuse validators `10` and `11` on all three claims. -/
theorem pairStructuralRel_refuses_10_11 {l r o : List UInt8} (h : PairStructuralRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator ≠ 10 ∧ pO.ctx.validator ≠ 11 := by
  obtain ⟨hL, hR, hO, -⟩ := h
  exact ⟨(parseCheckEnv64_refuses_10_11 hL).1, (parseCheckEnv64_refuses_10_11 hL).2,
    (parseCheckEnv64_refuses_10_11 hR).1, (parseCheckEnv64_refuses_10_11 hR).2,
    (parseCheckEnv64_refuses_10_11 hO).1, (parseCheckEnv64_refuses_10_11 hO).2⟩

/-- Shape 13–14 binding discharge enforces `validator 4 → 3` and refuses `10` and `11`. -/
theorem dischargeBindingRel_refuses_10_11 {l r o : List UInt8} (h : DischargeBindingRel l r o) :
    (parseCheckEnv64 (ofBytes l)).ctx.validator = 4 ∧
    (parseCheckEnv64 (ofBytes o)).ctx.validator = 3 ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 10 ∧
    (parseCheckEnv64 (ofBytes l)).ctx.validator ≠ 11 := by
  obtain ⟨_, h4, _, _, _, _, hctx, -⟩ := h
  exact ⟨h4, by simp [hctx], by omega, by omega⟩

/-- Shape 15 cross-binding refuses assumed-binding validator `4` and evaluation validators `10`/`11`,
and always emits `validator = 5`. -/
theorem crossBindingRel_validators {l r o : List UInt8} (h : CrossBindingRel l r o) :
    let pL := parseCheckEnv64 (ofBytes l)
    let pR := parseCheckEnv64 (ofBytes r)
    let pO := parseCheckEnv64 (ofBytes o)
    (pL.ctx.validator = 3 ∨ pL.ctx.validator = 5) ∧
    (pR.ctx.validator = 3 ∨ pR.ctx.validator = 5) ∧
    pL.ctx.validator ≠ 4 ∧ pR.ctx.validator ≠ 4 ∧
    pL.ctx.validator ≠ 10 ∧ pL.ctx.validator ≠ 11 ∧
    pR.ctx.validator ≠ 10 ∧ pR.ctx.validator ≠ 11 ∧
    pO.ctx.validator = 5 := by
  obtain ⟨_, _, _, hvL, hvR, bL, bR, _, _, _, _, _, _, hvO, -⟩ := h
  exact ⟨hvL, hvR, by omega, by omega, by omega, by omega, by omega, by omega, hvO⟩

/-- Shape 16 catalog join satisfies exact set union over the decoded left/right/output
64-byte catalog member lists. -/
theorem catalogJoinRel_member_iff {l r o : List UInt8} (h : CatalogJoinRel l r o) :
    ∃ (tbL tbR tbO : List UInt8) (L R O : List Addr64),
      aggrCatalogPart64 (b2m16KeyDigest l) (ofBytes l) (ofBytes tbL) = ⟨1, L, .nil⟩ ∧
      aggrCatalogPart64 (b2m16KeyDigest r) (ofBytes r) (ofBytes tbR) = ⟨1, R, .nil⟩ ∧
      aggrCheckCanonicalTree64 (parseCatalog64 (ofBytes o)).members (ofBytes tbO) = ⟨1, O, .nil⟩ ∧
      ∀ x, x ∈ O ↔ x ∈ L ∨ x ∈ R := by
  obtain ⟨_, tbL, tbR, tbO, L, R, O, hL, hR, hO, hu⟩ := h
  exact ⟨tbL, tbR, tbO, L, R, O, hL, hR, hO, aggrAssertUnion64_sound hu⟩

/-- Shape 18 evaluation discharge obeys `evalDischargeValidatorStep`, preserves the
binding-assumption parity bit, and never outputs `{3, 4, 5, 10, 11}`. -/
theorem dischargeEvalRel_validator_step {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o) :
    let p0 := parseEvalAssumed64 (ofBytes l)
    let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
    evalDischargeValidatorStep p0.ctx.validator pOut.ctx.validator
      pOut.linkedOpt.isSome pOut.evalOpt.isNone ∧
    evalAssumedBindingBit pOut.ctx.validator = evalAssumedBindingBit p0.ctx.validator ∧
    pOut.ctx.validator ≠ 3 ∧ pOut.ctx.validator ≠ 4 ∧ pOut.ctx.validator ≠ 5 ∧
    pOut.ctx.validator ≠ 10 ∧ pOut.ctx.validator ≠ 11 :=
  eval_discharge_validator_step h.1 h.2.1

/-- Shape 18 evaluation discharge removes exactly one leaf from the sorted 64-byte
evaluation-assumption tree (`_root_.Aggr.EvalRemoveRel`). -/
theorem dischargeEvalRel_evalRemoveRel {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o) :
    let p0 := parseEvalAssumed64 (ofBytes l)
    let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
    ∃ (tb0 tbOut : List UInt8) (E0 EOut : List Addr64),
      aggrCheckCanonicalTree64 p0.evalRoot (ofBytes tb0) = ⟨1, E0, .nil⟩ ∧
      aggrCheckOptionalTree64 pOut.evalOpt (ofBytes tbOut) = ⟨1, EOut, .nil⟩ ∧
      _root_.Aggr.EvalRemoveRel (· ∈ E0) (· ∈ EOut)
        (aggrExtractRemovedLeaf64 E0 EOut).removed := by
  obtain ⟨_, _, _, _, _, _, tb0, tbOut, _, E0, EOut, h0, hO, hrem, -⟩ := h
  have c0 := aggrCheckCanonicalTree64_sound
    (root := (parseEvalAssumed64 (ofBytes l)).evalRoot) (bs := ofBytes tb0) (by rw [h0])
  simp only [h0] at c0
  exact ⟨tb0, tbOut, E0, EOut, h0, hO, aggrExtractRemovedLeaf64_sound E0 EOut c0.2.1 hrem⟩

/-- Shape 18 with child-0 validator `10` outputs only `12` (linked), `14` (unlinked final),
or `16` (unlinked partial). -/
theorem dischargeEvalRel_validator_10 {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h10 : (parseEvalAssumed64 (ofBytes l)).ctx.validator = 10) :
    let pOut := parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag 10
    (pOut.ctx.validator = 12 ∧ ∃ x, pOut.linkedOpt = some x) ∨
    (pOut.ctx.validator = 14 ∧ pOut.linkedOpt = none ∧ pOut.evalOpt = none) ∨
    (pOut.ctx.validator = 16 ∧ pOut.linkedOpt = none ∧ ∃ x, pOut.evalOpt = some x) :=
  eval_discharge_validator_10 (h10 ▸ h.2.1)

/-- Shape 18 with child-0 validator `11` outputs only `13` (linked), `15` (unlinked final),
or `17` (unlinked partial). -/
theorem dischargeEvalRel_validator_11 {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h11 : (parseEvalAssumed64 (ofBytes l)).ctx.validator = 11) :
    let pOut := parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag 11
    (pOut.ctx.validator = 13 ∧ ∃ x, pOut.linkedOpt = some x) ∨
    (pOut.ctx.validator = 15 ∧ pOut.linkedOpt = none ∧ pOut.evalOpt = none) ∨
    (pOut.ctx.validator = 17 ∧ pOut.linkedOpt = none ∧ ∃ x, pOut.evalOpt = some x) :=
  eval_discharge_validator_11 (h11 ▸ h.2.1)

/-- Shape 18 Mode 3a always sets `rk = true` and yields a linked output (`12` or `13`). -/
theorem dischargeEvalRel_mode3a_linked {rk : Bool} {l r o : List UInt8}
    (h : DischargeEvalRel rk l r o)
    (h3 : ∀ pLeaf, DischargeEvalMode2 (parseEvalAssumed64 (ofBytes l))
      (parseEvalDischargeOut64 (ofBytes o) (parseEvalAssumed64 (ofBytes l)).tag
        (parseEvalAssumed64 (ofBytes l)).ctx.validator) pLeaf r → False) :
    let p0 := parseEvalAssumed64 (ofBytes l)
    let pOut := parseEvalDischargeOut64 (ofBytes o) p0.tag p0.ctx.validator
    rk = true ∧ (∃ x, pOut.linkedOpt = some x) ∧
    (pOut.ctx.validator = 12 ∨ pOut.ctx.validator = 13) := by
  obtain ⟨hin, hout, _, _, _, _, tb0, tbOut, lf, E0, EOut, _, _, _, _, _, hmode⟩ := h
  rcases hmode with hm2 | hm3
  · exact (h3 _ hm2).elim
  · obtain ⟨hrk, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, ⟨pl, ol, hlm⟩, _⟩ := hm3
    have hsome : ∃ x, (parseEvalDischargeOut64 (ofBytes o)
        (parseEvalAssumed64 (ofBytes l)).tag
        (parseEvalAssumed64 (ofBytes l)).ctx.validator).linkedOpt = some x := by
      cases ho : (parseEvalDischargeOut64 (ofBytes o)
          (parseEvalAssumed64 (ofBytes l)).tag
          (parseEvalAssumed64 (ofBytes l)).ctx.validator).linkedOpt with
      | none => rw [ho] at hlm; simp [aggrAssertLinkedMerge64] at hlm
      | some x => exact ⟨x, rfl⟩
    have hiso := parseEvalDischargeOut64_isolation hout
    dsimp only at hiso
    rcases hiso.2.2.2.1 hsome with ⟨_, h12⟩ | ⟨_, h13⟩
    · exact ⟨hrk, hsome, Or.inl h12⟩
    · exact ⟨hrk, hsome, Or.inr h13⟩

/-- Standalone Shape 15 extraction from an `aggr_cross_binding` observation. -/
theorem crossBinding_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words} {dv da : SourceValue F}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (hda : RepAddr64 h ap.selfVkAddr da)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_cross_binding"
      [dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    CrossBindingSpec kb ap ad od :=
  upgrade_two checks valid table klen hdv hda (Heap.Extends.refl _) vi ai auth output
    bound samples (List.Subset.refl _) (cross_binding bindOk ob bound)

/-- Standalone Shape 16 extraction from an `aggr_catalog_join` observation. -/
theorem catalogJoin_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words} {dv da : SourceValue F}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (hda : RepAddr64 h ap.selfVkAddr da)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_catalog_join"
      [dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    CatalogJoinSpec kb ap ad od :=
  upgrade_two checks valid table klen hdv hda (Heap.Extends.refl _) vi ai auth output
    bound samples (List.Subset.refl _) (catalog_join bindOk ob bound)

/-- Standalone Shape 18 extraction from an `aggr_discharge_eval` observation. -/
theorem dischargeEval_spec_of_obs {s : Source F} {kb : ByteArray} {tbl : FlatIxvmTables}
    {ap : AllowedParams64} {ad od : Digest32Words} {dv da : SourceValue F}
    {h t : Heap F} {r : SourceValue F} {cs : List (Call F)}
    (bindOk : FixedBindingPrim.check s = true)
    (checks : FixedVerifier.programChecks s kb tbl = true)
    (valid : FixedChild.checkKey kb = true)
    (table : FixedChild.tableFor kb = some tbl) (klen : kb.size < 2 ^ 40)
    (hdv : RepAddr64 h ap.ixvmVkAddr dv) (hda : RepAddr64 h ap.selfVkAddr da)
    (vi : Canon ap.verifyIdx) (ai : Canon ap.aggrIdx)
    (auth : WordsCanon ad) (output : WordsCanon od)
    (ob : ObsFn s.world "Aggregation::aggr_discharge_eval"
      [dv, da, natV ap.verifyIdx, natV ap.aggrIdx, wordsV ad, wordsV od] h r t cs)
    (bound : FieldArgsBounded cs callBound) (samples : SampleBound 64 cs) :
    DischargeEvalSpec kb ap ad od := by
  obtain ⟨lk, rk, l, rb, o, u, m', n', cl, cr, uExt, hl, hr, il, ir, eo, hrel⟩ :=
    discharge_eval bindOk ob bound
  exact ⟨lk, rk, upgrade_two checks valid table klen hdv hda uExt vi ai auth output bound samples
    (List.Subset.refl _) ⟨l, rb, o, m', n', cl, cr, hl, hr, il, ir, eo, hrel⟩⟩

end Refine.Aggr.FixedShapesSpec
