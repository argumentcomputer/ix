import MultiStark.ProgramV7
import MultiStark.Modules.V7.PureVerifierV7
import Ix.Aggr.Verification
import Ix.Cert.Aggr.Shapes
import Ix.Cert.Aggr.HashAcyclicity
import Ix.Cert.V7.Params
import Ix.Cert.V7.KeyValidate
import CryptixProofs.CertiFRI.P3.GoldilocksExt5Model

set_option autoImplicit false

/-! # Pure Protocol `v7` 21-Shape Aggregation Soundness (`Ix.Cert.Aggr.AggregationV7Sound`)

Formalizes and certifies the Pure Protocol `v7` (`F9 00` / `F9 02`, `GoldilocksExt5 = Fp[X]/(X^5 - 3)`,
RFC 7693 `BLAKE2b-512`, 64-byte `B2M16`, mandatory Stage-1 pinning, zero `Fp^3` and zero `BLAKE3`)
21-shape recursive aggregator (`MultiStark::ix_aggr_v7`, Shapes `0..20`), extending the 19-shape
semantics (`0..18`) with the two `k = 4` QuadJoin shapes implemented in
`MultiStark/MultiStark/Modules/V7/AggregationV7.lean`:

- **Shape `19` (`AggregationV7::aggr_quad_v7`)**: flat 4-child `CheckEnv` QuadJoin (`k = 4`,
  arbitrary child kinds `(k0, k1, k2, k3) ∈ {0, 1}^4`, unlinked validator `∈ {3, 4, 5}`,
  4-way `A7` axiom union `aggr_assert_axioms_merge_4`, pairwise disjoint subject sets
  `S0 ⊔ S1 ⊔ S2 ⊔ S3`, and exact left-to-right assumption difference
  `Aout = (A0 ∪ (A1 \ S0)) ∪ ((A2 ∪ (A3 \ S2)) \ (S0 ∪ S1))`).
- **Shape `20` (`AggregationV7::aggr_quad_structural_v7`)**: structural 4-child `CheckEnv`
  QuadJoin (`k = 4`, arbitrary child kinds `(k0, k1, k2, k3) ∈ {0, 1}^4`, unlinked validator
  `∈ {3, 4, 5}`, 4-way `A7` axiom union, balanced 64-byte `B2M16` subject commitment
  `out_root = node_hash(node_hash(r0, r1), node_hash(r2, r3))`, and single-pass
  `target < first_idx` Merkle discharge via `aggr_quad_discharge_choice`).

## Main Results

1. **21-Shape Enumeration (`AggrShapeV7`) & Fail-Closed AST Dispatch Pin (`aggregationV7_ast_shape_dispatch_ok`):**
   Kernel-checked (`decide`) verification directly on `MultiStark.V7.aggregateV7Entry`,
   `MultiStark.V7.aggregationV7`, `MultiStark.aggregateV7Source`, and `MultiStark.aggregateV7Program`:
   - `MultiStark::ix_aggr_v7` dispatches on the exact 21 literal arms `0..20` with zero wildcard
     catch-all arms (fail-closed: no shape `≥ 21` is accepted);
   - Every shape ID `0..20` maps 1-to-1 to its exact `AggregationV7::*` handler (including
     `19 ↦ AggregationV7::aggr_quad_v7` and `20 ↦ AggregationV7::aggr_quad_structural_v7`);
   - Zero `Blake3` module appears in `MultiStark.aggregateV7Source` or `MultiStark.aggregateV7Program`.
2. **Quintic `Fp5Model` Range Telescoping (`aggr_range_telescoping_v7`):**
   Instantiates `Aggr.ResidualMonoid` over `Fp5Model = Fp[X]/(X^5 - 3)` (`|Fp5Model| = p^5 ≈ 2^320`)
   for Shapes `10..12` (binary and 4-way contiguous range telescoping).
3. **`k = 4` QuadJoin Relations, Associativity, & Structural Merkle Discharge:**
   Proves `QuadJoinRel`, `QuadFlatJoinRel`, `QuadStructuralJoinRel`, and `AxiomMergeRel4` are
   exact iff-equivalents of both 3 consecutive left-nested binary joins `(((c0 + c1) + c2) + c3)`
   and balanced 2-level binary joins `((c0 + c1) + (c2 + c3))`, refines `aggr_quad_discharge_choice`
   Merkle paths (`target < first_idx`, `count ≤ 64`) into `QuadStructuralJoinRel`, and preserves
   positional `TreeOrderDischarged` (zero `WellFounded`).
4. **21-Shape Derivation (`AggrDerivation21`) & Pure `v7` Proof Tree (`AcceptedAggrTreeV7`):**
   Proves `aggrDerivation21_invariant`, `aggrDerivation21_iff_derivation19`, `quadJoin_sound_19`,
   `quadJoin_sound_20`, `acceptedAggrTreeV7_sound`, `acceptedAggrTreeV7_unlinked_zero_dynamicLinkDischarges`,
   and derived tree-order root soundness across `CheckEnv`, `LinkedCheckEnv`, `Catalog`,
   `DynamicLink`, and contiguous `Fp5Model` ranges.
5. **Constructive Negative Controls & Concrete Non-Vacuity Witness (`acceptedAggrTreeV7_quadJoin_nonvacuous`):**
   Exhibits concrete accepted 21-shape Pure `v7` aggregation trees over real `sampleValidV7Vk`
   headers and `Address.b2m16Pure` digests exercising both Shape `19` (`quadFlat`) and Shape `20`
   (`quadStructural`).

Zero `sorry`, zero `axiom`, zero `native_decide`, zero `bv_decide`; standard axioms only.
-/

namespace Ix.Cert.Aggr

open Aiur Aiur.Generic Aiur.Modules
open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark (Fp)
open Ix.Cert.MultiStarkRefinement
open Ix.Cert.Aggr.HashAcyclicity
open Ix.Cert.V7
open Ix.Cert.V7.KeyValidate
open Ix.DynamicLink
open _root_.Aggr

/-! ## 1. 21-Shape Pure `v7` Enumeration (`AggrShapeV7`, Shapes `0..20`) -/

/-- Canonical enumeration of all **21** aggregation shapes (`0..20`) dispatched by
`MultiStark::ix_aggr_v7`:
- `ofBase s`: embeds all 19 shapes `0..18` from `Aggr.AggrShape`;
- `quadFlat` (`19`): `AggregationV7::aggr_quad_v7` (flat 4-child `CheckEnv` QuadJoin);
- `quadStructural` (`20`): `AggregationV7::aggr_quad_structural_v7` (structural 4-child
  `CheckEnv` QuadJoin with 64-byte `B2M16` Merkle discharge). -/
inductive AggrShapeV7 where
  | ofBase (s : AggrShape)
  | quadFlat
  | quadStructural
  deriving BEq, DecidableEq, Repr, Inhabited

/-- Exact wire shape ID (`0..20`) matching `MultiStark::ix_aggr_v7`. -/
def AggrShapeV7.code : AggrShapeV7 → Nat
  | .ofBase s => s.code
  | .quadFlat => 19
  | .quadStructural => 20

/-- Fail-closed decoder from a wire shape byte to `AggrShapeV7` (`none` for all `n ≥ 21`). -/
def AggrShapeV7.ofCode? : Nat → Option AggrShapeV7
  | 19 => some .quadFlat
  | 20 => some .quadStructural
  | n => (AggrShape.ofCode? n).map .ofBase

/-- Exact `AggregationV7::*` handler callee invoked by `MultiStark::ix_aggr_v7` for each shape. -/
def AggrShapeV7.handlerName : AggrShapeV7 → String
  | .ofBase .wrapIxvm => "AggregationV7::aggr_wrap"
  | .ofBase .wrapAggr => "AggregationV7::aggr_wrap"
  | .ofBase .pairFlatIxvmIxvm => "AggregationV7::aggr_pair"
  | .ofBase .pairFlatIxvmAggr => "AggregationV7::aggr_pair"
  | .ofBase .pairFlatAggrIxvm => "AggregationV7::aggr_pair"
  | .ofBase .pairFlatAggrAggr => "AggregationV7::aggr_pair"
  | .ofBase .pairStructIxvmIxvm => "AggregationV7::aggr_pair_structural"
  | .ofBase .pairStructIxvmAggr => "AggregationV7::aggr_pair_structural"
  | .ofBase .pairStructAggrIxvm => "AggregationV7::aggr_pair_structural"
  | .ofBase .pairStructAggrAggr => "AggregationV7::aggr_pair_structural"
  | .ofBase .rangeLeaf => "AggregationV7::aggr_range_leaf"
  | .ofBase .rangeJoin => "AggregationV7::aggr_range_join"
  | .ofBase .rangeRoot => "AggregationV7::aggr_range_root"
  | .ofBase .dischargeBindingIxvm => "AggregationV7::aggr_discharge_binding"
  | .ofBase .dischargeBindingAggr => "AggregationV7::aggr_discharge_binding"
  | .ofBase .crossBinding => "AggregationV7::aggr_cross_binding"
  | .ofBase .catalogJoin => "AggregationV7::aggr_catalog_join"
  | .ofBase .dynamicLink => "AggregationV7::aggr_dynamic_link"
  | .ofBase .dischargeEval => "AggregationV7::aggr_discharge_eval"
  | .quadFlat => "AggregationV7::aggr_quad_v7"
  | .quadStructural => "AggregationV7::aggr_quad_structural_v7"

/-- Ordered list of all 21 Pure `v7` aggregation shapes (`0..20`). -/
def AggrShapeV7.all : List AggrShapeV7 :=
  AggrShape.all.map .ofBase ++ [.quadFlat, .quadStructural]

/-- Shape code constants for Shapes `19` and `20`. -/
def quadFlatShapeCode : Nat := 19
def quadStructuralShapeCode : Nat := 20

theorem AggrShapeV7.all_length : AggrShapeV7.all.length = 21 := rfl

theorem AggrShapeV7.all_codes : AggrShapeV7.all.map AggrShapeV7.code = List.range 21 := by
  decide

theorem AggrShapeV7.ofCode?_code (s : AggrShapeV7) : AggrShapeV7.ofCode? s.code = some s := by
  cases s with
  | ofBase b => cases b <;> rfl
  | quadFlat => rfl
  | quadStructural => rfl

theorem AggrShapeV7.code_lt_21 (s : AggrShapeV7) : s.code < 21 := by
  cases s with
  | ofBase b => cases b <;> decide
  | quadFlat => decide
  | quadStructural => decide

/-- Fail-closed decoding: every shape code `n ≥ 21` is rejected (`none`). -/
theorem AggrShapeV7.ofCode?_ge_21 {n : Nat} (hn : 21 ≤ n) : AggrShapeV7.ofCode? n = none := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => omega
  | n + 21 => rfl

theorem AggrShapeV7.code_ofCode?_some {n : Nat} {s : AggrShapeV7}
    (h : AggrShapeV7.ofCode? n = some s) : s.code = n := by
  by_cases hlt : n < 21
  · match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
      simp [AggrShapeV7.ofCode?, AggrShape.ofCode?] at h
      subst h
      rfl
  · have hge : 21 ≤ n := Nat.le_of_not_lt hlt
    rw [AggrShapeV7.ofCode?_ge_21 hge] at h
    cases h

theorem AggrShapeV7.mem_all (s : AggrShapeV7) : s ∈ AggrShapeV7.all := by
  cases s with
  | ofBase b => cases b <;> simp [AggrShapeV7.all, AggrShape.all]
  | quadFlat => simp [AggrShapeV7.all]
  | quadStructural => simp [AggrShapeV7.all]

/-! ## 2. Kernel-Checked AST Verification of `MultiStark.V7.aggregationV7` & `MultiStark.aggregateV7Program` -/

/-- Entry point name of the Pure Protocol `v7` 21-shape aggregator. -/
def ixAggrV7Entry : String := MultiStark.aggregateV7Entry

/-- Fail-closed extraction of literal match arms: returns `some arms` iff **every** arm of the
dispatch `matchValue` is a `.literal n` pattern (returns `none` if any wildcard/variable catch-all
arm is present). -/
def exprMatchExactLitArms? : Generic.Expr Nat → Option (List Nat)
  | .matchValue _ arms =>
      arms.mapM fun
        | (.literal n, _) => some n
        | _ => none
  | .letValue _ _ body => exprMatchExactLitArms? body
  | .control _ body => exprMatchExactLitArms? body
  | _ => none

/-- Fail-closed extraction of `(shapeCode, handlerCallee)` pairs from the top-level dispatch
`matchValue`: succeeds iff every arm is a literal pattern calling a handler directly. -/
def exprMatchDispatchTable? : Generic.Expr Nat → Option (List (Nat × String))
  | .matchValue _ arms =>
      arms.mapM fun
        | (.literal n, .call fnName _ _) => some (n, fnName)
        | _ => none
  | .letValue _ _ body => exprMatchDispatchTable? body
  | .control _ body => exprMatchDispatchTable? body
  | _ => none

/-- Expected `(shapeCode, handlerCallee)` dispatch table across all 21 shapes `0..20`. -/
def ixAggrV7ExpectedDispatchTable : List (Nat × String) :=
  AggrShapeV7.all.map fun s => (s.code, s.handlerName)

/-- Required calls inside `MultiStark::ix_aggr_v7` across all 21 shapes `0..20`. -/
def ixAggrV7RequiredCalls : List String :=
  [ "StarkIO::read_byte_stream"
  , "AggregationV7::aggr_pack_digest"
  , "ChallengerV7::b2m16_hash_v7"
  , "AggregationV7::aggr_wrap"
  , "AggregationV7::aggr_pair"
  , "AggregationV7::aggr_pair_structural"
  , "AggregationV7::aggr_range_leaf"
  , "AggregationV7::aggr_range_join"
  , "AggregationV7::aggr_range_root"
  , "AggregationV7::aggr_discharge_binding"
  , "AggregationV7::aggr_cross_binding"
  , "AggregationV7::aggr_catalog_join"
  , "AggregationV7::aggr_dynamic_link"
  , "AggregationV7::aggr_discharge_eval"
  , "AggregationV7::aggr_quad_v7"
  , "AggregationV7::aggr_quad_structural_v7"
  ]

/-- Required `AggregationV7` functions covering all 21 shapes (including all `k = 4` QuadJoin
Shapes `19` & `20` helpers, `A7` axiom merge, Shape `17` dynamic link, and Shape `18` eval
discharge). -/
def aggregationV7CoreFunctions : List String :=
  [ "aggr_wrap"
  , "aggr_pair"
  , "aggr_pair_structural"
  , "aggr_merge_disjoint"
  , "aggr_merge_union"
  , "aggr_difference_list"
  , "aggr_assert_axioms_merge_4"
  , "aggr_next_quad_assumption"
  , "aggr_quad_discharge_choice"
  , "aggr_assert_quad_structural_difference"
  , "aggr_read_quad_kinds"
  , "aggr_quad_v7"
  , "aggr_quad_structural_v7"
  , "aggr_range_leaf"
  , "aggr_range_join"
  , "aggr_range_root"
  , "aggr_discharge_binding"
  , "aggr_cross_binding"
  , "aggr_catalog_join"
  , "aggr_assert_same_context_base"
  , "aggr_assert_axioms_merge"
  , "aggr_parse_dynamic_link"
  , "aggr_assert_codec_arity"
  , "aggr_verify_bridge_cert"
  , "aggr_dynamic_link"
  , "aggr_parse_eval_assumption"
  , "aggr_put_u64"
  , "aggr_linked_entry_addr"
  , "aggr_assert_linked_merge"
  , "aggr_parse_eval_assumed"
  , "aggr_parse_eval_discharge_out"
  , "aggr_extract_removed_leaf"
  , "aggr_assert_packed_addr_u64s"
  , "aggr_verify_eq_check_record"
  , "aggr_discharge_eval"
  ]

/-- **Kernel-Checked AST Shape Dispatch Verification (`aggregationV7_ast_shape_dispatch_ok`):**
Verifies directly against `MultiStark.V7.aggregateV7Entry`, `MultiStark.V7.aggregationV7`, and
`MultiStark.aggregateV7Source` that:
1. `MultiStark::ix_aggr_v7` matches the exact 21 literal arms `[0, 1, ..., 20]` with **zero**
   wildcard/catch-all arm (so no shape code `≥ 21` is accepted);
2. Every shape code `0..20` dispatches directly to its exact `AggregationV7::*` handler
   (specifically `19 ↦ AggregationV7::aggr_quad_v7` and
   `20 ↦ AggregationV7::aggr_quad_structural_v7`);
3. All 35 core functions (including all Shape `19` & `20` QuadJoin helpers) are defined in
   `MultiStark.V7.aggregationV7`;
4. Every shape code `n ≥ 21` is absent from the dispatched arm list and rejected by
   `AggrShapeV7.ofCode?`;
5. `MultiStark.aggregateV7Source` contains **zero** `Blake3` module (Pure `v7` uses
   `BLAKE2b-512` + `B2M16` + `Fp^5` exclusively). -/
theorem aggregationV7_ast_shape_dispatch_ok :
    (match findModuleFunction? MultiStark.V7.aggregateV7Entry "MultiStark" "ix_aggr_v7" with
     | some fdecl => exprMatchExactLitArms? fdecl.body
     | none => none) = some (List.range 21) ∧
    (match findModuleFunction? MultiStark.aggregateV7Source "MultiStark" "ix_aggr_v7" with
     | some fdecl => exprMatchDispatchTable? fdecl.body
     | none => none) = some ixAggrV7ExpectedDispatchTable ∧
    (aggregationV7CoreFunctions.all fun fnName =>
      hasModuleFunction MultiStark.V7.aggregationV7 "AggregationV7" fnName) = true ∧
    (∀ n : Nat, 21 ≤ n → n ∉ List.range 21 ∧ AggrShapeV7.ofCode? n = none) ∧
    MultiStark.aggregateV7Source.findModule? "Blake3" = none := by
  refine ⟨by decide, by decide, by decide, ?_, by decide⟩
  intro n hn
  exact ⟨by simp [List.mem_range]; omega, AggrShapeV7.ofCode?_ge_21 hn⟩

/-- Kernel-checked pin: `AggregationV7::aggr_discharge_eval` dispatches on exact discharger tag
arms `[228, 232]` (Mode 2 `@Eq` `Claim.check` and Mode 3a `DynamicLinkStatement`). -/
theorem aggregateV7Source_discharge_eval_exact_arms :
    (match findModuleFunction? MultiStark.V7.aggregationV7 "AggregationV7" "aggr_discharge_eval" with
     | some fdecl => exprMatchExactLitArms? fdecl.body
     | none => none) = some [228, 232] := by
  decide

/-- Kernel-checked pin: `AggregationV7::aggr_verify_bridge_cert` dispatches on exact certificate
tag arms `[228, 229]` (`Check` and `CheckEnv`, validator `3`). -/
theorem aggregateV7Source_bridge_cert_exact_arms :
    (match findModuleFunction? MultiStark.V7.aggregationV7 "AggregationV7" "aggr_verify_bridge_cert" with
     | some fdecl => exprMatchExactLitArms? fdecl.body
     | none => none) = some [228, 229] := by
  decide

/-- Kernel-checked pin: `AggregationV7::aggr_parse_eval_assumed` admits only validators
`[10, 11, 12, 13, 16, 17]` with zero wildcard catch-all arm. -/
theorem aggregateV7Source_eval_assumed_exact_arms :
    (match findModuleFunction? MultiStark.V7.aggregationV7 "AggregationV7" "aggr_parse_eval_assumed" with
     | some fdecl => exprMatchExactLitArms? fdecl.body
     | none => none) = some [10, 11, 12, 13, 16, 17] := by
  decide

/-- Kernel-checked pin: dead `AggregationV7::aggr_parse_eval` is absent from `AggregationV7`. -/
theorem aggregateV7Source_parse_eval_absent :
    hasModuleFunction MultiStark.V7.aggregationV7 "AggregationV7" "aggr_parse_eval" = false := by
  decide

/-- Check the ordered limb projections, including multiplicity. A membership
test alone cannot distinguish eight projected words from sixteen. -/
private def exactDigestCalls {α : Type} (prog : Modules.Program α) (name : String)
    (expected : List String) : Bool :=
  match findModuleFunction? prog "AggregationV7" name with
  | some fd => exprCalls fd.body == expected
  | none => false

private theorem exactDigestCalls_map {α β : Type} (f : α → β) (prog : Modules.Program α)
    (name : String) (expected : List String) :
    exactDigestCalls (prog.map f) name expected = exactDigestCalls prog name expected := by
  unfold exactDigestCalls
  rw [findModuleFunction?_map]
  cases findModuleFunction? prog "AggregationV7" name with
  | none => rfl
  | some fd => simp only [Option.map_some, exprCalls_map]

private def fullDigestCalls : List String :=
  (List.replicate 8 ["Blake2b512::lo32", "Blake2b512::hi32"]).flatten

/-- AST pin predicate on any Pure Protocol `v7` 21-shape aggregator program: pins
`MultiStark::ix_aggr_v7` (all 21 shapes), `AggregationV7::aggr_quad_v7` (Shape 19),
`AggregationV7::aggr_quad_structural_v7` (Shape 20), `AggregationV7::aggr_quad_discharge_choice`,
`AggregationV7::aggr_read_quad_kinds`, `AggregationV7::aggr_assert_axioms_merge_4`,
`AggregationV7::aggr_range_{leaf,join,root}` (`GoldilocksExt5`), `AggregationV7::aggr_cross_binding`,
`AggregationV7::aggr_catalog_join`, `AggregationV7::aggr_dynamic_link` (`SystemDeserializeV7::read_system`,
`aggr_assert_codec_arity`, `aggr_verify_bridge_cert`), `AggregationV7::aggr_discharge_eval`,
and absence of `AggregationV7::aggr_parse_eval`. -/
def AggregateV7ProgramAstPinned {α : Type} (prog : Modules.Program α) : Bool :=
  fnHasCallsAndAsserts prog "MultiStark" "ix_aggr_v7" ixAggrV7RequiredCalls 3 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_read_quad_kinds"
    ["StarkIO::read_byte_stream", "aggr_read_byte", "UInt8::to_field"] 5 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_assert_axioms_merge_4"
    ["aggr_opt_address_eq", "aggr_load_optional_tree", "aggr_merge_union",
     "aggr_load_canonical_tree", "aggr_assert_same_list"] 2 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_quad_v7"
    ["aggr_read_quad_kinds", "aggr_child_check_env_digest", "aggr_parse_check_env",
     "aggr_assert_same_context_base", "aggr_assert_axioms_merge_4",
     "aggr_assert_disjoint", "aggr_merge_disjoint", "aggr_difference_list",
     "aggr_assert_disjoint_union", "aggr_assert_difference"] 1 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_quad_discharge_choice"
    ["UInt32::less_than_fields", "UInt8::less_than", "aggr_fold_path",
     "aggr_leaf_hash", "B2M16::address64_eq"] 5 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_quad_structural_v7"
    ["aggr_read_quad_kinds", "aggr_child_check_env_digest", "aggr_parse_check_env",
     "aggr_assert_same_context_base", "aggr_assert_axioms_merge_4",
     "B2M16::address64_eq", "aggr_node_hash", "aggr_assert_quad_structural_difference"] 5 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_range_leaf"
    ["aggr_load_sys_v7", "aggr_output_range_v7", "aggr_load_preamble_v7",
     "BatchVerifierV7::batch_challenges_v7", "aggr_verify_range_v7", "GoldilocksExt5::eg5_eq"] 4 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_range_join"
    ["aggr_child_range_v7", "aggr_output_range_v7", "B2M16::address64_eq",
     "GoldilocksExt5::eg5_add", "GoldilocksExt5::eg5_eq"] 6 &&
  -- Range-root checks the six batch/range conditions directly. The shared
  -- decoder checks the channel, both lengths and both entry indices.
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_range_root"
    ["BatchVerifierV7::assert_shard_count_ok_v7", "RomAdmissionV7::assert_system_rom_admission",
     "BatchVerifierV7::assert_row_budget_v7", "BatchVerifierV7::messages_acc_v7",
     "BatchVerifierV7::ext5_is_zero", "BatchVerifierV7::batch_claims", "aggr_only_claim",
     "aggr_checked_child_digest", "aggr_assert_digest"] 6 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_checked_child_digest"
    ["Lists::length", "aggr_claim_field", "aggr_claim_digest", "aggr_assert_digest"] 5 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_claim_limb"
    ["Lists::lookup", "UInt8::to_field", "aggr_pack_le4"] 1 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_assert_digest" [] 16 &&
  exactDigestCalls prog "aggr_claim_digest" (List.replicate 16 "aggr_claim_limb") &&
  exactDigestCalls prog "aggr_pack_digest" fullDigestCalls &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_cross_binding"
    ["aggr_node_hash", "aggr_opt_address_eq", "aggr_assert_axioms_merge"] 7 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_catalog_join"
    ["aggr_catalog_part", "aggr_parse_catalog", "aggr_assert_union"] 1 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_dynamic_link"
    ["SystemDeserializeV7::read_system", "aggr_verify_child_v7", "aggr_parse_dynamic_link",
     "BatchVerifierV7::assert_same_limbs", "aggr_assert_codec_arity", "aggr_verify_bridge_cert"] 3 &&
  fnHasCallsAndAsserts prog "AggregationV7" "aggr_discharge_eval"
    ["aggr_parse_eval_assumed", "aggr_parse_eval_discharge_out", "aggr_extract_removed_leaf",
     "aggr_parse_eval_assumption", "aggr_assert_axioms_merge", "aggr_verify_eq_check_record",
     "aggr_assert_packed_addr_u64s", "aggr_linked_entry_addr", "aggr_assert_linked_merge"] 20 &&
  !hasModuleFunction prog "AggregationV7" "aggr_parse_eval"

/-- Kernel-checked AST pin of `MultiStark.aggregateV7Source`. -/
theorem aggregateV7Source_ast_pinned :
    AggregateV7ProgramAstPinned MultiStark.aggregateV7Source = true := by
  decide

private theorem hasModuleFunction_map' {α β : Type} (f : α → β) (prog : Modules.Program α)
    (modName fnName : String) :
    hasModuleFunction (prog.map f) modName fnName = hasModuleFunction prog modName fnName := by
  unfold hasModuleFunction
  rw [findModuleFunction?_map]
  cases findModuleFunction? prog modName fnName <;> rfl

private theorem findModule?_u64Specialize_none (modName : String)
    (h : Aiur.Library.U64.declarations.findModule? modName = none) :
    (Aiur.Library.U64.specialize Fp MultiStark.u64_compatible_v7).findModule? modName = none := by
  unfold Aiur.Library.U64.specialize
  exact findModule?_map_none _ _ _ h

/-- None of `MultiStark`, `AggregationV7`, or `Blake3` appear in the Pure `v7` library prefix
of `MultiStark.withAggregateV7Libraries`. -/
theorem libraries_disjoint_aggregateV7 :
    let libPrefix : Modules.Program Fp :=
      Aiur.Library.U32.Goldilocks.program
        |>.append (Aiur.Library.U64.specialize Fp MultiStark.u64_compatible_v7)
        |>.append (Aiur.Library.List.declarations.toField Fp)
        |>.append (Aiur.Library.Field.declarations.toField Fp)
        |>.append (Aiur.Library.Bytes.declarations.toField Fp)
        |>.append (Aiur.Library.Option.declarations.toField Fp)
        |>.append Aiur.Library.Field.Goldilocks.program
        |>.append (Aiur.Library.Field.GoldilocksExt5.declarations.toField Fp)
        |>.append (Aiur.Library.Blake2b512.declarations.toField Fp)
    libPrefix.findModule? "MultiStark" = none ∧
    libPrefix.findModule? "AggregationV7" = none ∧
    libPrefix.findModule? "Blake3" = none := by
  have hu32 : ∀ m ∈ ["MultiStark", "AggregationV7", "Blake3"],
      Aiur.Library.U32.Goldilocks.program.findModule? m = none := by
    intro m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · rfl
    · rcases List.mem_cons.mp hm with rfl | hm
      · rfl
      · rcases List.mem_cons.mp hm with rfl | hm
        · rfl
        · cases hm
  have hu64 : Aiur.Library.U64.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.U64.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.U64.declarations.findModule? "Blake3" = none := by decide
  have hlist : Aiur.Library.List.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.List.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.List.declarations.findModule? "Blake3" = none := by decide
  have hfld : Aiur.Library.Field.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Field.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Field.declarations.findModule? "Blake3" = none := by decide
  have hbyt : Aiur.Library.Bytes.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Bytes.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Bytes.declarations.findModule? "Blake3" = none := by decide
  have hopt : Aiur.Library.Option.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Option.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Option.declarations.findModule? "Blake3" = none := by decide
  have hgl : Aiur.Library.Field.Goldilocks.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Field.Goldilocks.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Field.Goldilocks.declarations.findModule? "Blake3" = none := by decide
  have hext5 : Aiur.Library.Field.GoldilocksExt5.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Field.GoldilocksExt5.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Field.GoldilocksExt5.declarations.findModule? "Blake3" = none := by decide
  have hb2 : Aiur.Library.Blake2b512.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Blake2b512.declarations.findModule? "AggregationV7" = none ∧
      Aiur.Library.Blake2b512.declarations.findModule? "Blake3" = none := by decide
  refine ⟨?_, ?_, ?_⟩
  · apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hb2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hext5.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hgl.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hopt.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hbyt.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hfld.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hlist.1)
    exact findModule?_append_none _ _ _ (hu32 "MultiStark" (by simp))
      (findModule?_u64Specialize_none _ hu64.1)
  · apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hb2.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hext5.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hgl.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hopt.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hbyt.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hfld.2.1)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hlist.2.1)
    exact findModule?_append_none _ _ _ (hu32 "AggregationV7" (by simp))
      (findModule?_u64Specialize_none _ hu64.2.1)
  · apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hb2.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hext5.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hgl.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hopt.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hbyt.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hfld.2.2)
    apply findModule?_append_none _ _ _ ?_ (findModule?_map_none _ _ _ hlist.2.2)
    exact findModule?_append_none _ _ _ (hu32 "Blake3" (by simp))
      (findModule?_u64Specialize_none _ hu64.2.2)

/-- Pure Protocol `v7` deployed `MultiStark.aggregateV7Program` contains **zero** `Blake3` module. -/
theorem aggregateV7Program_no_blake3 :
    MultiStark.aggregateV7Program.findModule? "Blake3" = none := by
  unfold MultiStark.aggregateV7Program MultiStark.withAggregateV7Libraries
  apply findModule?_append_none _ _ _ libraries_disjoint_aggregateV7.2.2
  exact findModule?_map_none _ _ _ aggregationV7_ast_shape_dispatch_ok.2.2.2.2

/-- Kernel-checked AST pin lifted to the deployed Goldilocks `MultiStark.aggregateV7Program`. -/
theorem aggregateV7Program_ast_pinned :
    AggregateV7ProgramAstPinned MultiStark.aggregateV7Program = true := by
  have hdisj := libraries_disjoint_aggregateV7
  unfold MultiStark.aggregateV7Program MultiStark.withAggregateV7Libraries AggregateV7ProgramAstPinned
  unfold fnHasCallsAndAsserts hasModuleFunction exactDigestCalls
  rw [findModuleFunction?_append_right _ _ "MultiStark" _ hdisj.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "AggregationV7" _ hdisj.2.1]
  have hsrc := aggregateV7Source_ast_pinned
  unfold AggregateV7ProgramAstPinned fnHasCallsAndAsserts hasModuleFunction exactDigestCalls at hsrc
  have h1 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "MultiStark" "ix_aggr_v7" ixAggrV7RequiredCalls 3
  have h2 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_read_quad_kinds"
    ["StarkIO::read_byte_stream", "aggr_read_byte", "UInt8::to_field"] 5
  have h3 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_assert_axioms_merge_4"
    ["aggr_opt_address_eq", "aggr_load_optional_tree", "aggr_merge_union",
     "aggr_load_canonical_tree", "aggr_assert_same_list"] 2
  have h4 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_quad_v7"
    ["aggr_read_quad_kinds", "aggr_child_check_env_digest", "aggr_parse_check_env",
     "aggr_assert_same_context_base", "aggr_assert_axioms_merge_4",
     "aggr_assert_disjoint", "aggr_merge_disjoint", "aggr_difference_list",
     "aggr_assert_disjoint_union", "aggr_assert_difference"] 1
  have h5 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_quad_discharge_choice"
    ["UInt32::less_than_fields", "UInt8::less_than", "aggr_fold_path",
     "aggr_leaf_hash", "B2M16::address64_eq"] 5
  have h6 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_quad_structural_v7"
    ["aggr_read_quad_kinds", "aggr_child_check_env_digest", "aggr_parse_check_env",
     "aggr_assert_same_context_base", "aggr_assert_axioms_merge_4",
     "B2M16::address64_eq", "aggr_node_hash", "aggr_assert_quad_structural_difference"] 5
  have h7 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_range_leaf"
    ["aggr_load_sys_v7", "aggr_output_range_v7", "aggr_load_preamble_v7",
     "BatchVerifierV7::batch_challenges_v7", "aggr_verify_range_v7", "GoldilocksExt5::eg5_eq"] 4
  have h8 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_range_join"
    ["aggr_child_range_v7", "aggr_output_range_v7", "B2M16::address64_eq",
     "GoldilocksExt5::eg5_add", "GoldilocksExt5::eg5_eq"] 6
  have h9 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_range_root"
    ["BatchVerifierV7::assert_shard_count_ok_v7", "RomAdmissionV7::assert_system_rom_admission",
     "BatchVerifierV7::assert_row_budget_v7", "BatchVerifierV7::messages_acc_v7",
     "BatchVerifierV7::ext5_is_zero", "BatchVerifierV7::batch_claims", "aggr_only_claim",
     "aggr_checked_child_digest", "aggr_assert_digest"] 6
  have hChild := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_checked_child_digest"
    ["Lists::length", "aggr_claim_field", "aggr_claim_digest", "aggr_assert_digest"] 5
  have hLimb := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_claim_limb" ["Lists::lookup", "UInt8::to_field", "aggr_pack_le4"] 1
  have hAssert := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_assert_digest" [] 16
  have hRead := exactDigestCalls_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "aggr_claim_digest" (List.replicate 16 "aggr_claim_limb")
  have hPack := exactDigestCalls_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "aggr_pack_digest" fullDigestCalls
  have h10 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_cross_binding"
    ["aggr_node_hash", "aggr_opt_address_eq", "aggr_assert_axioms_merge"] 7
  have h11 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_catalog_join"
    ["aggr_catalog_part", "aggr_parse_catalog", "aggr_assert_union"] 1
  have h12 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_dynamic_link"
    ["SystemDeserializeV7::read_system", "aggr_verify_child_v7", "aggr_parse_dynamic_link",
     "BatchVerifierV7::assert_same_limbs", "aggr_assert_codec_arity", "aggr_verify_bridge_cert"] 3
  have h13 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_discharge_eval"
    ["aggr_parse_eval_assumed", "aggr_parse_eval_discharge_out", "aggr_extract_removed_leaf",
     "aggr_parse_eval_assumption", "aggr_assert_axioms_merge", "aggr_verify_eq_check_record",
     "aggr_assert_packed_addr_u64s", "aggr_linked_entry_addr", "aggr_assert_linked_merge"] 20
  have h14 := hasModuleFunction_map' (Nat.cast : Nat → Fp) MultiStark.aggregateV7Source
    "AggregationV7" "aggr_parse_eval"
  unfold fnHasCallsAndAsserts at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
  unfold fnHasCallsAndAsserts at hChild hLimb hAssert
  unfold exactDigestCalls at hRead hPack
  unfold hasModuleFunction at h14
  unfold Modules.Program.toField
  rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, hChild, hLimb, hAssert, hRead, hPack, h10, h11, h12, h13, h14]
  exact hsrc

/-! ## 3. Quintic Goldilocks Extension (`Fp5Model`) Range Telescoping (Shapes `10–12`) -/

/-- Additive `ResidualMonoid` over the Pure Protocol `v7` quintic Goldilocks extension field
`Fp5Model = Fp[X]/(X^5 - 3)` (`|Fp5Model| = p^5 ≈ 2^320`). -/
def fp5ResidualMonoid : _root_.Aggr.ResidualMonoid Fp5Model where
  zero := 0
  add := (· + ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero

/-- **Binary Range Telescoping in `Fp5Model` (`aggr_range_telescoping_v7`, Shapes `10–12`):**
Combining adjacent shard ranges `[lo, mid)` and `[mid, hi)` by `GoldilocksExt5::eg5_add`
produces the exact partial sum over `[lo, hi)`. -/
theorem aggr_range_telescoping_v7 (f : Nat → Fp5Model) {lo mid hi : Nat}
    (h1 : lo ≤ mid) (h2 : mid ≤ hi) :
    rangeSum fp5ResidualMonoid f lo mid + rangeSum fp5ResidualMonoid f mid hi =
      rangeSum fp5ResidualMonoid f lo hi :=
  rangeSum_append fp5ResidualMonoid f h1 h2

/-- **4-Way Contiguous Range Telescoping in `Fp5Model` (`[a, b) + [b, c) + [c, d) + [d, e) = [a, e)`):**
Both left-nested `(((ab + bc) + cd) + de)` and balanced `((ab + bc) + (cd + de))` equal the exact
range sum over `[a, e)`. -/
theorem aggr_range_telescoping_v7_quad (f : Nat → Fp5Model) {a b c d e : Nat}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hde : d ≤ e) :
    (((rangeSum fp5ResidualMonoid f a b + rangeSum fp5ResidualMonoid f b c) +
      rangeSum fp5ResidualMonoid f c d) + rangeSum fp5ResidualMonoid f d e =
      rangeSum fp5ResidualMonoid f a e) ∧
    ((rangeSum fp5ResidualMonoid f a b + rangeSum fp5ResidualMonoid f b c) +
      (rangeSum fp5ResidualMonoid f c d + rangeSum fp5ResidualMonoid f d e) =
      rangeSum fp5ResidualMonoid f a e) := by
  have hac : a ≤ c := Nat.le_trans hab hbc
  have had : a ≤ d := Nat.le_trans hac hcd
  have hce : c ≤ e := Nat.le_trans hcd hde
  constructor
  · rw [aggr_range_telescoping_v7 f hab hbc,
        aggr_range_telescoping_v7 f hac hcd,
        aggr_range_telescoping_v7 f had hde]
  · rw [aggr_range_telescoping_v7 f hab hbc,
        aggr_range_telescoping_v7 f hcd hde,
        aggr_range_telescoping_v7 f hac hce]

/-! ## 4. `k = 4` QuadJoin Relations (Shapes `19` & `20`), Associativity, & Structural Merkle Discharge -/

/-- 4-way `A7` user-axiom union relation verified by `AggregationV7::aggr_assert_axioms_merge_4`:
`AxOut = Ax0 ∪ Ax1 ∪ Ax2 ∪ Ax3`. -/
def AxiomMergeRel4 {β : Type} (Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop) : Prop :=
  ∀ a, AxOut a ↔ Ax0 a ∨ Ax1 a ∨ Ax2 a ∨ Ax3 a

theorem AxiomMergeRel4.sub0 {β : Type} {Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop}
    (h : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) {a : β} (ha : Ax0 a) : AxOut a :=
  (h a).mpr (Or.inl ha)

theorem AxiomMergeRel4.sub1 {β : Type} {Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop}
    (h : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) {a : β} (ha : Ax1 a) : AxOut a :=
  (h a).mpr (Or.inr (Or.inl ha))

theorem AxiomMergeRel4.sub2 {β : Type} {Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop}
    (h : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) {a : β} (ha : Ax2 a) : AxOut a :=
  (h a).mpr (Or.inr (Or.inr (Or.inl ha)))

theorem AxiomMergeRel4.sub3 {β : Type} {Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop}
    (h : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) {a : β} (ha : Ax3 a) : AxOut a :=
  (h a).mpr (Or.inr (Or.inr (Or.inr ha)))

/-- Equivalence between 4-way `AxiomMergeRel4` and 3 left-nested binary `AxiomMergeRel` merges. -/
theorem axiomMergeRel4_iff_three_left {β : Type} (Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop) :
    AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut ↔
      ∃ Ax01 Ax012,
        AxiomMergeRel Ax0 Ax1 Ax01 ∧
        AxiomMergeRel Ax01 Ax2 Ax012 ∧
        AxiomMergeRel Ax012 Ax3 AxOut := by
  constructor
  · intro h
    refine ⟨fun a => Ax0 a ∨ Ax1 a, fun a => (Ax0 a ∨ Ax1 a) ∨ Ax2 a,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun a => ?_⟩
    rw [h a]
    tauto
  · rintro ⟨Ax01, Ax012, h01, h012, h0123⟩ a
    rw [h0123 a, h012 a, h01 a]
    tauto

/-- Equivalence between 4-way `AxiomMergeRel4` and balanced 2-level binary `AxiomMergeRel` merges
(matching `aggr_assert_axioms_merge_4`'s `aggr_merge_union(aggr_merge_union(l0, l1), aggr_merge_union(l2, l3))`). -/
theorem axiomMergeRel4_iff_balanced {β : Type} (Ax0 Ax1 Ax2 Ax3 AxOut : β → Prop) :
    AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut ↔
      ∃ Ax01 Ax23,
        AxiomMergeRel Ax0 Ax1 Ax01 ∧
        AxiomMergeRel Ax2 Ax3 Ax23 ∧
        AxiomMergeRel Ax01 Ax23 AxOut := by
  constructor
  · intro h
    refine ⟨fun a => Ax0 a ∨ Ax1 a, fun a => Ax2 a ∨ Ax3 a,
      fun _ => Iff.rfl, fun _ => Iff.rfl, fun a => ?_⟩
    rw [h a]
    tauto
  · rintro ⟨Ax01, Ax23, h01, h23, h0123⟩ a
    rw [h0123 a, h01 a, h23 a]
    tauto

/-- **Unidirectional 4-way DAG-ordered discharge relation (`QuadJoinRel`, Shapes `19` & `20`):**
Models the left-to-right assumption discharge discipline across 4 ordered `CheckEnv` children
`(S0, A0), (S1, A1), (S2, A2), (S3, A3) ↦ (Sout, Aout)`:
- `Sout = S0 ∪ S1 ∪ S2 ∪ S3`;
- `A0 ⊆ Aout` (child 0 assumptions are never discharged);
- `A1 \ Aout ⊆ S0` (child 1 assumptions discharged only by child 0);
- `A2 \ Aout ⊆ S0 ∪ S1` (child 2 assumptions discharged only by children 0..1);
- `A3 \ Aout ⊆ S0 ∪ S1 ∪ S2` (child 3 assumptions discharged only by children 0..2);
- `Aout ⊆ A0 ∪ A1 ∪ A2 ∪ A3`. -/
structure QuadJoinRel {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) : Prop where
  subjects_iff : ∀ x, Sout x ↔ S0 x ∨ S1 x ∨ S2 x ∨ S3 x
  a0_preserved : ∀ x, A0 x → Aout x
  discharge_1 : ∀ x, A1 x → ¬ Aout x → S0 x
  discharge_2 : ∀ x, A2 x → ¬ Aout x → S0 x ∨ S1 x
  discharge_3 : ∀ x, A3 x → ¬ Aout x → S0 x ∨ S1 x ∨ S2 x
  assumptions_sub : ∀ x, Aout x → A0 x ∨ A1 x ∨ A2 x ∨ A3 x

/-- **Shape `19` Flat 4-Child QuadJoin Relation (`QuadFlatJoinRel`, `AggregationV7::aggr_quad_v7`):**
Extends `QuadJoinRel` with pairwise disjointness across all four child subject sets
(`aggr_merge_disjoint(s0, s1)`, `aggr_merge_disjoint(s2, s3)`, `aggr_assert_disjoint_union(s01, s23, out)`). -/
structure QuadFlatJoinRel {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) extends
    QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout where
  disjoint_01 : ∀ x, S0 x → ¬ S1 x
  disjoint_02 : ∀ x, S0 x → ¬ S2 x
  disjoint_03 : ∀ x, S0 x → ¬ S3 x
  disjoint_12 : ∀ x, S1 x → ¬ S2 x
  disjoint_13 : ∀ x, S1 x → ¬ S3 x
  disjoint_23 : ∀ x, S2 x → ¬ S3 x

/-- **Shape `20` Structural 4-Child QuadJoin Relation (`QuadStructuralJoinRel`,
`AggregationV7::aggr_quad_structural_v7`):**
Unidirectional 4-way structural Merkle discharge relation; just like Shapes `6..9`
(`StructuralJoinRel`), duplicate subject ownership across `S0..S3` is permitted and harmless. -/
structure QuadStructuralJoinRel {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) extends
    QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout

/-- **Exact Associativity Iff (Left-Nested 3 Consecutive Binary Joins):**
`QuadJoinRel` holds iff there exist intermediate `(S01, A01)` and `(S012, A012)` satisfying
3 consecutive binary `JoinRel`s: `join (join (join c0 c1) c2) c3`. -/
theorem quadJoinRel_iff_three_left_joins {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) :
    QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout ↔
      ∃ S01 A01 S012 A012,
        JoinRel S0 A0 S1 A1 S01 A01 ∧
        JoinRel S01 A01 S2 A2 S012 A012 ∧
        JoinRel S012 A012 S3 A3 Sout Aout := by
  constructor
  · intro hQ
    let S01 : α → Prop := fun x => S0 x ∨ S1 x
    let A01 : α → Prop := fun x => A0 x ∨ (A1 x ∧ Aout x)
    let S012 : α → Prop := fun x => S01 x ∨ S2 x
    let A012 : α → Prop := fun x => A01 x ∨ (A2 x ∧ Aout x)
    refine ⟨S01, A01, S012, A012, ?_, ?_, ?_⟩
    · exact
        { subjects_iff := fun _ => Iff.rfl
          left_preserved := fun _ h => Or.inl h
          discharge_right := fun x hA1 hNotA01 => by
            have hNotOut : ¬ Aout x := fun hOut => hNotA01 (Or.inr ⟨hA1, hOut⟩)
            exact hQ.discharge_1 x hA1 hNotOut
          assumptions_sub := fun _ h => h.elim Or.inl (fun h1 => Or.inr h1.1) }
    · exact
        { subjects_iff := fun _ => Iff.rfl
          left_preserved := fun _ h => Or.inl h
          discharge_right := fun x hA2 hNotA012 => by
            have hNotOut : ¬ Aout x := fun hOut => hNotA012 (Or.inr ⟨hA2, hOut⟩)
            exact hQ.discharge_2 x hA2 hNotOut
          assumptions_sub := fun _ h => h.elim Or.inl (fun h2 => Or.inr h2.1) }
    · exact
        { subjects_iff := fun x => by
            rw [hQ.subjects_iff x]
            dsimp [S012, S01]
            tauto
          left_preserved := fun x hA012 => by
            rcases hA012 with (hA0 | ⟨_, hOut⟩) | ⟨_, hOut⟩
            · exact hQ.a0_preserved x hA0
            · exact hOut
            · exact hOut
          discharge_right := fun x hA3 hNotOut => by
            rcases hQ.discharge_3 x hA3 hNotOut with h0 | h1 | h2
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr h1)
            · exact Or.inr h2
          assumptions_sub := fun x hOut => by
            rcases hQ.assumptions_sub x hOut with h0 | h1 | h2 | h3
            · exact Or.inl (Or.inl (Or.inl h0))
            · exact Or.inl (Or.inl (Or.inr ⟨h1, hOut⟩))
            · exact Or.inl (Or.inr ⟨h2, hOut⟩)
            · exact Or.inr h3 }
  · rintro ⟨S01, A01, S012, A012, h01, h012, h0123⟩
    exact
      { subjects_iff := fun x => by
          rw [h0123.subjects_iff x, h012.subjects_iff x, h01.subjects_iff x]
          tauto
        a0_preserved := fun x hA0 =>
          h0123.left_preserved x (h012.left_preserved x (h01.left_preserved x hA0))
        discharge_1 := fun x hA1 hNotOut =>
          h01.discharge_right x hA1 (fun hA01 =>
            hNotOut (h0123.left_preserved x (h012.left_preserved x hA01)))
        discharge_2 := fun x hA2 hNotOut =>
          (h01.subjects_iff x).mp (h012.discharge_right x hA2 (fun hA012 =>
            hNotOut (h0123.left_preserved x hA012)))
        discharge_3 := fun x hA3 hNotOut => by
          have hS012 := h0123.discharge_right x hA3 hNotOut
          rcases (h012.subjects_iff x).mp hS012 with hS01 | hS2
          · rcases (h01.subjects_iff x).mp hS01 with hS0 | hS1
            · exact Or.inl hS0
            · exact Or.inr (Or.inl hS1)
          · exact Or.inr (Or.inr hS2)
        assumptions_sub := fun x hOut => by
          rcases h0123.assumptions_sub x hOut with hA012 | hA3
          · rcases h012.assumptions_sub x hA012 with hA01 | hA2
            · rcases h01.assumptions_sub x hA01 with hA0 | hA1
              · exact Or.inl hA0
              · exact Or.inr (Or.inl hA1)
            · exact Or.inr (Or.inr (Or.inl hA2))
          · exact Or.inr (Or.inr (Or.inr hA3)) }

/-- **Exact Associativity Iff (Balanced 2-Level Binary Joins `((c0 + c1) + (c2 + c3))`):**
`QuadJoinRel` holds iff there exist intermediate `(S01, A01)` and `(S23, A23)` satisfying
balanced binary `JoinRel`s `join (join c0 c1) (join c2 c3)` — matching both `aggr_quad_v7`'s
`(s01, a01), (s23, a23)` decomposition and `aggr_quad_structural_v7`'s balanced Merkle root
`node_hash(node_hash(r0, r1), node_hash(r2, r3))`. -/
theorem quadJoinRel_iff_balanced_joins {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) :
    QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout ↔
      ∃ S01 A01 S23 A23,
        JoinRel S0 A0 S1 A1 S01 A01 ∧
        JoinRel S2 A2 S3 A3 S23 A23 ∧
        JoinRel S01 A01 S23 A23 Sout Aout := by
  constructor
  · intro hQ
    let S01 : α → Prop := fun x => S0 x ∨ S1 x
    let A01 : α → Prop := fun x => A0 x ∨ (A1 x ∧ Aout x)
    let S23 : α → Prop := fun x => S2 x ∨ S3 x
    let A23 : α → Prop := fun x => A2 x ∨ (A3 x ∧ (Aout x ∨ S0 x ∨ S1 x))
    refine ⟨S01, A01, S23, A23, ?_, ?_, ?_⟩
    · exact
        { subjects_iff := fun _ => Iff.rfl
          left_preserved := fun _ h => Or.inl h
          discharge_right := fun x hA1 hNotA01 =>
            hQ.discharge_1 x hA1 (fun hOut => hNotA01 (Or.inr ⟨hA1, hOut⟩))
          assumptions_sub := fun _ h => h.elim Or.inl (fun h1 => Or.inr h1.1) }
    · exact
        { subjects_iff := fun _ => Iff.rfl
          left_preserved := fun _ h => Or.inl h
          discharge_right := fun x hA3 hNotA23 => by
            have hNotOut : ¬ Aout x := fun hOut => hNotA23 (Or.inr ⟨hA3, Or.inl hOut⟩)
            have hNotS0 : ¬ S0 x := fun hS0 => hNotA23 (Or.inr ⟨hA3, Or.inr (Or.inl hS0)⟩)
            have hNotS1 : ¬ S1 x := fun hS1 => hNotA23 (Or.inr ⟨hA3, Or.inr (Or.inr hS1)⟩)
            rcases hQ.discharge_3 x hA3 hNotOut with hS0 | hS1 | hS2
            · exact absurd hS0 hNotS0
            · exact absurd hS1 hNotS1
            · exact hS2
          assumptions_sub := fun _ h => h.elim Or.inl (fun h3 => Or.inr h3.1) }
    · exact
        { subjects_iff := fun x => by
            rw [hQ.subjects_iff x]
            dsimp [S01, S23]
            tauto
          left_preserved := fun x hA01 =>
            hA01.elim (hQ.a0_preserved x) (fun h1 => h1.2)
          discharge_right := fun x hA23 hNotOut => by
            rcases hA23 with hA2 | ⟨_, hOutOrS01⟩
            · exact hQ.discharge_2 x hA2 hNotOut
            · rcases hOutOrS01 with hOut | hS01
              · exact absurd hOut hNotOut
              · exact hS01
          assumptions_sub := fun x hOut => by
            rcases hQ.assumptions_sub x hOut with h0 | h1 | h2 | h3
            · exact Or.inl (Or.inl h0)
            · exact Or.inl (Or.inr ⟨h1, hOut⟩)
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr ⟨h3, Or.inl hOut⟩) }
  · rintro ⟨S01, A01, S23, A23, h01, h23, h0123⟩
    exact
      { subjects_iff := fun x => by
          rw [h0123.subjects_iff x, h01.subjects_iff x, h23.subjects_iff x]
          tauto
        a0_preserved := fun x hA0 => h0123.left_preserved x (h01.left_preserved x hA0)
        discharge_1 := fun x hA1 hNotOut =>
          h01.discharge_right x hA1 (fun hA01 => hNotOut (h0123.left_preserved x hA01))
        discharge_2 := fun x hA2 hNotOut =>
          (h01.subjects_iff x).mp (h0123.discharge_right x (h23.left_preserved x hA2) hNotOut)
        discharge_3 := fun x hA3 hNotOut => by
          by_cases hA23 : A23 x
          · rcases (h01.subjects_iff x).mp (h0123.discharge_right x hA23 hNotOut) with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · exact Or.inr (Or.inr (h23.discharge_right x hA3 hA23))
        assumptions_sub := fun x hOut => by
          rcases h0123.assumptions_sub x hOut with hA01 | hA23
          · rcases h01.assumptions_sub x hA01 with hA0 | hA1
            · exact Or.inl hA0
            · exact Or.inr (Or.inl hA1)
          · rcases h23.assumptions_sub x hA23 with hA2 | hA3
            · exact Or.inr (Or.inr (Or.inl hA2))
            · exact Or.inr (Or.inr (Or.inr hA3)) }

/-- Exact structural left-nested equivalence for Shape `20` (`QuadStructuralJoinRel`). -/
theorem quadStructuralJoinRel_iff_three_left_joins {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) :
    QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout ↔
      ∃ S01 A01 S012 A012,
        StructuralJoinRel S0 A0 S1 A1 S01 A01 ∧
        StructuralJoinRel S01 A01 S2 A2 S012 A012 ∧
        StructuralJoinRel S012 A012 S3 A3 Sout Aout := by
  constructor
  · intro hQ
    obtain ⟨S01, A01, S012, A012, h01, h012, h0123⟩ :=
      (quadJoinRel_iff_three_left_joins S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout).mp hQ.toQuadJoinRel
    exact ⟨S01, A01, S012, A012, ⟨h01⟩, ⟨h012⟩, ⟨h0123⟩⟩
  · rintro ⟨S01, A01, S012, A012, h01, h012, h0123⟩
    exact ⟨(quadJoinRel_iff_three_left_joins S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout).mpr
      ⟨S01, A01, S012, A012, h01.toJoinRel, h012.toJoinRel, h0123.toJoinRel⟩⟩

/-- Exact structural balanced equivalence for Shape `20` (`QuadStructuralJoinRel`). -/
theorem quadStructuralJoinRel_iff_balanced_joins {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop) :
    QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout ↔
      ∃ S01 A01 S23 A23,
        StructuralJoinRel S0 A0 S1 A1 S01 A01 ∧
        StructuralJoinRel S2 A2 S3 A3 S23 A23 ∧
        StructuralJoinRel S01 A01 S23 A23 Sout Aout := by
  constructor
  · intro hQ
    obtain ⟨S01, A01, S23, A23, h01, h23, h0123⟩ :=
      (quadJoinRel_iff_balanced_joins S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout).mp hQ.toQuadJoinRel
    exact ⟨S01, A01, S23, A23, ⟨h01⟩, ⟨h23⟩, ⟨h0123⟩⟩
  · rintro ⟨S01, A01, S23, A23, h01, h23, h0123⟩
    exact ⟨(quadJoinRel_iff_balanced_joins S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout).mpr
      ⟨S01, A01, S23, A23, h01.toJoinRel, h23.toJoinRel, h0123.toJoinRel⟩⟩

/-- Canonical unidirectional binary set-discharge operator `(SL ∪ SR, AL ∪ (AR \ SL))`
matching `aggr_pair` and `aggr_difference_list`. -/
def canonicalBinJoin {α : Type} (cL cR : (α → Prop) × (α → Prop)) : (α → Prop) × (α → Prop) :=
  (fun x => cL.1 x ∨ cR.1 x, fun x => cL.2 x ∨ (cR.2 x ∧ ¬ cL.1 x))

/-- **Canonical Flat Quad Difference Associativity (`canonicalBinJoin_quad_assoc`):**
Both `(((c0 + c1) + c2) + c3)` and `((c0 + c1) + (c2 + c3))` compute the exact same subject union
`S0 ∪ S1 ∪ S2 ∪ S3` and exact same assumption difference
`A0 ∪ (A1 \ S0) ∪ (A2 \ (S0 ∪ S1)) ∪ (A3 \ (S0 ∪ S1 ∪ S2))`, matching `aggr_quad_v7` bit-for-bit. -/
theorem canonicalBinJoin_quad_assoc {α : Type}
    (c0 c1 c2 c3 : (α → Prop) × (α → Prop)) :
    let left3 := canonicalBinJoin (canonicalBinJoin (canonicalBinJoin c0 c1) c2) c3
    let bal2 := canonicalBinJoin (canonicalBinJoin c0 c1) (canonicalBinJoin c2 c3)
    (∀ x, left3.1 x ↔ bal2.1 x) ∧
    (∀ x, left3.2 x ↔ bal2.2 x) ∧
    (∀ x, bal2.1 x ↔ c0.1 x ∨ c1.1 x ∨ c2.1 x ∨ c3.1 x) ∧
    (∀ x, bal2.2 x ↔
      c0.2 x ∨ (c1.2 x ∧ ¬ c0.1 x) ∨
      (c2.2 x ∧ ¬ c0.1 x ∧ ¬ c1.1 x) ∨
      (c3.2 x ∧ ¬ c0.1 x ∧ ¬ c1.1 x ∧ ¬ c2.1 x)) := by
  dsimp only [canonicalBinJoin]
  refine ⟨fun _ => by tauto, fun _ => by tauto, fun _ => by tauto, fun _ => by tauto⟩

/-- The canonical balanced quad difference `((c0 + c1) + (c2 + c3))` satisfies `QuadJoinRel`
unconditionally (even when subject sets overlap, as permitted in Shape `20`). -/
theorem canonicalBinJoin_quadJoinRel {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 : α → Prop) :
    let out := canonicalBinJoin (canonicalBinJoin (S0, A0) (S1, A1))
                                (canonicalBinJoin (S2, A2) (S3, A3))
    QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 out.1 out.2 := by
  have hAssoc := canonicalBinJoin_quad_assoc (S0, A0) (S1, A1) (S2, A2) (S3, A3)
  exact
    { subjects_iff := hAssoc.2.2.1
      a0_preserved := fun x h => (hAssoc.2.2.2 x).mpr (Or.inl h)
      discharge_1 := fun x h1 hNot => by
        by_contra hNotS0
        exact hNot ((hAssoc.2.2.2 x).mpr (Or.inr (Or.inl ⟨h1, hNotS0⟩)))
      discharge_2 := fun x h2 hNot => by
        by_contra hNotS01
        have hNotS0 : ¬ S0 x := fun h => hNotS01 (Or.inl h)
        have hNotS1 : ¬ S1 x := fun h => hNotS01 (Or.inr h)
        exact hNot ((hAssoc.2.2.2 x).mpr (Or.inr (Or.inr (Or.inl ⟨h2, hNotS0, hNotS1⟩))))
      discharge_3 := fun x h3 hNot => by
        by_contra hNotS012
        have hNotS0 : ¬ S0 x := fun h => hNotS012 (Or.inl h)
        have hNotS1 : ¬ S1 x := fun h => hNotS012 (Or.inr (Or.inl h))
        have hNotS2 : ¬ S2 x := fun h => hNotS012 (Or.inr (Or.inr h))
        exact hNot ((hAssoc.2.2.2 x).mpr
          (Or.inr (Or.inr (Or.inr ⟨h3, hNotS0, hNotS1, hNotS2⟩))))
      assumptions_sub := fun x hOut => by
        rcases (hAssoc.2.2.2 x).mp hOut with h0 | ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl h1)
        · exact Or.inr (Or.inr (Or.inl h2))
        · exact Or.inr (Or.inr (Or.inr h3)) }

/-- **Shape `20` duplicate-ownership harmlessness:** even when `S0..S3` overlap, the canonical
unidirectional difference satisfies `QuadStructuralJoinRel`. -/
theorem quadStructuralJoinRel_duplicate_ownership_ok {α : Type}
    (S0 A0 S1 A1 S2 A2 S3 A3 : α → Prop) :
    let out := canonicalBinJoin (canonicalBinJoin (S0, A0) (S1, A1))
                                (canonicalBinJoin (S2, A2) (S3, A3))
    QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 out.1 out.2 :=
  ⟨canonicalBinJoin_quadJoinRel S0 A0 S1 A1 S2 A2 S3 A3⟩

/-- Target child subject root selected by `target ∈ {0, 1, 2}` in `aggr_quad_discharge_choice`. -/
def quadTargetRoot (target : Nat) (r0 r1 r2 : Address) : Address :=
  match target with
  | 0 => r0
  | 1 => r1
  | _ => r2

/-- **Shape `20` Structural Merkle Discharge Witness (`QuadStructuralDischargeWitness`):**
Exact model of `AggregationV7::aggr_quad_discharge_choice` (`AggregationV7.lean:992-1021`):
- `firstIdx < 4`: smallest child index containing `candidate` (computed by `aggr_next_quad_assumption`);
- `target < firstIdx` and `target < 3`: strictly earlier target child `∈ {0, 1, 2}`;
- `steps.length ≤ 64`: `0 ≤ count ≤ 64` steps (`count = 0` permitted for a singleton subject root);
- every step side is `0` or `1`;
- `foldMerklePath nodeHash (leafHash candidate) steps` equals `quadTargetRoot target r0 r1 r2`. -/
structure QuadStructuralDischargeWitness
    (leafHash : Address → Address) (nodeHash : Address → Address → Address)
    (candidate : Address) (firstIdx : Nat) (r0 r1 r2 : Address) where
  target : Nat
  steps : List MerkleStep
  firstIdx_lt : firstIdx < 4
  target_lt_first : target < firstIdx
  target_lt_3 : target < 3
  len_le : steps.length ≤ 64
  sides_ok : ∀ s ∈ steps, s.side = 0 ∨ s.side = 1
  reaches_target :
    foldMerklePath nodeHash (leafHash candidate) steps = quadTargetRoot target r0 r1 r2

/-- **Shape `20` Merkle Discharge Refines `QuadStructuralJoinRel`:**
Whenever `foldMerklePath` soundness certifies membership in `S0` (for `r0`), `S1` (for `r1`), and
`S2` (for `r2`), any Shape `20` step whose discharged assumptions from `A1`, `A2`, `A3` carry valid
`QuadStructuralDischargeWitness`es at their respective `firstIdx` satisfies `QuadStructuralJoinRel`. -/
theorem quadStructuralJoinRel_of_merkleDischarge
    {leafHash : Address → Address} {nodeHash : Address → Address → Address}
    {r0 r1 r2 : Address} {S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : Address → Prop}
    (hSound0 : ∀ cand steps, foldMerklePath nodeHash (leafHash cand) steps = r0 → S0 cand)
    (hSound1 : ∀ cand steps, foldMerklePath nodeHash (leafHash cand) steps = r1 → S1 cand)
    (hSound2 : ∀ cand steps, foldMerklePath nodeHash (leafHash cand) steps = r2 → S2 cand)
    (hSubj : ∀ x, Sout x ↔ S0 x ∨ S1 x ∨ S2 x ∨ S3 x)
    (hA0Pres : ∀ x, A0 x → Aout x)
    (hAsmSub : ∀ x, Aout x → A0 x ∨ A1 x ∨ A2 x ∨ A3 x)
    (hDis1 : ∀ x, A1 x → ¬ Aout x →
      Nonempty (QuadStructuralDischargeWitness leafHash nodeHash x 1 r0 r1 r2))
    (hDis2 : ∀ x, A2 x → ¬ Aout x →
      Nonempty (QuadStructuralDischargeWitness leafHash nodeHash x 2 r0 r1 r2))
    (hDis3 : ∀ x, A3 x → ¬ Aout x →
      Nonempty (QuadStructuralDischargeWitness leafHash nodeHash x 3 r0 r1 r2)) :
    QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout where
  subjects_iff := hSubj
  a0_preserved := hA0Pres
  discharge_1 x hA1 hNotOut := by
    obtain ⟨w⟩ := hDis1 x hA1 hNotOut
    have ht0 : w.target = 0 := by have := w.target_lt_first; omega
    have hr := w.reaches_target
    rw [ht0] at hr
    exact hSound0 x w.steps hr
  discharge_2 x hA2 hNotOut := by
    obtain ⟨w⟩ := hDis2 x hA2 hNotOut
    have ht01 : w.target = 0 ∨ w.target = 1 := by have := w.target_lt_first; omega
    rcases ht01 with ht0 | ht1
    · have hr := w.reaches_target; rw [ht0] at hr
      exact Or.inl (hSound0 x w.steps hr)
    · have hr := w.reaches_target; rw [ht1] at hr
      exact Or.inr (hSound1 x w.steps hr)
  discharge_3 x hA3 hNotOut := by
    obtain ⟨w⟩ := hDis3 x hA3 hNotOut
    have ht012 : w.target = 0 ∨ w.target = 1 ∨ w.target = 2 := by
      have := w.target_lt_first; omega
    rcases ht012 with ht0 | ht1 | ht2
    · have hr := w.reaches_target; rw [ht0] at hr
      exact Or.inl (hSound0 x w.steps hr)
    · have hr := w.reaches_target; rw [ht1] at hr
      exact Or.inr (Or.inl (hSound1 x w.steps hr))
    · have hr := w.reaches_target; rw [ht2] at hr
      exact Or.inr (Or.inr (hSound2 x w.steps hr))
  assumptions_sub := hAsmSub

/-- **Negative Control (Shape `20`, `firstIdx = 0`):** an assumption present in child `0`
can NEVER satisfy `QuadStructuralDischargeWitness` (`target < 0` is impossible). -/
theorem negControl_quadStructuralDischarge_rejects_firstIdx0
    (leafHash : Address → Address) (nodeHash : Address → Address → Address)
    (cand r0 r1 r2 : Address) :
    IsEmpty (QuadStructuralDischargeWitness leafHash nodeHash cand 0 r0 r1 r2) :=
  ⟨fun w => Nat.not_lt_zero w.target w.target_lt_first⟩

/-- **Negative Control (Shape `20`, no self/forward discharge):** any `QuadStructuralDischargeWitness`
strictly enforces `target < firstIdx` and `target < 3` (child `3` can never be a discharge target). -/
theorem negControl_quadStructuralDischarge_strict_order
    {leafHash : Address → Address} {nodeHash : Address → Address → Address}
    {cand r0 r1 r2 : Address} {firstIdx : Nat}
    (w : QuadStructuralDischargeWitness leafHash nodeHash cand firstIdx r0 r1 r2) :
    w.target < firstIdx ∧ w.target ≠ firstIdx ∧ w.target ≠ 3 :=
  ⟨w.target_lt_first, Nat.ne_of_lt w.target_lt_first, Nat.ne_of_lt w.target_lt_3⟩

/-- **Negative Control (Shape `19`, flat disjointness):** overlapping subjects between any two
children (e.g., `S0 x ∧ S2 x`) are rejected by `QuadFlatJoinRel`. -/
theorem negControl_quadFlat_rejects_overlap {α : Type}
    {S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop}
    (hFlat : QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout) {x : α} :
    ¬ (S0 x ∧ S1 x) ∧ ¬ (S0 x ∧ S2 x) ∧ ¬ (S0 x ∧ S3 x) ∧
    ¬ (S1 x ∧ S2 x) ∧ ¬ (S1 x ∧ S3 x) ∧ ¬ (S2 x ∧ S3 x) :=
  ⟨fun ⟨h0, h1⟩ => hFlat.disjoint_01 x h0 h1,
   fun ⟨h0, h2⟩ => hFlat.disjoint_02 x h0 h2,
   fun ⟨h0, h3⟩ => hFlat.disjoint_03 x h0 h3,
   fun ⟨h1, h2⟩ => hFlat.disjoint_12 x h1 h2,
   fun ⟨h1, h3⟩ => hFlat.disjoint_13 x h1 h3,
   fun ⟨h2, h3⟩ => hFlat.disjoint_23 x h2 h3⟩

/-- **Positional Tree-Order Preservation for `k = 4` QuadJoin (Shapes `19` & `20`, Zero `WellFounded`):**
Concatenating the four children's in-order leaf lists `l0 ++ l1 ++ l2 ++ l3` preserves
`TreeOrderDischarged` under any `QuadJoinRel`. -/
theorem treeOrderDischarged_quadJoin {α : Type}
    {l0 l1 l2 l3 : List (OrderedLeaf α)} {S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout : α → Prop}
    (h0 : TreeOrderDischarged l0 S0 A0)
    (h1 : TreeOrderDischarged l1 S1 A1)
    (h2 : TreeOrderDischarged l2 S2 A2)
    (h3 : TreeOrderDischarged l3 S3 A3)
    (hQ : QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout) :
    TreeOrderDischarged (l0 ++ l1 ++ l2 ++ l3) Sout Aout := by
  obtain ⟨S01, A01, S012, A012, hJ01, hJ012, hJ0123⟩ :=
    (quadJoinRel_iff_three_left_joins S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout).mp hQ
  have h01 := treeOrderDischarged_join h0 h1 hJ01
  have h012 := treeOrderDischarged_join h01 h2 hJ012
  exact treeOrderDischarged_join h012 h3 hJ0123

/-- **Negative Control (4-Shard Cycle Impossibility under QuadJoin):**
Four mutually cyclic shards `(S0, A0), ..., (S3, A3)` where child `0` assumes any element `a`
can NEVER close to `Aout = ∅` via `QuadJoinRel`. -/
theorem negControl_quadJoin_rejects_cycle {α : Type}
    {S0 A0 S1 A1 S2 A2 S3 A3 Sout : α → Prop}
    {a : α} (ha : A0 a) :
    ¬ QuadJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout (fun _ => False) :=
  fun hQ => hQ.a0_preserved a ha

/-! ## 5. 21-Shape Derivation System (`AggrDerivation21`) & Soundness (`quadJoin_sound_19`, `quadJoin_sound_20`) -/

/-- Complete inductive derivation tree over **ALL 21** Pure Protocol `v7` aggregation shapes
(`0..20`), extending `AggrDerivation19` with:
- Shape `19` (`quadFlat`, `AggregationV7::aggr_quad_v7`): flat 4-child unlinked `CheckEnv` QuadJoin;
- Shape `20` (`quadStructural`, `AggregationV7::aggr_quad_structural_v7`): structural 4-child
  unlinked `CheckEnv` QuadJoin. -/
inductive AggrDerivation21 {α β γ δ ε κ ι : Type}
    (sem : AggrSemantics α β γ δ ε κ ι)
    (batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop) :
    AggrNodeStmt α β γ δ ε κ ι → Prop where
  /-- Base IxVM leaf (`Check` / `CheckEnv`, `Linked = ∅`). -/
  | leaf {mode S A Ax EvalA} :
      LeafValid19 sem mode S A Ax EvalA →
      AggrDerivation21 sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  /-- Base IxVM `binding` claim establishing `BindingValid b`. -/
  | bindingLeaf {b : δ} :
      sem.BindingValid b →
      AggrDerivation21 sem batchClaim (.bindingStmt b)
  /-- Base IxVM Mode 2 `@Eq` `Claim.check` discharging an `EvalAssumption` leaf `e`. -/
  | evalDischargerLeaf {b : δ} {Ax : β → Prop} {e : γ} :
      sem.EvalValid b Ax e →
      AggrDerivation21 sem batchClaim (.evalDischargerStmt b Ax e)
  /-- Shapes `0–1` (`aggr_wrap`). -/
  | wrap {stmt} :
      AggrDerivation21 sem batchClaim stmt →
      AggrDerivation21 sem batchClaim stmt
  /-- Shapes `2–5` (`aggr_pair`). -/
  | pairFlat {mode SL AL AxL SR AR AxR Sout Aout AxOut} :
      mode.isLinked = false →
      AggrDerivation21 sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      JoinRel SL AL SR AR Sout Aout →
      AxiomMergeRel AxL AxR AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- Shapes `6–9` (`aggr_pair_structural`). -/
  | pairStructural {mode SL AL AxL SR AR AxR Sout Aout AxOut} :
      mode.isLinked = false →
      AggrDerivation21 sem batchClaim (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      StructuralJoinRel SL AL SR AR Sout Aout →
      AxiomMergeRel AxL AxR AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- Shape `10` (`aggr_range_leaf`). -/
  | rangeLeaf {batchId lo hi : Nat} :
      lo ≤ hi →
      AggrDerivation21 sem batchClaim
        (.rangeStmt batchId lo hi (rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi))
  /-- Shape `11` (`aggr_range_join`). -/
  | rangeJoin {batchId lo mid hi : Nat} {rL rR : ε} :
      AggrDerivation21 sem batchClaim (.rangeStmt batchId lo mid rL) →
      AggrDerivation21 sem batchClaim (.rangeStmt batchId mid hi rR) →
      AggrDerivation21 sem batchClaim
        (.rangeStmt batchId lo hi (sem.residualMonoid.add rL rR))
  /-- Shape `12` (`aggr_range_root`). -/
  | rangeRoot {batchId : Nat} {r : ε} {mode S A Ax EvalA} :
      mode.isLinked = false →
      AggrDerivation21 sem batchClaim (.rangeStmt batchId 0 (sem.shardCount batchId) r) →
      sem.residualMonoid.add (sem.messagesAcc batchId) r = sem.residualMonoid.zero →
      batchClaim batchId mode S A Ax EvalA →
      AggrDerivation21 sem batchClaim (.checkEnv mode S A Ax EvalA (fun _ => False))
  /-- Shapes `13–14` (`aggr_discharge_binding`). -/
  | dischargeBinding {b S A Ax} :
      AggrDerivation21 sem batchClaim (.checkEnv (.assumedBinding b) S A Ax (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.bindingStmt b) →
      AggrDerivation21 sem batchClaim (.checkEnv (.validated b) S A Ax (fun _ => False) (fun _ => False))
  /-- Shape `15` (`aggr_cross_binding`). -/
  | crossBinding {modeL modeR : ValidatorMode δ} {k : δ}
      {SL AxL SR AxR Sout AxOut} :
      AggrDerivation21 sem batchClaim (.checkEnv modeL SL (fun _ => False) AxL (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv modeR SR (fun _ => False) AxR (fun _ => False) (fun _ => False)) →
      modeL.isBindingDischarged = true →
      modeR.isBindingDischarged = true →
      (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) →
      (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) →
      (∀ x, Sout x ↔ SL x ∨ SR x) →
      AxiomMergeRel AxL AxR AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv (.literalClass k) Sout (fun _ => False) AxOut (fun _ => False) (fun _ => False))
  /-- Shape `16` (`aggr_catalog_join`). -/
  | catalogJoin {membersL membersR membersOut : (δ × (α → Prop) × (β → Prop)) → Prop}
      {stmtL stmtR : AggrNodeStmt α β γ δ ε κ ι} :
      AggrDerivation21 sem batchClaim stmtL →
      AggrDerivation21 sem batchClaim stmtR →
      ((∃ mode S Ax, stmtL = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersL m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtL = .catalogStmt membersL) →
      ((∃ mode S Ax, stmtR = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersR m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtR = .catalogStmt membersR) →
      (∀ m, membersOut m ↔ membersL m ∨ membersR m) →
      AggrDerivation21 sem batchClaim (.catalogStmt membersOut)
  /-- Shape `17` (`aggr_dynamic_link`). -/
  | dynamicLink {stmt : κ} :
      sem.DynamicLinkValid stmt →
      AggrDerivation21 sem batchClaim (.dynamicLinkStmt stmt)
  /-- Shape `18` Mode 2 partial step (`aggr_discharge_eval`). -/
  | dischargeEvalStep {mode outMode : ValidatorMode δ} {S A Ax₀ Ax₁ AxOut EvalBefore EvalAfter e₀} :
      mode.toMode2Partial = some outMode →
      AggrDerivation21 sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      EvalRemoveRel EvalBefore EvalAfter e₀ →
      AxiomMergeRel Ax₀ Ax₁ AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv outMode S A AxOut EvalAfter (fun _ => False))
  /-- Shape `18` Mode 2 final unlinked step (`aggr_discharge_eval`). -/
  | dischargeEvalAll {mode outMode : ValidatorMode δ} {S A Ax₀ Ax₁ AxOut EvalBefore e₀} :
      mode.dischargeAllEvals = some outMode →
      AggrDerivation21 sem batchClaim (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      AxiomMergeRel Ax₀ Ax₁ AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv outMode S A AxOut (fun _ => False) (fun _ => False))
  /-- Shape `18` Mode 3a (`aggr_discharge_eval` via Shape `17` `DynamicLinkStatement`). -/
  | dischargeEvalViaDynamicLink {mode outMode : ValidatorMode δ}
      {S A Ax EvalBefore EvalAfter LinkedBefore LinkedAfter stmt e₀ entry} :
      mode.toLinkedMode = some outMode →
      AggrDerivation21 sem batchClaim (.checkEnv mode S A Ax EvalBefore LinkedBefore) →
      AggrDerivation21 sem batchClaim (.dynamicLinkStmt stmt) →
      EvalRemoveRel EvalBefore EvalAfter e₀ →
      sem.LinkedRecords stmt mode.bindingOf e₀ entry →
      LinkedMergeRel LinkedBefore entry LinkedAfter →
      AggrDerivation21 sem batchClaim (.checkEnv outMode S A Ax EvalAfter LinkedAfter)
  /-- **Shape `19` (`aggr_quad_v7`)**: flat 4-child unlinked `CheckEnv` QuadJoin with pairwise
  disjoint subjects, left-to-right unidirectional assumption discharge, and 4-way `A7` axiom merge. -/
  | quadFlat {mode : ValidatorMode δ}
      {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut} :
      mode.isLinked = false →
      AggrDerivation21 sem batchClaim (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout →
      AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- **Shape `20` (`aggr_quad_structural_v7`)**: structural 4-child unlinked `CheckEnv` QuadJoin
  with balanced `B2M16` subject commitment, `target < first_idx` Merkle discharge, and 4-way `A7`
  axiom merge. -/
  | quadStructural {mode : ValidatorMode δ}
      {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut} :
      mode.isLinked = false →
      AggrDerivation21 sem batchClaim (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      AggrDerivation21 sem batchClaim (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout →
      AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut →
      AggrDerivation21 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))

/-- Every 21-shape derivation refines into an equivalent 19-shape `AggrDerivation19` derivation
by lowering each Shape `19` (`quadFlat`) and Shape `20` (`quadStructural`) node into 3 consecutive
binary `pairFlat` / `pairStructural` joins `join (join (join c0 c1) c2) c3`. -/
theorem aggrDerivation21_refines_derivation19 {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {stmt : AggrNodeStmt α β γ δ ε κ ι}
    (h : AggrDerivation21 sem batchClaim stmt) :
    AggrDerivation19 sem batchClaim stmt := by
  induction h with
  | leaf hL => exact .leaf hL
  | bindingLeaf hB => exact .bindingLeaf hB
  | evalDischargerLeaf hE => exact .evalDischargerLeaf hE
  | wrap _ ih => exact .wrap ih
  | pairFlat hUnl _ _ hJ hA ihL ihR => exact .pairFlat hUnl ihL ihR hJ hA
  | pairStructural hUnl _ _ hJ hA ihL ihR => exact .pairStructural hUnl ihL ihR hJ hA
  | rangeLeaf hle => exact .rangeLeaf hle
  | rangeJoin _ _ ihL ihR => exact .rangeJoin ihL ihR
  | rangeRoot hUnl _ hZ hC ih => exact .rangeRoot hUnl ih hZ hC
  | dischargeBinding _ _ ihC ihB => exact .dischargeBinding ihC ihB
  | crossBinding _ _ hDL hDR hCL hCR hJ hA ihL ihR =>
      exact .crossBinding ihL ihR hDL hDR hCL hCR hJ hA
  | catalogJoin _ _ hSL hSR hU ihL ihR => exact .catalogJoin ihL ihR hSL hSR hU
  | dynamicLink hDL => exact .dynamicLink hDL
  | dischargeEvalStep hM _ _ hR hA ihC ihD => exact .dischargeEvalStep hM ihC ihD hR hA
  | dischargeEvalAll hM _ _ hR hA ihC ihD => exact .dischargeEvalAll hM ihC ihD hR hA
  | dischargeEvalViaDynamicLink hToLnk _ _ hR hRec hMerge ihC ihDL =>
      exact .dischargeEvalViaDynamicLink hToLnk ihC ihDL hR hRec hMerge
  | quadFlat hUnl _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
      obtain ⟨S01, A01, S012, A012, hJ01, hJ012, hJ0123⟩ :=
        (quadJoinRel_iff_three_left_joins _ _ _ _ _ _ _ _ _ _).mp hQ.toQuadJoinRel
      obtain ⟨Ax01, Ax012, hAx01, hAx012, hAx0123⟩ :=
        (axiomMergeRel4_iff_three_left _ _ _ _ _).mp hAx4
      exact .pairFlat hUnl
        (.pairFlat hUnl (.pairFlat hUnl ih0 ih1 hJ01 hAx01) ih2 hJ012 hAx012)
        ih3 hJ0123 hAx0123
  | quadStructural hUnl _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
      obtain ⟨S01, A01, S012, A012, hJ01, hJ012, hJ0123⟩ :=
        (quadStructuralJoinRel_iff_three_left_joins _ _ _ _ _ _ _ _ _ _).mp hQ
      obtain ⟨Ax01, Ax012, hAx01, hAx012, hAx0123⟩ :=
        (axiomMergeRel4_iff_three_left _ _ _ _ _).mp hAx4
      exact .pairStructural hUnl
        (.pairStructural hUnl (.pairStructural hUnl ih0 ih1 hJ01 hAx01) ih2 hJ012 hAx012)
        ih3 hJ0123 hAx0123

/-- Every 19-shape derivation embeds directly into `AggrDerivation21`. -/
theorem aggrDerivation19_embeds_derivation21 {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {stmt : AggrNodeStmt α β γ δ ε κ ι}
    (h : AggrDerivation19 sem batchClaim stmt) :
    AggrDerivation21 sem batchClaim stmt := by
  induction h with
  | leaf hL => exact .leaf hL
  | bindingLeaf hB => exact .bindingLeaf hB
  | evalDischargerLeaf hE => exact .evalDischargerLeaf hE
  | wrap _ ih => exact .wrap ih
  | pairFlat hUnl _ _ hJ hA ihL ihR => exact .pairFlat hUnl ihL ihR hJ hA
  | pairStructural hUnl _ _ hJ hA ihL ihR => exact .pairStructural hUnl ihL ihR hJ hA
  | rangeLeaf hle => exact .rangeLeaf hle
  | rangeJoin _ _ ihL ihR => exact .rangeJoin ihL ihR
  | rangeRoot hUnl _ hZ hC ih => exact .rangeRoot hUnl ih hZ hC
  | dischargeBinding _ _ ihC ihB => exact .dischargeBinding ihC ihB
  | crossBinding _ _ hDL hDR hCL hCR hJ hA ihL ihR =>
      exact .crossBinding ihL ihR hDL hDR hCL hCR hJ hA
  | catalogJoin _ _ hSL hSR hU ihL ihR => exact .catalogJoin ihL ihR hSL hSR hU
  | dynamicLink hDL => exact .dynamicLink hDL
  | dischargeEvalStep hM _ _ hR hA ihC ihD => exact .dischargeEvalStep hM ihC ihD hR hA
  | dischargeEvalAll hM _ _ hR hA ihC ihD => exact .dischargeEvalAll hM ihC ihD hR hA
  | dischargeEvalViaDynamicLink hToLnk _ _ hR hRec hMerge ihC ihDL =>
      exact .dischargeEvalViaDynamicLink hToLnk ihC ihDL hR hRec hMerge

/-- **Conservative Extension Theorem (`aggrDerivation21_iff_derivation19`):**
Adding `k = 4` QuadJoin Shapes `19` and `20` derives the exact same root statements as
`AggrDerivation19` (halving recursion depth with zero weakening of soundness). -/
theorem aggrDerivation21_iff_derivation19 {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {stmt : AggrNodeStmt α β γ δ ε κ ι} :
    AggrDerivation21 sem batchClaim stmt ↔ AggrDerivation19 sem batchClaim stmt :=
  ⟨aggrDerivation21_refines_derivation19, aggrDerivation19_embeds_derivation21⟩

/-- **Inductive Invariant Across All 21 Aggregation Shapes (`0..20`, `aggrDerivation21_invariant`):**
Every node derived by `AggrDerivation21` (including Shape `19` flat QuadJoin and Shape `20`
structural QuadJoin) satisfies `AggrNodeHolds sem stmt`:
- `.checkEnv`: `Checked` under `mode.bindingCond`, `Dep`-closed in `S ∪ A`, and `Linked = ∅`
  whenever `mode.isLinked = false`;
- `.rangeStmt`: range contiguity `lo ≤ hi` and exact residual sum over `[lo, hi)`;
- `.bindingStmt`, `.catalogStmt`, `.dynamicLinkStmt`, `.evalDischargerStmt`: exact semantic validity. -/
theorem aggrDerivation21_invariant {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {stmt : AggrNodeStmt α β γ δ ε κ ι}
    (h : AggrDerivation21 sem batchClaim stmt) :
    AggrNodeHolds sem stmt :=
  aggrDerivation19_invariant (aggrDerivation21_refines_derivation19 h)

/-- **Shape `19` Flat QuadJoin Soundness & 3-Binary-Join Equivalence (`quadJoin_sound_19`):**
Given four unlinked, eval-free `.checkEnv` derivations `d0..d3` with `QuadFlatJoinRel` and
`AxiomMergeRel4`:
1. The Shape `19` `quadFlat` derivation satisfies `AggrNodeHolds` (`Checked` under `AxOut`,
   `Dep`-closure in `Sout ∪ Aout`, `Linked = ∅`);
2. There exist intermediate pairs `(S01, A01, Ax01)` and `(S012, A012, Ax012)` realizing the exact
   same root via 3 consecutive left-nested binary `pairFlat` joins `join (join (join d0 d1) d2) d3`;
3. There exist intermediate pairs `(S01, A01, Ax01)` and `(S23, A23, Ax23)` realizing the exact
   same root via balanced 2-level binary `pairFlat` joins `join (join d0 d1) (join d2 d3)`;
4. Every discharged assumption `x ∈ (A0 ∪ A1 ∪ A2 ∪ A3) \ Aout` belongs to `Sout` and is
   `Checked` under `AxOut` (whenever `mode.bindingCond sem.BindingValid` holds);
5. All four child subject sets `S0, S1, S2, S3` are pairwise disjoint. -/
theorem quadJoin_sound_19 {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {mode : ValidatorMode δ}
    {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut}
    (hUnl : mode.isLinked = false)
    (d0 : AggrDerivation21 sem batchClaim (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)))
    (d1 : AggrDerivation21 sem batchClaim (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)))
    (d2 : AggrDerivation21 sem batchClaim (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)))
    (d3 : AggrDerivation21 sem batchClaim (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)))
    (hFlat : QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout)
    (hAx4 : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) :
    AggrNodeHolds sem (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) ∧
    (∃ S01 A01 Ax01 S012 A012 Ax012,
      JoinRel S0 A0 S1 A1 S01 A01 ∧ JoinRel S01 A01 S2 A2 S012 A012 ∧
      JoinRel S012 A012 S3 A3 Sout Aout ∧
      AxiomMergeRel Ax0 Ax1 Ax01 ∧ AxiomMergeRel Ax01 Ax2 Ax012 ∧ AxiomMergeRel Ax012 Ax3 AxOut ∧
      AggrDerivation19 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))) ∧
    (∃ S01 A01 Ax01 S23 A23 Ax23,
      JoinRel S0 A0 S1 A1 S01 A01 ∧ JoinRel S2 A2 S3 A3 S23 A23 ∧
      JoinRel S01 A01 S23 A23 Sout Aout ∧
      AxiomMergeRel Ax0 Ax1 Ax01 ∧ AxiomMergeRel Ax2 Ax3 Ax23 ∧ AxiomMergeRel Ax01 Ax23 AxOut ∧
      AggrDerivation19 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))) ∧
    (∀ x, (A0 x ∨ A1 x ∨ A2 x ∨ A3 x) → ¬ Aout x →
      Sout x ∧ (mode.bindingCond sem.BindingValid →
        sem.Checked mode.bindingOf AxOut (fun _ => False) (fun _ => False) x)) ∧
    (∀ x, ¬ (S0 x ∧ S1 x) ∧ ¬ (S0 x ∧ S2 x) ∧ ¬ (S0 x ∧ S3 x) ∧
          ¬ (S1 x ∧ S2 x) ∧ ¬ (S1 x ∧ S3 x) ∧ ¬ (S2 x ∧ S3 x)) := by
  have hQuad : AggrDerivation21 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .quadFlat hUnl d0 d1 d2 d3 hFlat hAx4
  have hInv := aggrDerivation21_invariant hQuad
  obtain ⟨S01, A01, S012, A012, hJ01, hJ012, hJ0123⟩ :=
    (quadJoinRel_iff_three_left_joins _ _ _ _ _ _ _ _ _ _).mp hFlat.toQuadJoinRel
  obtain ⟨Ax01, Ax012, hAx01, hAx012, hAx0123⟩ :=
    (axiomMergeRel4_iff_three_left _ _ _ _ _).mp hAx4
  have hLeftDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .pairFlat hUnl
      (.pairFlat hUnl
        (.pairFlat hUnl (aggrDerivation21_refines_derivation19 d0)
          (aggrDerivation21_refines_derivation19 d1) hJ01 hAx01)
        (aggrDerivation21_refines_derivation19 d2) hJ012 hAx012)
      (aggrDerivation21_refines_derivation19 d3) hJ0123 hAx0123
  obtain ⟨S01', A01', S23', A23', hB01, hB23, hB0123⟩ :=
    (quadJoinRel_iff_balanced_joins _ _ _ _ _ _ _ _ _ _).mp hFlat.toQuadJoinRel
  obtain ⟨Ax01', Ax23', hBAx01, hBAx23, hBAx0123⟩ :=
    (axiomMergeRel4_iff_balanced _ _ _ _ _).mp hAx4
  have hBalDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .pairFlat hUnl
      (.pairFlat hUnl (aggrDerivation21_refines_derivation19 d0)
        (aggrDerivation21_refines_derivation19 d1) hB01 hBAx01)
      (.pairFlat hUnl (aggrDerivation21_refines_derivation19 d2)
        (aggrDerivation21_refines_derivation19 d3) hB23 hBAx23)
      hB0123 hBAx0123
  refine ⟨hInv,
    ⟨S01, A01, Ax01, S012, A012, Ax012, hJ01, hJ012, hJ0123, hAx01, hAx012, hAx0123, hLeftDeriv⟩,
    ⟨S01', A01', Ax01', S23', A23', Ax23', hB01, hB23, hB0123, hBAx01, hBAx23, hBAx0123, hBalDeriv⟩,
    ?_, fun _ => negControl_quadFlat_rejects_overlap hFlat⟩
  intro x hAsm hNotOut
  have hSout : Sout x := by
    rcases hAsm with h0 | h1 | h2 | h3
    · exact absurd (hFlat.a0_preserved x h0) hNotOut
    · exact (hFlat.subjects_iff x).mpr (Or.inl (hFlat.discharge_1 x h1 hNotOut))
    · rcases hFlat.discharge_2 x h2 hNotOut with hs0 | hs1
      · exact (hFlat.subjects_iff x).mpr (Or.inl hs0)
      · exact (hFlat.subjects_iff x).mpr (Or.inr (Or.inl hs1))
    · rcases hFlat.discharge_3 x h3 hNotOut with hs0 | hs1 | hs2
      · exact (hFlat.subjects_iff x).mpr (Or.inl hs0)
      · exact (hFlat.subjects_iff x).mpr (Or.inr (Or.inl hs1))
      · exact (hFlat.subjects_iff x).mpr (Or.inr (Or.inr (Or.inl hs2)))
  exact ⟨hSout, fun hCond => hInv.1 hCond x hSout⟩

/-- **Shape `20` Structural QuadJoin Soundness & 3-Binary-Join Equivalence (`quadJoin_sound_20`):**
Given four unlinked, eval-free `.checkEnv` derivations `d0..d3` with `QuadStructuralJoinRel` and
`AxiomMergeRel4`:
1. The Shape `20` `quadStructural` derivation satisfies `AggrNodeHolds` (`Checked` under `AxOut`,
   `Dep`-closure in `Sout ∪ Aout`, `Linked = ∅`);
2. There exist intermediate pairs realizing the exact same root via 3 consecutive left-nested
   binary `pairStructural` joins `join (join (join d0 d1) d2) d3`;
3. There exist intermediate pairs realizing the exact same root via balanced 2-level binary
   `pairStructural` joins `join (join d0 d1) (join d2 d3)` (matching
   `node_hash(node_hash(r0, r1), node_hash(r2, r3))`);
4. Every discharged assumption from `A1`, `A2`, `A3` is strictly discharged by an earlier child
   (`S0` for `A1`, `S0 ∪ S1` for `A2`, `S0 ∪ S1 ∪ S2` for `A3`) and is `Checked` under `AxOut`. -/
theorem quadJoin_sound_20 {α β γ δ ε κ ι : Type}
    {sem : AggrSemantics α β γ δ ε κ ι}
    {batchClaim : Nat → ValidatorMode δ → (α → Prop) → (α → Prop) → (β → Prop) → (γ → Prop) → Prop}
    {mode : ValidatorMode δ}
    {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut}
    (hUnl : mode.isLinked = false)
    (d0 : AggrDerivation21 sem batchClaim (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)))
    (d1 : AggrDerivation21 sem batchClaim (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)))
    (d2 : AggrDerivation21 sem batchClaim (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)))
    (d3 : AggrDerivation21 sem batchClaim (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)))
    (hStruct : QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout)
    (hAx4 : AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut) :
    AggrNodeHolds sem (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) ∧
    (∃ S01 A01 Ax01 S012 A012 Ax012,
      StructuralJoinRel S0 A0 S1 A1 S01 A01 ∧ StructuralJoinRel S01 A01 S2 A2 S012 A012 ∧
      StructuralJoinRel S012 A012 S3 A3 Sout Aout ∧
      AxiomMergeRel Ax0 Ax1 Ax01 ∧ AxiomMergeRel Ax01 Ax2 Ax012 ∧ AxiomMergeRel Ax012 Ax3 AxOut ∧
      AggrDerivation19 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))) ∧
    (∃ S01 A01 Ax01 S23 A23 Ax23,
      StructuralJoinRel S0 A0 S1 A1 S01 A01 ∧ StructuralJoinRel S2 A2 S3 A3 S23 A23 ∧
      StructuralJoinRel S01 A01 S23 A23 Sout Aout ∧
      AxiomMergeRel Ax0 Ax1 Ax01 ∧ AxiomMergeRel Ax2 Ax3 Ax23 ∧ AxiomMergeRel Ax01 Ax23 AxOut ∧
      AggrDerivation19 sem batchClaim (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))) ∧
    (∀ x, (A0 x ∨ A1 x ∨ A2 x ∨ A3 x) → ¬ Aout x →
      (S0 x ∨ S1 x ∨ S2 x) ∧ Sout x ∧ (mode.bindingCond sem.BindingValid →
        sem.Checked mode.bindingOf AxOut (fun _ => False) (fun _ => False) x)) := by
  have hQuad : AggrDerivation21 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .quadStructural hUnl d0 d1 d2 d3 hStruct hAx4
  have hInv := aggrDerivation21_invariant hQuad
  obtain ⟨S01, A01, S012, A012, hJ01, hJ012, hJ0123⟩ :=
    (quadStructuralJoinRel_iff_three_left_joins _ _ _ _ _ _ _ _ _ _).mp hStruct
  obtain ⟨Ax01, Ax012, hAx01, hAx012, hAx0123⟩ :=
    (axiomMergeRel4_iff_three_left _ _ _ _ _).mp hAx4
  have hLeftDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .pairStructural hUnl
      (.pairStructural hUnl
        (.pairStructural hUnl (aggrDerivation21_refines_derivation19 d0)
          (aggrDerivation21_refines_derivation19 d1) hJ01 hAx01)
        (aggrDerivation21_refines_derivation19 d2) hJ012 hAx012)
      (aggrDerivation21_refines_derivation19 d3) hJ0123 hAx0123
  obtain ⟨S01', A01', S23', A23', hB01, hB23, hB0123⟩ :=
    (quadStructuralJoinRel_iff_balanced_joins _ _ _ _ _ _ _ _ _ _).mp hStruct
  obtain ⟨Ax01', Ax23', hBAx01, hBAx23, hBAx0123⟩ :=
    (axiomMergeRel4_iff_balanced _ _ _ _ _).mp hAx4
  have hBalDeriv : AggrDerivation19 sem batchClaim
      (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False)) :=
    .pairStructural hUnl
      (.pairStructural hUnl (aggrDerivation21_refines_derivation19 d0)
        (aggrDerivation21_refines_derivation19 d1) hB01 hBAx01)
      (.pairStructural hUnl (aggrDerivation21_refines_derivation19 d2)
        (aggrDerivation21_refines_derivation19 d3) hB23 hBAx23)
      hB0123 hBAx0123
  refine ⟨hInv,
    ⟨S01, A01, Ax01, S012, A012, Ax012, hJ01, hJ012, hJ0123, hAx01, hAx012, hAx0123, hLeftDeriv⟩,
    ⟨S01', A01', Ax01', S23', A23', Ax23', hB01, hB23, hB0123, hBAx01, hBAx23, hBAx0123, hBalDeriv⟩,
    ?_⟩
  intro x hAsm hNotOut
  have hEarlier : S0 x ∨ S1 x ∨ S2 x := by
    rcases hAsm with h0 | h1 | h2 | h3
    · exact absurd (hStruct.a0_preserved x h0) hNotOut
    · exact Or.inl (hStruct.discharge_1 x h1 hNotOut)
    · rcases hStruct.discharge_2 x h2 hNotOut with hs0 | hs1
      · exact Or.inl hs0
      · exact Or.inr (Or.inl hs1)
    · exact hStruct.discharge_3 x h3 hNotOut
  have hSout : Sout x := by
    rcases hEarlier with hs0 | hs1 | hs2
    · exact (hStruct.subjects_iff x).mpr (Or.inl hs0)
    · exact (hStruct.subjects_iff x).mpr (Or.inr (Or.inl hs1))
    · exact (hStruct.subjects_iff x).mpr (Or.inr (Or.inr (Or.inl hs2)))
  exact ⟨hEarlier, hSout, fun hCond => hInv.1 hCond x hSout⟩

/-! ## 6. Pure Protocol `v7` Accepted 21-Shape Tree (`VerifiedChildProofV7`, `AcceptedAggrTreeV7`) & Soundness -/

/-- Canonical Pure Protocol `v7` public-claims wire-framing predicate (`Wire.decodeClaims`):
requires `claimsBytes` to decode as a non-empty bincode `Vec<Vec<Goldilocks>>` with every claim
row non-empty, matching `MultiStark.V7.PureVerifierV7.verifyProtocolV7Bytes` claim decoding. -/
def validV7ClaimsBytes (claimsBytes : ByteArray) : Bool :=
  match Wire.decodeClaims claimsBytes with
  | some cs => !cs.toList.isEmpty && cs.toList.all (fun row => !row.toList.isEmpty)
  | none => false

/-- Shipped Pure Protocol `v7` (`F9 00` / `F9 02`) child batch-proof acceptance predicate
calling the exact pure-Lean verifier `MultiStark.V7.PureVerifierV7` with non-empty canonical
public-claims framing (`validV7ClaimsBytes`). -/
def PureV7ChildAccepts (allowZk : Bool := false) (vkBytes claimsBytes : ByteArray) : Prop :=
  validV7ClaimsBytes claimsBytes = true ∧
  ∃ proofBytes : ByteArray,
    (if allowZk then MultiStark.V7.PureVerifierV7.verifyProtocolV7ZkBytes
     else MultiStark.V7.PureVerifierV7.verifyProtocolV7Bytes) vkBytes claimsBytes proofBytes = true

/-- A verified Pure Protocol `v7` child proof executed inside `MultiStark::ix_aggr_v7`:
- enforces Pure `v7` (`layout 8` / `layout 9`, `Fp^5`, `FriBatching::Tensor`, `CDHZ25` 128-bit PQ
  floor, rejecting retired `v6` `Fp^3` and `mla = 1`) via `Ix.Cert.V7.KeyValidate.validateV7KeyHeader`;
- enforces canonical non-empty bincode public-claims framing (`validV7ClaimsBytes claimsBytes = true`);
- binds 64-byte `B2M16` digests (`Address.b2m16Pure`) of `vkBytes` and `claimsBytes` (zero `BLAKE3`);
- carries child verification under `ChildVerify` (instantiated with `PureV7ChildAccepts` in
  production). -/
structure VerifiedChildProofV7 (ChildVerify : ByteArray → ByteArray → Prop) where
  vkBytes : ByteArray
  claimsBytes : ByteArray
  allowZk : Bool := false
  vkHeaderOk : (validateV7KeyHeader vkBytes allowZk).isOk = true
  claimsFrameOk : validV7ClaimsBytes claimsBytes = true
  verified : ChildVerify vkBytes claimsBytes

/-- 64-byte `B2M16` verifying-key content address of a `VerifiedChildProofV7` (zero `BLAKE3`). -/
def VerifiedChildProofV7.vkDigest {ChildVerify : ByteArray → ByteArray → Prop}
    (p : VerifiedChildProofV7 ChildVerify) : Address :=
  Address.b2m16Pure p.vkBytes

/-- 64-byte `B2M16` claims content address of a `VerifiedChildProofV7` (zero `BLAKE3`). -/
def VerifiedChildProofV7.claimsDigest {ChildVerify : ByteArray → ByteArray → Prop}
    (p : VerifiedChildProofV7 ChildVerify) : Address :=
  Address.b2m16Pure p.claimsBytes

/-- Semantic binding between verified Pure Protocol `v7` public-claims bytes (`Wire.decodeClaims`)
and the `AggrNodeStmt` / shard statements of `AcceptedAggrTreeV7`. Ties every leaf and child
proof's `vp.claimsBytes` directly to the exact claimed subtree statement, preventing any
`VerifiedChildProofV7` from pairing arbitrary or ignored `claimsBytes` with an unrelated statement. -/
structure ClaimsBindingV7 where
  /-- Binds canonical `Wire.decodeClaims` public-claims bytes to an `AggrNodeStmt`. -/
  stmtClaimsBind :
    ByteArray →
    AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry →
    Prop
  /-- Binds canonical `Wire.decodeClaims` public-claims bytes of a Shape `10` shard proof
  to `(batchId, shardIdx)`. -/
  rangeShardClaimsBind : ByteArray → Nat → Nat → Prop
  /-- Every statement-bound `claimsBytes` passes canonical non-empty `Wire.decodeClaims` framing. -/
  stmt_valid_claims : ∀ {bs stmt},
    stmtClaimsBind bs stmt → validV7ClaimsBytes bs = true
  /-- Every Shape `17` `DynamicLinkStatement` claim binds `Wire.decodeClaims bs` directly to
  `stmt.expectedMultiStarkClaim`. -/
  dynamicLink_exact_claim : ∀ {bs stmt},
    stmtClaimsBind bs (.dynamicLinkStmt stmt) →
    ∃ rows : Array (Array Goldilocks),
      Wire.decodeClaims bs = some rows ∧
      ∃ row ∈ rows.toList, row.map (fun g => g.val) = stmt.expectedMultiStarkClaim
  /-- Every Shape `10` shard-bound `claimsBytes` passes canonical non-empty `Wire.decodeClaims` framing. -/
  rangeShard_valid_claims : ∀ {bs batchId idx},
    rangeShardClaimsBind bs batchId idx → validV7ClaimsBytes bs = true

/-- Base IxVM `CheckEnv` leaf claim-binding predicate (`Linked = ∅`): explicitly ties
`claimsBytes` to `(mode, S, A, Ax, EvalA)`. -/
def LeafClaimsBind (bind : ClaimsBindingV7) (claimsBytes : ByteArray)
    (mode : ValidatorMode Address) (S A Ax : Address → Prop)
    (EvalA : EvalAssumption → Prop) : Prop :=
  bind.stmtClaimsBind claimsBytes (.checkEnv mode S A Ax EvalA (fun _ => False))

/-- Stage-isolated inductive witness tree of an accepted Pure Protocol `v7`
`MultiStark::ix_aggr_v7` execution spanning **ALL 21** aggregation shapes (`0..20`) over
64-byte `B2M16` addresses (`Address`) and quintic `Fp5Model` LogUp residuals, with every leaf
and child proof's `vp.claimsBytes` explicitly bound to its statement via `bind : ClaimsBindingV7`:
- Shapes `0–1`: wrap (`aggr_wrap`)
- Shapes `2–5`: flat canonical pair fold (`aggr_pair`)
- Shapes `6–9`: structural Merkle pair fold (`aggr_pair_structural`)
- Shapes `10–12`: `Fp5Model` sharded range verification (`aggr_range_leaf`, `aggr_range_join`,
  `aggr_range_root`) with `CDHZ25` `1 ≤ shardCount ≤ 4096` shard cap
- Shapes `13–14`: role-binding discharge (`4 → 3`, `aggr_discharge_binding`)
- Shape `15`: cross-binding join under 13-role literal class (`aggr_cross_binding`)
- Shape `16`: catalog union (`aggr_catalog_join`)
- Shape `17`: dynamic circuit linking (`aggr_dynamic_link`, `CDHZ25` `V7Params` floor + 64-byte
  `B2M16` VK digest binding + `expectedMultiStarkClaim` binding)
- Shape `18`: Tier-2 eval-assumption discharge (Mode 2 `@Eq` and Mode 3a `DynamicLinkStatement`)
- Shape `19`: flat 4-child `CheckEnv` QuadJoin (`aggr_quad_v7`, arbitrary `(k0, k1, k2, k3) ∈ {0, 1}^4`)
- Shape `20`: structural 4-child `CheckEnv` QuadJoin (`aggr_quad_structural_v7`, arbitrary
  `(k0, k1, k2, k3) ∈ {0, 1}^4`). -/
inductive AcceptedAggrTreeV7
    (ChildVerify : ByteArray → ByteArray → Prop)
    (bind : ClaimsBindingV7)
    (sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry)
    (batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop) :
    AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry → Type where
  /-- Base IxVM leaf (`Check` / `CheckEnv`, `Linked = ∅`), binding `vp.claimsBytes` to
  `(mode, S, A, Ax, EvalA)` via `LeafClaimsBind`. -/
  | leaf {mode S A Ax EvalA} :
      (vp : VerifiedChildProofV7 ChildVerify) →
      LeafClaimsBind bind vp.claimsBytes mode S A Ax EvalA →
      LeafValid19 sem mode S A Ax EvalA →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S A Ax EvalA (fun _ => False))
  /-- Base IxVM `binding` claim establishing `BindingValid b`, binding `vp.claimsBytes` to `b`. -/
  | bindingLeaf {b : Address} :
      (vp : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp.claimsBytes (.bindingStmt b) →
      sem.BindingValid b →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.bindingStmt b)
  /-- Base IxVM Mode 2 `@Eq` `Claim.check` discharging an `EvalAssumption` leaf `e`,
  binding `vp.claimsBytes` to `(b, Ax, e)`. -/
  | evalDischargerLeaf {b : Address} {Ax : Address → Prop} {e : EvalAssumption} :
      (vp : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp.claimsBytes (.evalDischargerStmt b Ax e) →
      sem.EvalValid b Ax e →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.evalDischargerStmt b Ax e)
  /-- Shapes `0–1` (`aggr_wrap`). -/
  | wrap {stmt} :
      (isAggrChild : Bool) →
      (vp : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp.claimsBytes stmt →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt
  /-- Shapes `2–5` (`aggr_pair`). -/
  | pairFlat {mode SL AL AxL SR AR AxR Sout Aout AxOut} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      (vpL vpR : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpL.claimsBytes
        (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vpR.claimsBytes
        (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      JoinRel SL AL SR AR Sout Aout →
      AxiomMergeRel AxL AxR AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- Shapes `6–9` (`aggr_pair_structural`). -/
  | pairStructural {mode SL AL AxL SR AR AxR Sout Aout AxOut} :
      (leftIsAggr rightIsAggr : Bool) →
      mode.isLinked = false →
      (vpL vpR : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpL.claimsBytes
        (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vpR.claimsBytes
        (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode SL AL AxL (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode SR AR AxR (fun _ => False) (fun _ => False)) →
      StructuralJoinRel SL AL SR AR Sout Aout →
      AxiomMergeRel AxL AxR AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- Shape `10` (`aggr_range_leaf`): verifies `hi - lo` shards in `Fp5Model` (`hi ≤ 4096`),
  binding each shard proof's `claimsBytes` to `(batchId, lo + i)`. -/
  | rangeLeaf {batchId lo hi : Nat} :
      (shardProofs : List (VerifiedChildProofV7 ChildVerify)) →
      lo ≤ hi →
      hi ≤ maxBatchShardsFp5 →
      shardProofs.length = hi - lo →
      (∀ (i : Nat) (hi' : i < shardProofs.length),
        bind.rangeShardClaimsBind (shardProofs[i]'hi').claimsBytes batchId (lo + i)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.rangeStmt batchId lo hi (rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi))
  /-- Shape `11` (`aggr_range_join`): adds `Fp5Model` residuals of `[lo, mid)` and `[mid, hi)`. -/
  | rangeJoin {batchId lo mid hi : Nat} {rL rR : Fp5Model} :
      (vpL vpR : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpL.claimsBytes (.rangeStmt batchId lo mid rL) →
      bind.stmtClaimsBind vpR.claimsBytes (.rangeStmt batchId mid hi rR) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.rangeStmt batchId lo mid rL) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.rangeStmt batchId mid hi rR) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.rangeStmt batchId lo hi (sem.residualMonoid.add rL rR))
  /-- Shape `12` (`aggr_range_root`): closes `[0, shardCount batchId)` (`1 ≤ shardCount ≤ 4096`)
  with global `Fp5Model` LogUp vanishing. -/
  | rangeRoot {batchId : Nat} {r : Fp5Model} {mode S A Ax EvalA} :
      mode.isLinked = false →
      validBatchShards .fp5 (sem.shardCount batchId) = true →
      (vp : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp.claimsBytes (.rangeStmt batchId 0 (sem.shardCount batchId) r) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.rangeStmt batchId 0 (sem.shardCount batchId) r) →
      sem.residualMonoid.add (sem.messagesAcc batchId) r = sem.residualMonoid.zero →
      batchClaim batchId mode S A Ax EvalA →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S A Ax EvalA (fun _ => False))
  /-- Shapes `13–14` (`aggr_discharge_binding`: validator `4 → 3`). -/
  | dischargeBinding {b S A Ax} :
      (isAggrChild : Bool) →
      (vpC vpB : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpC.claimsBytes
        (.checkEnv (.assumedBinding b) S A Ax (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vpB.claimsBytes (.bindingStmt b) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv (.assumedBinding b) S A Ax (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.bindingStmt b) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv (.validated b) S A Ax (fun _ => False) (fun _ => False))
  /-- Shape `15` (`aggr_cross_binding`). -/
  | crossBinding {modeL modeR : ValidatorMode Address} {k : Address}
      {SL AxL SR AxR Sout AxOut} :
      (vpL vpR : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpL.claimsBytes
        (.checkEnv modeL SL (fun _ => False) AxL (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vpR.claimsBytes
        (.checkEnv modeR SR (fun _ => False) AxR (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv modeL SL (fun _ => False) AxL (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv modeR SR (fun _ => False) AxR (fun _ => False) (fun _ => False)) →
      modeL.isBindingDischarged = true →
      modeR.isBindingDischarged = true →
      (modeL = .literalClass k ∨ sem.LiteralClassOf modeL.bindingOf k) →
      (modeR = .literalClass k ∨ sem.LiteralClassOf modeR.bindingOf k) →
      (∀ x, Sout x ↔ SL x ∨ SR x) →
      AxiomMergeRel AxL AxR AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv (.literalClass k) Sout (fun _ => False) AxOut (fun _ => False) (fun _ => False))
  /-- Shape `16` (`aggr_catalog_join`). -/
  | catalogJoin {membersL membersR membersOut : (Address × (Address → Prop) × (Address → Prop)) → Prop}
      {stmtL stmtR : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry} :
      (vpL vpR : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpL.claimsBytes stmtL →
      bind.stmtClaimsBind vpR.claimsBytes stmtR →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmtL →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmtR →
      ((∃ mode S Ax, stmtL = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersL m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtL = .catalogStmt membersL) →
      ((∃ mode S Ax, stmtR = .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) ∧
          mode.isBindingDischarged = true ∧
          ∀ m, membersR m ↔ m = (mode.bindingOf, S, Ax)) ∨
        stmtR = .catalogStmt membersR) →
      (∀ m, membersOut m ↔ membersL m ∨ membersR m) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.catalogStmt membersOut)
  /-- Shape `17` (`aggr_dynamic_link`, Protocol `v7` `CDHZ25` envelope + 64-byte `B2M16` VK
  binding + exact `expectedMultiStarkClaim` binding via `bind.stmtClaimsBind`). -/
  | dynamicLink {stmt : DynamicLinkStatement} :
      (extProof : VerifiedChildProofV7 ChildVerify) →
      (extParams : V7Params) →
      meetsCdhz25Floor extParams = true →
      Address.b2m16Pure extProof.vkBytes = stmt.circuit.vkDigest →
      bind.stmtClaimsBind extProof.claimsBytes (.dynamicLinkStmt stmt) →
      (bridgeCert? : Option (VerifiedChildProofV7 ChildVerify)) →
      (stmt.bridge?.isSome → bridgeCert?.isSome) →
      sem.DynamicLinkValid stmt →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.dynamicLinkStmt stmt)
  /-- Shape `18` Mode 2 partial step (`aggr_discharge_eval`). -/
  | dischargeEvalStep {mode outMode : ValidatorMode Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore EvalAfter e₀} :
      (vpC vpD : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpC.claimsBytes
        (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      bind.stmtClaimsBind vpD.claimsBytes
        (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      mode.toMode2Partial = some outMode →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      EvalRemoveRel EvalBefore EvalAfter e₀ →
      AxiomMergeRel Ax₀ Ax₁ AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv outMode S A AxOut EvalAfter (fun _ => False))
  /-- Shape `18` Mode 2 final unlinked step (`aggr_discharge_eval`). -/
  | dischargeEvalAll {mode outMode : ValidatorMode Address}
      {S A Ax₀ Ax₁ AxOut EvalBefore e₀} :
      (vpC vpD : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpC.claimsBytes
        (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      bind.stmtClaimsBind vpD.claimsBytes
        (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      mode.dischargeAllEvals = some outMode →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S A Ax₀ EvalBefore (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.evalDischargerStmt mode.bindingOf Ax₁ e₀) →
      EvalRemoveRel EvalBefore (fun _ => False) e₀ →
      AxiomMergeRel Ax₀ Ax₁ AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv outMode S A AxOut (fun _ => False) (fun _ => False))
  /-- Shape `18` Mode 3a (`aggr_discharge_eval` via Shape `17` `DynamicLinkStatement`). -/
  | dischargeEvalViaDynamicLink {mode outMode : ValidatorMode Address}
      {S A Ax EvalBefore EvalAfter LinkedBefore LinkedAfter stmt e₀ entry} :
      (vpC vpDL : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vpC.claimsBytes
        (.checkEnv mode S A Ax EvalBefore LinkedBefore) →
      bind.stmtClaimsBind vpDL.claimsBytes (.dynamicLinkStmt stmt) →
      mode.toLinkedMode = some outMode →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S A Ax EvalBefore LinkedBefore) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.dynamicLinkStmt stmt) →
      EvalRemoveRel EvalBefore EvalAfter e₀ →
      sem.LinkedRecords stmt mode.bindingOf e₀ entry →
      LinkedMergeRel LinkedBefore entry LinkedAfter →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv outMode S A Ax EvalAfter LinkedAfter)
  /-- **Shape `19` (`aggr_quad_v7`)**: flat 4-child unlinked `CheckEnv` QuadJoin with child-kind
  flags `(k0, k1, k2, k3) ∈ {0, 1}^4`, 4 verified & claim-bound child proofs, `QuadFlatJoinRel`,
  and `AxiomMergeRel4`. -/
  | quadFlat {mode : ValidatorMode Address}
      {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut} :
      (k0 k1 k2 k3 : Bool) →
      mode.isLinked = false →
      (vp0 vp1 vp2 vp3 : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp0.claimsBytes
        (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp1.claimsBytes
        (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp2.claimsBytes
        (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp3.claimsBytes
        (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      QuadFlatJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout →
      AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))
  /-- **Shape `20` (`aggr_quad_structural_v7`)**: structural 4-child unlinked `CheckEnv` QuadJoin
  with child-kind flags `(k0, k1, k2, k3) ∈ {0, 1}^4`, 4 verified & claim-bound child proofs,
  `QuadStructuralJoinRel`, and `AxiomMergeRel4`. -/
  | quadStructural {mode : ValidatorMode Address}
      {S0 A0 Ax0 S1 A1 Ax1 S2 A2 Ax2 S3 A3 Ax3 Sout Aout AxOut} :
      (k0 k1 k2 k3 : Bool) →
      mode.isLinked = false →
      (vp0 vp1 vp2 vp3 : VerifiedChildProofV7 ChildVerify) →
      bind.stmtClaimsBind vp0.claimsBytes
        (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp1.claimsBytes
        (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp2.claimsBytes
        (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      bind.stmtClaimsBind vp3.claimsBytes
        (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S0 A0 Ax0 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S1 A1 Ax1 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S2 A2 Ax2 (fun _ => False) (fun _ => False)) →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode S3 A3 Ax3 (fun _ => False) (fun _ => False)) →
      QuadStructuralJoinRel S0 A0 S1 A1 S2 A2 S3 A3 Sout Aout →
      AxiomMergeRel4 Ax0 Ax1 Ax2 Ax3 AxOut →
      AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
        (.checkEnv mode Sout Aout AxOut (fun _ => False) (fun _ => False))

/-- Exact `MultiStark::ix_aggr_v7` shape ID (`0..20`) dispatched at the root of an
`AcceptedAggrTreeV7` node (`none` for base IxVM leaves). -/
def AcceptedAggrTreeV7.rootShape?
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt → Option AggrShapeV7
  | .leaf _ _ _ | .bindingLeaf _ _ _ | .evalDischargerLeaf _ _ _ => none
  | .wrap false _ _ _ => some (.ofBase .wrapIxvm)
  | .wrap true _ _ _ => some (.ofBase .wrapAggr)
  | .pairFlat false false _ _ _ _ _ _ _ _ _ => some (.ofBase .pairFlatIxvmIxvm)
  | .pairFlat false true _ _ _ _ _ _ _ _ _ => some (.ofBase .pairFlatIxvmAggr)
  | .pairFlat true false _ _ _ _ _ _ _ _ _ => some (.ofBase .pairFlatAggrIxvm)
  | .pairFlat true true _ _ _ _ _ _ _ _ _ => some (.ofBase .pairFlatAggrAggr)
  | .pairStructural false false _ _ _ _ _ _ _ _ _ => some (.ofBase .pairStructIxvmIxvm)
  | .pairStructural false true _ _ _ _ _ _ _ _ _ => some (.ofBase .pairStructIxvmAggr)
  | .pairStructural true false _ _ _ _ _ _ _ _ _ => some (.ofBase .pairStructAggrIxvm)
  | .pairStructural true true _ _ _ _ _ _ _ _ _ => some (.ofBase .pairStructAggrAggr)
  | .rangeLeaf _ _ _ _ _ => some (.ofBase .rangeLeaf)
  | .rangeJoin _ _ _ _ _ _ => some (.ofBase .rangeJoin)
  | .rangeRoot _ _ _ _ _ _ _ => some (.ofBase .rangeRoot)
  | .dischargeBinding false _ _ _ _ _ _ => some (.ofBase .dischargeBindingIxvm)
  | .dischargeBinding true _ _ _ _ _ _ => some (.ofBase .dischargeBindingAggr)
  | .crossBinding _ _ _ _ _ _ _ _ _ _ _ _ => some (.ofBase .crossBinding)
  | .catalogJoin _ _ _ _ _ _ _ _ _ => some (.ofBase .catalogJoin)
  | .dynamicLink _ _ _ _ _ _ _ _ => some (.ofBase .dynamicLink)
  | .dischargeEvalStep _ _ _ _ _ _ _ _ _ => some (.ofBase .dischargeEval)
  | .dischargeEvalAll _ _ _ _ _ _ _ _ _ => some (.ofBase .dischargeEval)
  | .dischargeEvalViaDynamicLink _ _ _ _ _ _ _ _ _ _ => some (.ofBase .dischargeEval)
  | .quadFlat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => some .quadFlat
  | .quadStructural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => some .quadStructural

/-- Every internal node of an `AcceptedAggrTreeV7` dispatches on a valid shape code `< 21`. -/
theorem AcceptedAggrTreeV7.rootShape?_code_lt_21
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt)
    {s : AggrShapeV7} (_hs : t.rootShape? = some s) :
    s.code < 21 :=
  s.code_lt_21

/-- Collect every `VerifiedChildProofV7` executed across an entire `AcceptedAggrTreeV7`. -/
def AcceptedAggrTreeV7.childProofs
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt → List (VerifiedChildProofV7 ChildVerify)
  | .leaf vp _ _ => [vp]
  | .bindingLeaf vp _ _ => [vp]
  | .evalDischargerLeaf vp _ _ => [vp]
  | .wrap _ vp _ t => vp :: t.childProofs
  | .pairFlat _ _ _ vpL vpR _ _ tL tR _ _ => vpL :: vpR :: tL.childProofs ++ tR.childProofs
  | .pairStructural _ _ _ vpL vpR _ _ tL tR _ _ => vpL :: vpR :: tL.childProofs ++ tR.childProofs
  | .rangeLeaf shardProofs _ _ _ _ => shardProofs
  | .rangeJoin vpL vpR _ _ tL tR => vpL :: vpR :: tL.childProofs ++ tR.childProofs
  | .rangeRoot _ _ vp _ t _ _ => vp :: t.childProofs
  | .dischargeBinding _ vpC vpB _ _ tC tB => vpC :: vpB :: tC.childProofs ++ tB.childProofs
  | .crossBinding vpL vpR _ _ tL tR _ _ _ _ _ _ => vpL :: vpR :: tL.childProofs ++ tR.childProofs
  | .catalogJoin vpL vpR _ _ tL tR _ _ _ => vpL :: vpR :: tL.childProofs ++ tR.childProofs
  | .dynamicLink extP _ _ _ _ bridge? _ _ =>
      match bridge? with
      | some bp => [extP, bp]
      | none => [extP]
  | .dischargeEvalStep vpC vpD _ _ _ tC tD _ _ => vpC :: vpD :: tC.childProofs ++ tD.childProofs
  | .dischargeEvalAll vpC vpD _ _ _ tC tD _ _ => vpC :: vpD :: tC.childProofs ++ tD.childProofs
  | .dischargeEvalViaDynamicLink vpC vpDL _ _ _ tC tDL _ _ _ =>
      vpC :: vpDL :: tC.childProofs ++ tDL.childProofs
  | .quadFlat _ _ _ _ _ vp0 vp1 vp2 vp3 _ _ _ _ t0 t1 t2 t3 _ _ =>
      vp0 :: vp1 :: vp2 :: vp3 :: t0.childProofs ++ t1.childProofs ++ t2.childProofs ++ t3.childProofs
  | .quadStructural _ _ _ _ _ vp0 vp1 vp2 vp3 _ _ _ _ t0 t1 t2 t3 _ _ =>
      vp0 :: vp1 :: vp2 :: vp3 :: t0.childProofs ++ t1.childProofs ++ t2.childProofs ++ t3.childProofs

/-- Every `VerifiedChildProofV7` in an `AcceptedAggrTreeV7` satisfies canonical non-empty
`Wire.decodeClaims` framing (`validV7ClaimsBytes`), valid Pure `v7` key header, and `ChildVerify`. -/
theorem AcceptedAggrTreeV7.childProofs_valid
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt) :
    ∀ vp ∈ t.childProofs,
      (validateV7KeyHeader vp.vkBytes vp.allowZk).isOk = true ∧
      validV7ClaimsBytes vp.claimsBytes = true ∧
      ChildVerify vp.vkBytes vp.claimsBytes :=
  fun vp _ => ⟨vp.vkHeaderOk, vp.claimsFrameOk, vp.verified⟩

/-- Total number of recursive Pure `v7` STARK verifications inside an `AcceptedAggrTreeV7`. -/
def AcceptedAggrTreeV7.verificationCount
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt) : Nat :=
  t.childProofs.length

/-- Count of Shape `18` Mode 3a (`DynamicLinkStatement`) external-circuit discharge steps
occurring anywhere in an `AcceptedAggrTreeV7`. -/
def AcceptedAggrTreeV7.dynamicLinkDischarges
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt → Nat
  | .leaf _ _ _ => 0
  | .bindingLeaf _ _ _ => 0
  | .evalDischargerLeaf _ _ _ => 0
  | .wrap _ _ _ t => t.dynamicLinkDischarges
  | .pairFlat _ _ _ _ _ _ _ tL tR _ _ => tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .pairStructural _ _ _ _ _ _ _ tL tR _ _ => tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .rangeLeaf _ _ _ _ _ => 0
  | .rangeJoin _ _ _ _ tL tR => tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .rangeRoot _ _ _ _ t _ _ => t.dynamicLinkDischarges
  | .dischargeBinding _ _ _ _ _ tC tB => tC.dynamicLinkDischarges + tB.dynamicLinkDischarges
  | .crossBinding _ _ _ _ tL tR _ _ _ _ _ _ => tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .catalogJoin _ _ _ _ tL tR _ _ _ => tL.dynamicLinkDischarges + tR.dynamicLinkDischarges
  | .dynamicLink _ _ _ _ _ _ _ _ => 0
  | .dischargeEvalStep _ _ _ _ _ tC tD _ _ => tC.dynamicLinkDischarges + tD.dynamicLinkDischarges
  | .dischargeEvalAll _ _ _ _ _ tC tD _ _ => tC.dynamicLinkDischarges + tD.dynamicLinkDischarges
  | .dischargeEvalViaDynamicLink _ _ _ _ _ tC tDL _ _ _ =>
      1 + tC.dynamicLinkDischarges + tDL.dynamicLinkDischarges
  | .quadFlat _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 t2 t3 _ _ =>
      t0.dynamicLinkDischarges + t1.dynamicLinkDischarges +
        t2.dynamicLinkDischarges + t3.dynamicLinkDischarges
  | .quadStructural _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 t2 t3 _ _ =>
      t0.dynamicLinkDischarges + t1.dynamicLinkDischarges +
        t2.dynamicLinkDischarges + t3.dynamicLinkDischarges

/-- Computable in-order list of base `(S, A)` leaves of an `AcceptedAggrTreeV7`, concatenating
left-to-right across both binary joins and 4-child QuadJoins (Shapes `19` & `20`). -/
def AcceptedAggrTreeV7.inOrderCheckEnvLeaves
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry} :
    AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt → List (OrderedLeaf Address)
  | .leaf (S := S) (A := A) _ _ _ => [⟨S, A⟩]
  | .bindingLeaf _ _ _ => []
  | .evalDischargerLeaf _ _ _ => []
  | .wrap _ _ _ t => t.inOrderCheckEnvLeaves
  | .pairFlat _ _ _ _ _ _ _ tL tR _ _ => tL.inOrderCheckEnvLeaves ++ tR.inOrderCheckEnvLeaves
  | .pairStructural _ _ _ _ _ _ _ tL tR _ _ => tL.inOrderCheckEnvLeaves ++ tR.inOrderCheckEnvLeaves
  | .rangeLeaf _ _ _ _ _ => []
  | .rangeJoin _ _ _ _ _ _ => []
  | .rangeRoot (S := S) (A := A) _ _ _ _ _ _ _ => [⟨S, A⟩]
  | .dischargeBinding _ _ _ _ _ tC _ => tC.inOrderCheckEnvLeaves
  | .crossBinding _ _ _ _ tL tR _ _ _ _ _ _ => tL.inOrderCheckEnvLeaves ++ tR.inOrderCheckEnvLeaves
  | .catalogJoin _ _ _ _ _ _ _ _ _ => []
  | .dynamicLink _ _ _ _ _ _ _ _ => []
  | .dischargeEvalStep _ _ _ _ _ tC _ _ _ => tC.inOrderCheckEnvLeaves
  | .dischargeEvalAll _ _ _ _ _ tC _ _ _ => tC.inOrderCheckEnvLeaves
  | .dischargeEvalViaDynamicLink _ _ _ _ _ tC _ _ _ _ => tC.inOrderCheckEnvLeaves
  | .quadFlat _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 t2 t3 _ _ =>
      t0.inOrderCheckEnvLeaves ++ t1.inOrderCheckEnvLeaves ++
        t2.inOrderCheckEnvLeaves ++ t3.inOrderCheckEnvLeaves
  | .quadStructural _ _ _ _ _ _ _ _ _ _ _ _ _ t0 t1 t2 t3 _ _ =>
      t0.inOrderCheckEnvLeaves ++ t1.inOrderCheckEnvLeaves ++
        t2.inOrderCheckEnvLeaves ++ t3.inOrderCheckEnvLeaves

/-- Unlinkedness predicate on a 21-shape Pure `v7` statement. -/
def stmtIsUnlinkedV7 :
    AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry → Prop
  | .checkEnv mode _ _ _ _ _ => mode.isLinked = false
  | .rangeStmt _ _ _ _ => True
  | .bindingStmt _ => True
  | .catalogStmt _ => True
  | .dynamicLinkStmt _ => True
  | .evalDischargerStmt _ _ _ => True

private theorem isLinked_false_of_isBindingDischargedV7 {mode : ValidatorMode Address}
    (h : mode.isBindingDischarged = true) : mode.isLinked = false := by
  cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.isLinked] at h ⊢

private theorem acceptedAggrTreeV7_stmtIsUnlinked_zero
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt)
    (hunl : stmtIsUnlinkedV7 stmt) :
    t.dynamicLinkDischarges = 0 := by
  induction t with
  | leaf _ _ _ => rfl
  | bindingLeaf _ _ _ => rfl
  | evalDischargerLeaf _ _ _ => rfl
  | wrap _ _ _ _ ih => exact ih hunl
  | pairFlat _ _ hUnl _ _ _ _ _ _ _ _ ihL ihR =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | pairStructural _ _ hUnl _ _ _ _ _ _ _ _ ihL ihR =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihL hUnl, ihR hUnl]
  | rangeLeaf _ _ _ _ _ => rfl
  | rangeJoin _ _ _ _ _ _ ihL ihR =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihL trivial, ihR trivial]
  | rangeRoot _ _ _ _ _ _ _ ih => exact ih trivial
  | dischargeBinding _ _ _ _ _ _ _ ihC ihB =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihC rfl, ihB trivial]
  | crossBinding _ _ _ _ _ _ hDisL hDisR _ _ _ _ ihL ihR =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges,
      ihL (isLinked_false_of_isBindingDischargedV7 hDisL),
      ihR (isLinked_false_of_isBindingDischargedV7 hDisR)]
  | catalogJoin _ _ _ _ _ _ hSL hSR _ ihL ihR =>
    simp only [AcceptedAggrTreeV7.dynamicLinkDischarges]
    rw [ihL (by
      rcases hSL with ⟨mode, _, _, hEq, hDis, _⟩ | hEq
      · rw [hEq]; exact isLinked_false_of_isBindingDischargedV7 hDis
      · rw [hEq]; trivial),
      ihR (by
      rcases hSR with ⟨mode, _, _, hEq, hDis, _⟩ | hEq
      · rw [hEq]; exact isLinked_false_of_isBindingDischargedV7 hDis
      · rw [hEq]; trivial)]
  | dynamicLink _ _ _ _ _ _ _ _ => rfl
  | dischargeEvalStep _ _ _ _ hStep _ _ _ _ ihC ihD =>
    have hUnl := (validatorMode_toMode2Partial_props hStep).1
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalAll _ _ _ _ hTrans _ _ _ _ ihC ihD =>
    have hUnl := (validatorMode_dischargeAllEvals_unlinked hTrans).1
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ihC hUnl, ihD trivial]
  | dischargeEvalViaDynamicLink _ _ _ _ hToLnk _ _ _ _ _ _ _ =>
    have hLnk := (validatorMode_toLinkedMode_props hToLnk).1
    simp [stmtIsUnlinkedV7, hLnk] at hunl
  | quadFlat _ _ _ _ hUnl _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ih0 hUnl, ih1 hUnl, ih2 hUnl, ih3 hUnl]
  | quadStructural _ _ _ _ hUnl _ _ _ _ _ _ _ _ _ _ _ _ _ _ ih0 ih1 ih2 ih3 =>
    simp [AcceptedAggrTreeV7.dynamicLinkDischarges, ih0 hUnl, ih1 hUnl, ih2 hUnl, ih3 hUnl]

/-- **Zero External-Circuit Guarantee for Unlinked 21-Shape Pure `v7` Roots
(`acceptedAggrTreeV7_unlinked_zero_dynamicLinkDischarges`):**
Any accepted 21-shape Pure `v7` tree (including arbitrary Shape `19` and Shape `20` QuadJoins)
whose root is an unlinked `.checkEnv` claim (`mode.isLinked = false`, in particular ANY
validator `3`, `4`, or `5` claim) performed **zero** Shape `18` Mode 3a external dynamic-circuit
discharges (`t.dynamicLinkDischarges = 0`). -/
theorem acceptedAggrTreeV7_unlinked_zero_dynamicLinkDischarges
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    (hUnl : mode.isLinked = false)
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    t.dynamicLinkDischarges = 0 :=
  acceptedAggrTreeV7_stmtIsUnlinked_zero t hUnl

/-- **Zero External-Circuit Guarantee for 21-Shape Pure `v7` `Catalog` Roots:** -/
theorem acceptedAggrTreeV7_catalog_zero_dynamicLinkDischarges
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {members : (Address × (Address → Prop) × (Address → Prop)) → Prop}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.catalogStmt members)) :
    t.dynamicLinkDischarges = 0 :=
  acceptedAggrTreeV7_stmtIsUnlinked_zero t trivial

/-- **Refinement of `AcceptedAggrTreeV7` into `AggrDerivation21` (All 21 Shapes `0..20`).** -/
theorem acceptedAggrTreeV7_refines_derivation21
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt) :
    AggrDerivation21 sem batchClaim stmt := by
  induction t with
  | leaf _ _ hL => exact .leaf hL
  | bindingLeaf _ _ hB => exact .bindingLeaf hB
  | evalDischargerLeaf _ _ hE => exact .evalDischargerLeaf hE
  | wrap _ _ _ _ ih => exact .wrap ih
  | pairFlat _ _ hUnl _ _ _ _ _ _ hJ hA ihL ihR => exact .pairFlat hUnl ihL ihR hJ hA
  | pairStructural _ _ hUnl _ _ _ _ _ _ hJ hA ihL ihR => exact .pairStructural hUnl ihL ihR hJ hA
  | rangeLeaf _ hle _ _ _ => exact .rangeLeaf hle
  | rangeJoin _ _ _ _ _ _ ihL ihR => exact .rangeJoin ihL ihR
  | rangeRoot hUnl _ _ _ _ hZ hC ih => exact .rangeRoot hUnl ih hZ hC
  | dischargeBinding _ _ _ _ _ _ _ ihC ihB => exact .dischargeBinding ihC ihB
  | crossBinding _ _ _ _ _ _ hDL hDR hCL hCR hJ hA ihL ihR =>
      exact .crossBinding ihL ihR hDL hDR hCL hCR hJ hA
  | catalogJoin _ _ _ _ _ _ hSL hSR hU ihL ihR => exact .catalogJoin ihL ihR hSL hSR hU
  | dynamicLink _ _ _ _ _ _ _ hDL => exact .dynamicLink hDL
  | dischargeEvalStep _ _ _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalStep hM ihC ihD hR hA
  | dischargeEvalAll _ _ _ _ hM _ _ hR hA ihC ihD => exact .dischargeEvalAll hM ihC ihD hR hA
  | dischargeEvalViaDynamicLink _ _ _ _ hToLnk _ _ hR hRec hMerge ihC ihDL =>
      exact .dischargeEvalViaDynamicLink hToLnk ihC ihDL hR hRec hMerge
  | quadFlat _ _ _ _ hUnl _ _ _ _ _ _ _ _ _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
      exact .quadFlat hUnl ih0 ih1 ih2 ih3 hQ hAx4
  | quadStructural _ _ _ _ hUnl _ _ _ _ _ _ _ _ _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
      exact .quadStructural hUnl ih0 ih1 ih2 ih3 hQ hAx4

/-- **Refinement of `AcceptedAggrTreeV7` into `AggrDerivation19`.** -/
theorem acceptedAggrTreeV7_refines_derivation19
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt) :
    AggrDerivation19 sem batchClaim stmt :=
  aggrDerivation21_refines_derivation19 (acceptedAggrTreeV7_refines_derivation21 t)

/-- **Master Pure `v7` 21-Shape Aggregation Soundness Theorem (`acceptedAggrTreeV7_sound`):**
For ANY accepted 21-shape Pure Protocol `v7` aggregation tree `t : AcceptedAggrTreeV7`
(including `k = 4` QuadJoin Shapes `19` & `20`):
1. The deployed `MultiStark.aggregateV7Program` satisfies its kernel-checked 21-shape AST pin
   with zero `Blake3` module;
2. `t` refines to both `AggrDerivation21` and `AggrDerivation19` over `sem : AggrSemantics`;
3. The root statement satisfies `AggrNodeHolds sem rootStmt` (preserving `CheckEnv` checkedness,
   `Dep`-closure, `Linked = ∅` when unlinked, `Fp5Model` range contiguity `lo ≤ hi` and exact sum,
   `Catalog`, `DynamicLink`, and `EvalDischarger`);
4. Whenever `stmtIsUnlinkedV7 rootStmt` holds (all unlinked `.checkEnv`, range, binding, catalog,
   dynamicLink, evalDischarger roots), `t.dynamicLinkDischarges = 0`;
5. Every verified child proof in `t.childProofs` carries a valid Pure `v7` key header, canonical
   non-empty `Wire.decodeClaims` framing (`validV7ClaimsBytes`), and satisfies `ChildVerify`. -/
theorem acceptedAggrTreeV7_sound
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {rootStmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim rootStmt) :
    AggregateV7ProgramAstPinned MultiStark.aggregateV7Program = true ∧
    MultiStark.aggregateV7Program.findModule? "Blake3" = none ∧
    AggrDerivation21 sem batchClaim rootStmt ∧
    AggrDerivation19 sem batchClaim rootStmt ∧
    AggrNodeHolds sem rootStmt ∧
    (stmtIsUnlinkedV7 rootStmt → t.dynamicLinkDischarges = 0) ∧
    (∀ vp ∈ t.childProofs,
      (validateV7KeyHeader vp.vkBytes vp.allowZk).isOk = true ∧
      validV7ClaimsBytes vp.claimsBytes = true ∧
      ChildVerify vp.vkBytes vp.claimsBytes) :=
  let d21 := acceptedAggrTreeV7_refines_derivation21 t
  let d19 := aggrDerivation21_refines_derivation19 d21
  ⟨aggregateV7Program_ast_pinned,
   aggregateV7Program_no_blake3,
   d21, d19,
   aggrDerivation21_invariant d21,
   acceptedAggrTreeV7_stmtIsUnlinked_zero t,
   t.childProofs_valid⟩

/-- **Unconditional Unlinked `CheckEnv` Soundness for 21-Shape Pure `v7` Trees (Zero `WellFounded`):**
For any accepted 21-shape Pure `v7` tree closing to an assumption-free, eval-free, unlinked,
binding-discharged `CheckEnv` (`validator ∈ {3, 5}`), every subject `x ∈ S` satisfies
`Valid mode.bindingOf Ax x` (derived purely by positional tree order, zero `WellFounded`), and
`t.dynamicLinkDischarges = 0`. -/
theorem acceptedAggrTreeV7_checkEnv_sound
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax (leaf : OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {mode : ValidatorMode Address} {S Ax : Address → Prop}
    (hDis : mode.isBindingDischarged = true)
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
      (.checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False))) :
    (∀ x, S x → Valid mode.bindingOf Ax x) ∧ t.dynamicLinkDischarges = 0 :=
  ⟨aggrDerivation19_checkEnv_unconditional_sound_treeOrder
      hLeafStep hDis (acceptedAggrTreeV7_refines_derivation19 t),
   acceptedAggrTreeV7_unlinked_zero_dynamicLinkDischarges
      (isLinked_false_of_isBindingDischargedV7 hDis) t⟩

/-- **Mode 3a Linked `CheckEnv` Soundness for 21-Shape Pure `v7` Trees (Validator `12`, Zero `WellFounded`):** -/
theorem acceptedAggrTreeV7_linked_checkEnv_sound
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → (LinkedCircuitEntry → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax Linked (leaf : OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) Linked x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax Linked a) →
      ∀ s, leaf.S s → Valid b Ax Linked s)
    {b : Address} {S A Ax : Address → Prop} {Linked : LinkedCircuitEntry → Prop}
    (hRootAsms : ∀ a, A a → Valid b Ax Linked a)
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim
      (.checkEnv (.linked b) S A Ax (fun _ => False) Linked)) :
    ∀ x, S x → Valid b Ax Linked x :=
  aggrDerivation19_checkEnv_conditional_sound_treeOrder (mode := .linked b) trivial hRootAsms
    (fun leaf hC hCl hA => hLeafStep b Ax Linked leaf hC hCl hA)
    (acceptedAggrTreeV7_refines_derivation19 t)

/-- **Shape `16` `Catalog` Soundness for 21-Shape Pure `v7` Trees (Zero `WellFounded`):**
Every member `(b, S, Ax)` of an accepted `Catalog` root satisfies `Valid b Ax x` for all `x ∈ S`,
with `t.dynamicLinkDischarges = 0`. -/
theorem acceptedAggrTreeV7_catalog_sound
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {Valid : Address → (Address → Prop) → Address → Prop}
    (hLeafStep : ∀ b Ax (leaf : OrderedLeaf Address),
      (∀ x, leaf.S x → sem.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → sem.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → Valid b Ax a) →
      ∀ s, leaf.S s → Valid b Ax s)
    {members : (Address × (Address → Prop) × (Address → Prop)) → Prop}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.catalogStmt members)) :
    (∀ b S Ax, members (b, S, Ax) → ∀ x, S x → Valid b Ax x) ∧
    t.dynamicLinkDischarges = 0 :=
  ⟨aggrDerivation19_catalog_sound_treeOrder hLeafStep (acceptedAggrTreeV7_refines_derivation19 t),
   acceptedAggrTreeV7_catalog_zero_dynamicLinkDischarges t⟩

/-- **Shape `17` `DynamicLink` Soundness & Reification for 21-Shape Pure `v7` Trees:** -/
theorem acceptedAggrTreeV7_dynamicLink_sound
    {α β : Type} {accepts : TraceRelation}
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {s : DynamicLinkStatement}
    (hDLTrace : sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)
    {encode : α → β → Array UInt64} {R : α → β → Prop} {x : α} {y : β}
    (hEnc : encode x y = s.expectedMultiStarkClaim)
    (hBridge : EvalSound accepts s.circuit.vkDigest s.circuit.entryIdx encode R)
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.dynamicLinkStmt s)) :
    R x y :=
  reify_accepted_eval_trace
    (hDLTrace (aggrDerivation19_dynamicLink_sound (acceptedAggrTreeV7_refines_derivation19 t)))
    hEnc hBridge

/-- **Shapes `10–12` `Fp5Model` Range Contiguity & Exact Residual Sum Soundness:** -/
theorem acceptedAggrTreeV7_range_contiguity_sound
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {batchId lo hi : Nat} {r : Fp5Model}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.rangeStmt batchId lo hi r)) :
    lo ≤ hi ∧ r = rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi ∧
    t.dynamicLinkDischarges = 0 := by
  have hInv := (acceptedAggrTreeV7_sound t).2.2.2.2.1
  exact ⟨hInv.1, hInv.2, (acceptedAggrTreeV7_sound t).2.2.2.2.2.1 trivial⟩

private def treeOrderHoldsV7
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop} :
    ∀ {stmt}, AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt → Prop
  | .checkEnv mode S A Ax EvalA Linked, t =>
      TreeOrderDischarged t.inOrderCheckEnvLeaves S A ∧
      ∀ leaf ∈ t.inOrderCheckEnvLeaves, CheckEnvLeafOk sem mode Ax EvalA Linked leaf
  | .rangeStmt batchId lo hi r, _ =>
      lo ≤ hi ∧ r = rangeSum sem.residualMonoid (sem.shardResidual batchId) lo hi
  | .bindingStmt b, _ => sem.BindingValid b
  | .catalogStmt _, _ => True
  | .dynamicLinkStmt stmt, _ => sem.DynamicLinkValid stmt
  | .evalDischargerStmt b Ax e, _ => sem.EvalValid b Ax e

private theorem validatorMode_bindingCond_of_dischargedV7 {BindingValid : Address → Prop}
    {mode : ValidatorMode Address} (h : mode.isBindingDischarged = true) :
    mode.bindingCond BindingValid := by
  cases mode <;> simp [ValidatorMode.isBindingDischarged, ValidatorMode.bindingCond] at h ⊢

private theorem validatorMode_dischargeAllEvals_propsV7 {mode outMode : ValidatorMode Address}
    (h : mode.dischargeAllEvals = some outMode) :
    outMode.bindingOf = mode.bindingOf ∧
    ∀ (BindingValid : Address → Prop), outMode.bindingCond BindingValid → mode.bindingCond BindingValid := by
  cases mode <;> simp [ValidatorMode.dischargeAllEvals] at h
  · subst h; exact ⟨rfl, fun _ _ => trivial⟩
  · subst h; exact ⟨rfl, fun _ hb => hb⟩
  · subst h; exact ⟨rfl, fun _ _ => trivial⟩
  · subst h; exact ⟨rfl, fun _ hb => hb⟩

private theorem acceptedAggrTreeV7_treeOrder_aux
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {stmt : AggrNodeStmt Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim stmt) :
    treeOrderHoldsV7 t := by
  induction t with
  | leaf _ _ hL =>
    exact ⟨treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [AcceptedAggrTreeV7.inOrderCheckEnvLeaves, List.mem_singleton] at hmem
      subst hmem
      exact ⟨hL.checked_under_cond, hL.closed⟩⟩
  | bindingLeaf _ _ hB => exact hB
  | evalDischargerLeaf _ _ hE => exact hE
  | wrap _ _ _ _ ih => cases ‹AggrNodeStmt _ _ _ _ _ _ _› <;> exact ih
  | pairFlat _ _ _ _ _ _ _ _ _ hJ hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_join hOrdL hOrdR hJ, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
        ((hOkL leaf hL).1 hCond x hx), (hOkL leaf hL).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx.right_sub ha)
        ((hOkR leaf hR).1 hCond x hx), (hOkR leaf hR).2⟩
  | pairStructural _ _ _ _ _ _ _ _ _ hJ hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_structuralJoin hOrdL hOrdR hJ, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
        ((hOkL leaf hL).1 hCond x hx), (hOkL leaf hL).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx.right_sub ha)
        ((hOkR leaf hR).1 hCond x hx), (hOkR leaf hR).2⟩
  | rangeLeaf _ hle _ _ _ => exact ⟨hle, rfl⟩
  | rangeJoin _ _ _ _ _ _ ihL ihR =>
    exact ⟨Nat.le_trans ihL.1 ihR.1, by rw [ihL.2, ihR.2, rangeSum_append sem.residualMonoid _ ihL.1 ihR.1]⟩
  | rangeRoot _ _ _ _ _ hZero hClaim ih =>
    rw [ih.2] at hZero
    obtain ⟨hChk, hCl⟩ := sem.batch_balance_sound _ _ _ _ _ _ hZero batchClaim hClaim
    exact ⟨treeOrderDischarged_singleton _ _, fun leaf hmem => by
      simp only [AcceptedAggrTreeV7.inOrderCheckEnvLeaves, List.mem_singleton] at hmem
      subst hmem
      exact ⟨hChk, hCl⟩⟩
  | dischargeBinding _ _ _ _ _ _ _ ihC ihB =>
    exact ⟨ihC.1, fun leaf hmem => ⟨fun _ => (ihC.2 leaf hmem).1 ihB, (ihC.2 leaf hmem).2⟩⟩
  | crossBinding _ _ _ _ _ _ hDisL hDisR hClsL hClsR hSubj hAx ihL ihR =>
    obtain ⟨hOrdL, hOkL⟩ := ihL
    obtain ⟨hOrdR, hOkR⟩ := ihR
    refine ⟨treeOrderDischarged_closedUnion hOrdL hOrdR hSubj, fun leaf hmem => ?_⟩
    rcases List.mem_append.mp hmem with hL | hR
    · refine ⟨fun _ x hx => ?_, (hOkL leaf hL).2⟩
      have hC := (hOkL leaf hL).1 (validatorMode_bindingCond_of_dischargedV7 hDisL) x hx
      rcases hClsL with hEq | hlc
      · subst hEq; exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.left_sub ha) (sem.checked_to_class hlc hC)
    · refine ⟨fun _ x hx => ?_, (hOkR leaf hR).2⟩
      have hC := (hOkR leaf hR).1 (validatorMode_bindingCond_of_dischargedV7 hDisR) x hx
      rcases hClsR with hEq | hlc
      · subst hEq; exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) hC
      · exact sem.checked_mono_ax (fun _ ha => hAx.right_sub ha) (sem.checked_to_class hlc hC)
  | catalogJoin _ _ _ _ _ _ _ _ _ _ _ => trivial
  | dynamicLink _ _ _ _ _ _ _ hDL => exact hDL
  | dischargeEvalStep _ _ _ _ hStep _ _ hRem hAx ihC ihE =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, _, hBindEq, hCondImp⟩ := validatorMode_toMode2Partial_props hStep
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    exact sem.checked_discharge_eval hRem
      (sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE)
      (sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
        ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx))
  | dischargeEvalAll _ _ _ _ hTrans _ _ hRem hAx ihC ihE =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨hBindEq, hCondImp⟩ := validatorMode_dischargeAllEvals_propsV7 hTrans
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    exact sem.checked_discharge_eval hRem
      (sem.evalValid_mono_ax (fun _ ha => hAx.right_sub ha) ihE)
      (sem.checked_mono_ax (fun _ ha => hAx.left_sub ha)
        ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx))
  | dischargeEvalViaDynamicLink _ _ _ _ hToLnk _ _ hRem hRec hMerge ihC ihDL =>
    obtain ⟨hOrd, hOk⟩ := ihC
    obtain ⟨_, _, _, hBindEq, hCondImp⟩ := validatorMode_toLinkedMode_props hToLnk
    refine ⟨hOrd, fun leaf hmem => ⟨fun hCond x hx => ?_, (hOk leaf hmem).2⟩⟩
    rw [hBindEq]
    exact sem.checked_discharge_eval_via_link hRem ihDL hRec hMerge
      ((hOk leaf hmem).1 (hCondImp sem.BindingValid hCond) x hx)
  | quadFlat _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
    refine ⟨treeOrderDischarged_quadJoin ih0.1 ih1.1 ih2.1 ih3.1 hQ.toQuadJoinRel,
      fun leaf hmem => ?_⟩
    simp only [AcceptedAggrTreeV7.inOrderCheckEnvLeaves, List.mem_append] at hmem
    rcases hmem with ((h0 | h1) | h2) | h3
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub0 ha)
        ((ih0.2 leaf h0).1 hCond x hx), (ih0.2 leaf h0).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub1 ha)
        ((ih1.2 leaf h1).1 hCond x hx), (ih1.2 leaf h1).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub2 ha)
        ((ih2.2 leaf h2).1 hCond x hx), (ih2.2 leaf h2).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub3 ha)
        ((ih3.2 leaf h3).1 hCond x hx), (ih3.2 leaf h3).2⟩
  | quadStructural _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hQ hAx4 ih0 ih1 ih2 ih3 =>
    refine ⟨treeOrderDischarged_quadJoin ih0.1 ih1.1 ih2.1 ih3.1 hQ.toQuadJoinRel,
      fun leaf hmem => ?_⟩
    simp only [AcceptedAggrTreeV7.inOrderCheckEnvLeaves, List.mem_append] at hmem
    rcases hmem with ((h0 | h1) | h2) | h3
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub0 ha)
        ((ih0.2 leaf h0).1 hCond x hx), (ih0.2 leaf h0).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub1 ha)
        ((ih1.2 leaf h1).1 hCond x hx), (ih1.2 leaf h1).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub2 ha)
        ((ih2.2 leaf h2).1 hCond x hx), (ih2.2 leaf h2).2⟩
    · exact ⟨fun hCond x hx => sem.checked_mono_ax (fun _ ha => hAx4.sub3 ha)
        ((ih3.2 leaf h3).1 hCond x hx), (ih3.2 leaf h3).2⟩

/-- **Computable 21-Shape Positional Tree-Order Extraction (`acceptedAggrTreeV7_checkEnv_treeOrder`):**
For EVERY `.checkEnv` `AcceptedAggrTreeV7` (including Shape `19` and Shape `20` QuadJoins), its
computable in-order leaf list `t.inOrderCheckEnvLeaves` satisfies `TreeOrderDischarged` and every
leaf satisfies `CheckEnvLeafOk` (zero `WellFounded` hypothesis). -/
theorem acceptedAggrTreeV7_checkEnv_treeOrder
    {ChildVerify : ByteArray → ByteArray → Prop}
    {bind : ClaimsBindingV7}
    {sem : AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry}
    {batchClaim : Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
      (Address → Prop) → (EvalAssumption → Prop) → Prop}
    {mode : ValidatorMode Address} {S A Ax : Address → Prop}
    {EvalA : EvalAssumption → Prop} {Linked : LinkedCircuitEntry → Prop}
    (t : AcceptedAggrTreeV7 ChildVerify bind sem batchClaim (.checkEnv mode S A Ax EvalA Linked)) :
    TreeOrderDischarged t.inOrderCheckEnvLeaves S A ∧
    ∀ leaf ∈ t.inOrderCheckEnvLeaves, CheckEnvLeafOk sem mode Ax EvalA Linked leaf :=
  acceptedAggrTreeV7_treeOrder_aux t

/-! ## 7. Concrete Non-Vacuity Witness Exercising Shapes `19` (`quadFlat`) & `20` (`quadStructural`) -/

private def sampleAddr (tag : UInt8) : Address :=
  ⟨ByteArray.mk (Array.replicate 64 tag)⟩

private theorem sampleAddr_ne {t1 t2 : UInt8} (hne : t1 ≠ t2) :
    sampleAddr t1 ≠ sampleAddr t2 := by
  intro heq
  have hbyte := congrArg (fun a : Address => a.hash.data.getD 0 0) heq
  simp [sampleAddr, Array.getD] at hbyte
  exact hne hbyte

private def witnessB : Address := sampleAddr 0
private def witnessX0 : Address := sampleAddr 1
private def witnessX1 : Address := sampleAddr 2
private def witnessX2 : Address := sampleAddr 3
private def witnessX3 : Address := sampleAddr 4

private theorem witnessX_pairwise_ne :
    witnessX0 ≠ witnessX1 ∧ witnessX0 ≠ witnessX2 ∧ witnessX0 ≠ witnessX3 ∧
    witnessX1 ≠ witnessX2 ∧ witnessX1 ≠ witnessX3 ∧ witnessX2 ≠ witnessX3 :=
  ⟨sampleAddr_ne (by decide), sampleAddr_ne (by decide), sampleAddr_ne (by decide),
   sampleAddr_ne (by decide), sampleAddr_ne (by decide), sampleAddr_ne (by decide)⟩

/-- Concrete dependency DAG on 4 subjects `x0 ← x1 ← x2 ← x3` (with `x2` depending on `x0, x1`
and `x3` depending on `x1, x2`), exercising every discharge tier of `k = 4` QuadJoin. -/
private def witnessDep (x y : Address) : Prop :=
  (x = witnessX1 ∧ y = witnessX0) ∨
  (x = witnessX2 ∧ (y = witnessX0 ∨ y = witnessX1)) ∨
  (x = witnessX3 ∧ (y = witnessX1 ∨ y = witnessX2))

/-- Concrete `AggrSemantics` over 64-byte `B2M16` `Address`es and `Fp5Model` residuals. -/
private def witnessSemV7 :
    AggrSemantics Address Address EvalAssumption Address Fp5Model DynamicLinkStatement LinkedCircuitEntry where
  Checked b _ _ _ x := b = witnessB ∧ (x = witnessX0 ∨ x = witnessX1 ∨ x = witnessX2 ∨ x = witnessX3)
  Dep := witnessDep
  BindingValid b := b = witnessB
  LiteralClassOf _ _ := False
  EvalValid _ _ _ := True
  DynamicLinkValid _ := True
  LinkedRecords _ _ _ _ := True
  residualMonoid := fp5ResidualMonoid
  shardCount _ := 1
  shardResidual _ _ := 0
  messagesAcc _ := 1
  checked_mono_ax _ h := h
  checked_discharge_eval _ _ h := h
  checked_discharge_eval_via_link _ _ _ _ h := h
  evalValid_mono_ax _ h := h
  checked_to_class h _ := False.elim h
  batch_balance_sound _ _ _ _ _ _ hZero _ _ := by
    change (1 : Fp5Model) + (0 + 0) = 0 at hZero
    simp only [add_zero] at hZero
    exact absurd hZero one_ne_zero

/-- Encode a 64-byte `sampleAddr` tag into a canonical `CheckEnv` witness public-claims row
`[1, bindingTag, nSubj, subjTags..., nAsm, asmTags...]`, framed via `Wire.encodeClaims`. -/
private def witnessCheckEnvRow (bTag : UInt8) (subjTags asmTags : List UInt8) : Array Goldilocks :=
  #[Goldilocks.ofNat 1, Goldilocks.ofNat bTag.toNat, Goldilocks.ofNat subjTags.length] ++
    (subjTags.map fun t => Goldilocks.ofNat t.toNat).toArray ++
    #[Goldilocks.ofNat asmTags.length] ++
    (asmTags.map fun t => Goldilocks.ofNat t.toNat).toArray

private def witnessCheckEnvClaimsBytes (bTag : UInt8) (subjTags asmTags : List UInt8) : ByteArray :=
  Wire.encodeClaims #[witnessCheckEnvRow bTag subjTags asmTags]

private def witnessRangeShardClaimsBytes (batchId shardIdx : Nat) : ByteArray :=
  Wire.encodeClaims #[#[Goldilocks.ofNat 3, Goldilocks.ofNat batchId, Goldilocks.ofNat shardIdx]]

private def witnessRangeStmtClaimsBytes (batchId lo hi : Nat) : ByteArray :=
  Wire.encodeClaims
    #[#[Goldilocks.ofNat 4, Goldilocks.ofNat batchId, Goldilocks.ofNat lo, Goldilocks.ofNat hi]]

/-- Parse a `CheckEnv` witness claim row `[1, bTag, nSubj, subj..., nAsm, asm...]` directly from
canonical `Wire.decodeClaims` bytes. -/
private def decodeWitnessCheckEnvClaims? (bs : ByteArray) :
    Option (UInt8 × List UInt8 × List UInt8) :=
  match Wire.decodeClaims bs with
  | some cs =>
    match cs.toList with
    | [row] =>
      match row.toList with
      | tag :: bF :: nSubjF :: rest =>
        if tag.val.toNat == 1 then
          let nSubj := nSubjF.val.toNat
          let subjsF := rest.take nSubj
          if subjsF.length == nSubj then
            match rest.drop nSubj with
            | nAsmF :: asmsF =>
              if asmsF.length == nAsmF.val.toNat then
                some (bF.val.toUInt8,
                      subjsF.map (fun g => g.val.toUInt8),
                      asmsF.map (fun g => g.val.toUInt8))
              else none
            | [] => none
          else none
        else none
      | _ => none
    | _ => none
  | none => none

/-- Parse a `RangeShard` witness claim row `[3, batchId, shardIdx]` from `Wire.decodeClaims`. -/
private def decodeWitnessRangeShardClaims? (bs : ByteArray) : Option (Nat × Nat) :=
  match Wire.decodeClaims bs with
  | some cs =>
    match cs.toList with
    | [row] =>
      match row.toList with
      | [tag, batchF, shardF] =>
        if tag.val.toNat == 3 then some (batchF.val.toNat, shardF.val.toNat) else none
      | _ => none
    | _ => none
  | none => none

/-- Parse a `RangeStmt` witness claim row `[4, batchId, lo, hi]` from `Wire.decodeClaims`. -/
private def decodeWitnessRangeStmtClaims? (bs : ByteArray) : Option (Nat × Nat × Nat) :=
  match Wire.decodeClaims bs with
  | some cs =>
    match cs.toList with
    | [row] =>
      match row.toList with
      | [tag, batchF, loF, hiF] =>
        if tag.val.toNat == 4 then some (batchF.val.toNat, loF.val.toNat, hiF.val.toNat) else none
      | _ => none
    | _ => none
  | none => none

private theorem validV7ClaimsBytes_of_single_row {bs : ByteArray} {cs : Array (Array Goldilocks)}
    {row : Array Goldilocks} {hd : Goldilocks} {tl : List Goldilocks}
    (hdec : Wire.decodeClaims bs = some cs) (hcs : cs.toList = [row])
    (hrow : row.toList = hd :: tl) :
    validV7ClaimsBytes bs = true := by
  unfold validV7ClaimsBytes
  rw [hdec]
  dsimp only
  rw [hcs]
  simp only [List.isEmpty_cons, Bool.not_false, List.all_cons, List.all_nil, Bool.and_true, hrow]

private theorem validV7ClaimsBytes_of_decodeCheckEnv {bs : ByteArray} {res}
    (h : decodeWitnessCheckEnvClaims? bs = some res) :
    validV7ClaimsBytes bs = true := by
  unfold decodeWitnessCheckEnvClaims? at h
  cases hdec : Wire.decodeClaims bs with
  | none => rw [hdec] at h; cases h
  | some cs =>
    rw [hdec] at h
    dsimp only at h
    cases hcs : cs.toList with
    | nil => rw [hcs] at h; cases h
    | cons row tail =>
      rw [hcs] at h
      cases tail with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        cases hrow : row.toList with
        | nil => rw [hrow] at h; cases h
        | cons hd tl => exact validV7ClaimsBytes_of_single_row hdec hcs hrow

private theorem validV7ClaimsBytes_of_decodeRangeShard {bs : ByteArray} {res}
    (h : decodeWitnessRangeShardClaims? bs = some res) :
    validV7ClaimsBytes bs = true := by
  unfold decodeWitnessRangeShardClaims? at h
  cases hdec : Wire.decodeClaims bs with
  | none => rw [hdec] at h; cases h
  | some cs =>
    rw [hdec] at h
    dsimp only at h
    cases hcs : cs.toList with
    | nil => rw [hcs] at h; cases h
    | cons row tail =>
      rw [hcs] at h
      cases tail with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        cases hrow : row.toList with
        | nil => rw [hrow] at h; cases h
        | cons hd tl => exact validV7ClaimsBytes_of_single_row hdec hcs hrow

private theorem validV7ClaimsBytes_of_decodeRangeStmt {bs : ByteArray} {res}
    (h : decodeWitnessRangeStmtClaims? bs = some res) :
    validV7ClaimsBytes bs = true := by
  unfold decodeWitnessRangeStmtClaims? at h
  cases hdec : Wire.decodeClaims bs with
  | none => rw [hdec] at h; cases h
  | some cs =>
    rw [hdec] at h
    dsimp only at h
    cases hcs : cs.toList with
    | nil => rw [hcs] at h; cases h
    | cons row tail =>
      rw [hcs] at h
      cases tail with
      | cons _ _ => cases h
      | nil =>
        dsimp only at h
        cases hrow : row.toList with
        | nil => rw [hrow] at h; cases h
        | cons hd tl => exact validV7ClaimsBytes_of_single_row hdec hcs hrow

/-- Concrete Pure `v7` claim-frame validator genuinely decoding `claimsBytes` via
`Wire.decodeClaims` and checking exact tag + field structure (rejects empty, truncated,
trailing, unframed, or unknown-tag bytes). -/
private def validWitnessClaimFrame (claimsBytes : ByteArray) : Bool :=
  (decodeWitnessCheckEnvClaims? claimsBytes).isSome ||
  (decodeWitnessRangeShardClaims? claimsBytes).isSome ||
  (decodeWitnessRangeStmtClaims? claimsBytes).isSome

/-- Concrete Pure `v7` child verification predicate: validates BOTH the layout-8 `vkBytes`
header (`validateV7KeyHeader`) AND the canonical bincode-decoded `claimsBytes` frame
(`validWitnessClaimFrame`, strictly non-ignoring). -/
private def witnessChildVerifyV7 (vkBytes claimsBytes : ByteArray) : Prop :=
  (validateV7KeyHeader vkBytes false).isOk = true ∧
  validWitnessClaimFrame claimsBytes = true

/-- Concrete `ClaimsBindingV7` genuinely parsing `claimsBytes` via `Wire.decodeClaims` and
binding decoded tags directly to `(mode, S, A)` on `.checkEnv`, `(batchId, lo, hi)` on
`.rangeStmt`, `(batchId, shardIdx)` on Shape `10` shards, and `expectedMultiStarkClaim` on
Shape `17` `DynamicLinkStatement`. -/
private def witnessClaimsBindingV7 : ClaimsBindingV7 where
  stmtClaimsBind bs stmt :=
    match stmt with
    | .checkEnv mode S A _ _ _ =>
      ∃ bTag subjTags asmTags,
        decodeWitnessCheckEnvClaims? bs = some (bTag, subjTags, asmTags) ∧
        mode = .validated (sampleAddr bTag) ∧
        (∀ x, S x ↔ ∃ t ∈ subjTags, x = sampleAddr t) ∧
        (∀ y, A y ↔ ∃ t ∈ asmTags, y = sampleAddr t)
    | .rangeStmt batchId lo hi _ =>
      decodeWitnessRangeStmtClaims? bs = some (batchId, lo, hi)
    | .dynamicLinkStmt s =>
      validV7ClaimsBytes bs = true ∧
      ∃ rows : Array (Array Goldilocks),
        Wire.decodeClaims bs = some rows ∧
        ∃ row ∈ rows.toList, row.map (fun g => g.val) = s.expectedMultiStarkClaim
    | .bindingStmt _ | .catalogStmt _ | .evalDischargerStmt _ _ _ => False
  rangeShardClaimsBind bs batchId shardIdx :=
    decodeWitnessRangeShardClaims? bs = some (batchId, shardIdx)
  stmt_valid_claims := by
    intro bs stmt h
    cases stmt with
    | checkEnv _ _ _ _ _ _ =>
      obtain ⟨_, _, _, hdec, _, _, _⟩ := h
      exact validV7ClaimsBytes_of_decodeCheckEnv hdec
    | rangeStmt _ _ _ _ => exact validV7ClaimsBytes_of_decodeRangeStmt h
    | dynamicLinkStmt _ => exact h.1
    | bindingStmt _ => exact False.elim h
    | catalogStmt _ => exact False.elim h
    | evalDischargerStmt _ _ _ => exact False.elim h
  dynamicLink_exact_claim := fun h => h.2
  rangeShard_valid_claims := fun h => validV7ClaimsBytes_of_decodeRangeShard h

/-- Concrete `VerifiedChildProofV7` carrying the actual Pure `v7` layout-8 `sampleValidV7Vk`
header (`Fp^5`, `lb=3, mla=4, lfp=8, q=187, qpow=28, pinning=1`), canonical bincode-encoded
`claimsBytes`, and `Address.b2m16Pure` digests. -/
private def witnessProofV7Of (claimsBytes : ByteArray)
    (hFrame : validV7ClaimsBytes claimsBytes = true)
    (hValid : validWitnessClaimFrame claimsBytes = true) :
    VerifiedChildProofV7 witnessChildVerifyV7 where
  vkBytes := sampleValidV7Vk
  claimsBytes := claimsBytes
  allowZk := false
  vkHeaderOk := sampleValidV7Vk_valid
  claimsFrameOk := hFrame
  verified := ⟨sampleValidV7Vk_valid, hValid⟩

private def witnessProofOfCheckEnv (bs : ByteArray) {res}
    (h : decodeWitnessCheckEnvClaims? bs = some res) :
    VerifiedChildProofV7 witnessChildVerifyV7 :=
  witnessProofV7Of bs (validV7ClaimsBytes_of_decodeCheckEnv h)
    (by simp [validWitnessClaimFrame, h])

private def witnessProofOfRangeShard (bs : ByteArray) {res}
    (h : decodeWitnessRangeShardClaims? bs = some res) :
    VerifiedChildProofV7 witnessChildVerifyV7 :=
  witnessProofV7Of bs (validV7ClaimsBytes_of_decodeRangeShard h)
    (by simp [validWitnessClaimFrame, h])

private def witnessProofOfRangeStmt (bs : ByteArray) {res}
    (h : decodeWitnessRangeStmtClaims? bs = some res) :
    VerifiedChildProofV7 witnessChildVerifyV7 :=
  witnessProofV7Of bs (validV7ClaimsBytes_of_decodeRangeStmt h)
    (by simp [validWitnessClaimFrame, h])

private def witnessBatchClaim :
    Nat → ValidatorMode Address → (Address → Prop) → (Address → Prop) →
    (Address → Prop) → (EvalAssumption → Prop) → Prop :=
  fun _ _ _ _ _ _ => False

/-- Concrete non-vacuous Shape `19` (`quadFlat`) tree joining 4 disjoint conditional leaves
`({x0}, ∅)`, `({x1}, {x0})`, `({x2}, {x0, x1})`, `({x3}, {x1, x2})` into unconditional root
`({x0, x1, x2, x3}, ∅)` with `rootShape? = some .quadFlat` (`code = 19`), where every leaf
and child proof carries canonical `Wire.encodeClaims` bytes explicitly bound to its statement. -/
private def witnessQuad19Tree :
    AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB)
        (fun x => x = witnessX0 ∨ x = witnessX1 ∨ x = witnessX2 ∨ x = witnessX3)
        (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :=
  let hne := witnessX_pairwise_ne
  let cb0 := witnessCheckEnvClaimsBytes 0 [1] []
  let cb1 := witnessCheckEnvClaimsBytes 0 [2] [1]
  let cb2 := witnessCheckEnvClaimsBytes 0 [3] [1, 2]
  let cb3 := witnessCheckEnvClaimsBytes 0 [4] [2, 3]
  let hdec0 : decodeWitnessCheckEnvClaims? cb0 = some (0, [1], []) := by decide +kernel
  let hdec1 : decodeWitnessCheckEnvClaims? cb1 = some (0, [2], [1]) := by decide +kernel
  let hdec2 : decodeWitnessCheckEnvClaims? cb2 = some (0, [3], [1, 2]) := by decide +kernel
  let hdec3 : decodeWitnessCheckEnvClaims? cb3 = some (0, [4], [2, 3]) := by decide +kernel
  let vp0 := witnessProofOfCheckEnv cb0 hdec0
  let vp1 := witnessProofOfCheckEnv cb1 hdec1
  let vp2 := witnessProofOfCheckEnv cb2 hdec2
  let vp3 := witnessProofOfCheckEnv cb3 hdec3
  let hb0 : LeafClaimsBind witnessClaimsBindingV7 cb0 (.validated witnessB)
      (fun x => x = witnessX0) (fun _ => False) (fun _ => False) (fun _ => False) :=
    ⟨0, [1], [], hdec0, rfl, fun _ => by simp [witnessX0], fun _ => by simp⟩
  let hb1 : LeafClaimsBind witnessClaimsBindingV7 cb1 (.validated witnessB)
      (fun x => x = witnessX1) (fun y => y = witnessX0) (fun _ => False) (fun _ => False) :=
    ⟨0, [2], [1], hdec1, rfl, fun _ => by simp [witnessX1], fun _ => by simp [witnessX0]⟩
  let hb2 : LeafClaimsBind witnessClaimsBindingV7 cb2 (.validated witnessB)
      (fun x => x = witnessX2) (fun y => y = witnessX0 ∨ y = witnessX1)
      (fun _ => False) (fun _ => False) :=
    ⟨0, [3], [1, 2], hdec2, rfl, fun _ => by simp [witnessX2],
      fun _ => by simp [witnessX0, witnessX1]⟩
  let hb3 : LeafClaimsBind witnessClaimsBindingV7 cb3 (.validated witnessB)
      (fun x => x = witnessX3) (fun y => y = witnessX1 ∨ y = witnessX2)
      (fun _ => False) (fun _ => False) :=
    ⟨0, [4], [2, 3], hdec3, rfl, fun _ => by simp [witnessX3],
      fun _ => by simp [witnessX1, witnessX2]⟩
  let l0 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX0) (fun _ => False)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp0 hb0
      { unlinked := rfl
        disjoint := fun _ _ h => h
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inl hx⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hne.1
          · exact absurd h hne.2.1
          · exact absurd h hne.2.2.1 }
  let l1 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX1) (fun y => y = witnessX0)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp1 hb1
      { unlinked := rfl
        disjoint := fun x hx hy => hne.1 (hy.symm.trans hx)
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inr (Or.inl hx)⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr hy
          · exact absurd h hne.2.2.2.1
          · exact absurd h hne.2.2.2.2.1 }
  let l2 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX2)
        (fun y => y = witnessX0 ∨ y = witnessX1)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp2 hb2
      { unlinked := rfl
        disjoint := fun x hx hy => by
          rcases hy with h0 | h1
          · exact hne.2.1 (h0.symm.trans hx)
          · exact hne.2.2.2.1 (h1.symm.trans hx)
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inr (Or.inr (Or.inl hx))⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨_, hy⟩ | ⟨h, _⟩
          · exact absurd h.symm hne.2.2.2.1
          · exact Or.inr hy
          · exact absurd h hne.2.2.2.2.2 }
  let l3 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX3)
        (fun y => y = witnessX1 ∨ y = witnessX2)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp3 hb3
      { unlinked := rfl
        disjoint := fun x hx hy => by
          rcases hy with h1 | h2
          · exact hne.2.2.2.2.1 (h1.symm.trans hx)
          · exact hne.2.2.2.2.2 (h2.symm.trans hx)
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inr (Or.inr (Or.inr hx))⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩
          · exact absurd h.symm hne.2.2.2.2.1
          · exact absurd h.symm hne.2.2.2.2.2
          · exact Or.inr hy }
  .quadFlat false false false false rfl
    vp0 vp1 vp2 vp3 hb0 hb1 hb2 hb3
    l0 l1 l2 l3
    { subjects_iff := fun _ => Iff.rfl
      a0_preserved := fun _ h => h
      discharge_1 := fun _ h _ => h
      discharge_2 := fun _ h _ => h
      discharge_3 := fun _ h _ => Or.inr h
      assumptions_sub := fun _ h => False.elim h
      disjoint_01 := fun _ h0 h1 => hne.1 (h0.symm.trans h1)
      disjoint_02 := fun _ h0 h2 => hne.2.1 (h0.symm.trans h2)
      disjoint_03 := fun _ h0 h3 => hne.2.2.1 (h0.symm.trans h3)
      disjoint_12 := fun _ h1 h2 => hne.2.2.2.1 (h1.symm.trans h2)
      disjoint_13 := fun _ h1 h3 => hne.2.2.2.2.1 (h1.symm.trans h3)
      disjoint_23 := fun _ h2 h3 => hne.2.2.2.2.2 (h2.symm.trans h3) }
    (fun _ => by tauto)

/-- Concrete non-vacuous Shape `20` (`quadStructural`) tree joining 4 children with overlapping
subjects (`x0` in both child `0` and child `1`, illustrating duplicate-ownership harmlessness)
into an unconditional root with `rootShape? = some .quadStructural` (`code = 20`), with every
leaf and child proof's `claimsBytes` bound to its statement via `witnessClaimsBindingV7`. -/
private def witnessQuad20Tree :
    AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB)
        (fun x => x = witnessX0 ∨ x = witnessX1 ∨ x = witnessX2 ∨ x = witnessX3)
        (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) :=
  let hne := witnessX_pairwise_ne
  let cb0 := witnessCheckEnvClaimsBytes 0 [1] []
  let cb1 := witnessCheckEnvClaimsBytes 0 [1, 2] []
  let cb2 := witnessCheckEnvClaimsBytes 0 [3] [1, 2]
  let cb3 := witnessCheckEnvClaimsBytes 0 [4] [2, 3]
  let hdec0 : decodeWitnessCheckEnvClaims? cb0 = some (0, [1], []) := by decide +kernel
  let hdec1 : decodeWitnessCheckEnvClaims? cb1 = some (0, [1, 2], []) := by decide +kernel
  let hdec2 : decodeWitnessCheckEnvClaims? cb2 = some (0, [3], [1, 2]) := by decide +kernel
  let hdec3 : decodeWitnessCheckEnvClaims? cb3 = some (0, [4], [2, 3]) := by decide +kernel
  let vp0 := witnessProofOfCheckEnv cb0 hdec0
  let vp1 := witnessProofOfCheckEnv cb1 hdec1
  let vp2 := witnessProofOfCheckEnv cb2 hdec2
  let vp3 := witnessProofOfCheckEnv cb3 hdec3
  let hb0 : LeafClaimsBind witnessClaimsBindingV7 cb0 (.validated witnessB)
      (fun x => x = witnessX0) (fun _ => False) (fun _ => False) (fun _ => False) :=
    ⟨0, [1], [], hdec0, rfl, fun _ => by simp [witnessX0], fun _ => by simp⟩
  let hb1 : LeafClaimsBind witnessClaimsBindingV7 cb1 (.validated witnessB)
      (fun x => x = witnessX0 ∨ x = witnessX1) (fun _ => False)
      (fun _ => False) (fun _ => False) :=
    ⟨0, [1, 2], [], hdec1, rfl, fun _ => by simp [witnessX0, witnessX1], fun _ => by simp⟩
  let hb2 : LeafClaimsBind witnessClaimsBindingV7 cb2 (.validated witnessB)
      (fun x => x = witnessX2) (fun y => y = witnessX0 ∨ y = witnessX1)
      (fun _ => False) (fun _ => False) :=
    ⟨0, [3], [1, 2], hdec2, rfl, fun _ => by simp [witnessX2],
      fun _ => by simp [witnessX0, witnessX1]⟩
  let hb3 : LeafClaimsBind witnessClaimsBindingV7 cb3 (.validated witnessB)
      (fun x => x = witnessX3) (fun y => y = witnessX1 ∨ y = witnessX2)
      (fun _ => False) (fun _ => False) :=
    ⟨0, [4], [2, 3], hdec3, rfl, fun _ => by simp [witnessX3],
      fun _ => by simp [witnessX1, witnessX2]⟩
  let c0 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX0) (fun _ => False)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp0 hb0
      { unlinked := rfl
        disjoint := fun _ _ h => h
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inl hx⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
          · exact absurd h hne.1
          · exact absurd h hne.2.1
          · exact absurd h hne.2.2.1 }
  -- Child 1 intentionally re-owns `x0` alongside `x1` (permitted in Shape 20 structural join).
  let c1 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX0 ∨ x = witnessX1) (fun _ => False)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp1 hb1
      { unlinked := rfl
        disjoint := fun _ _ h => h
        checked_under_cond := fun _ x hx => by
          rcases hx with h0 | h1
          · exact ⟨rfl, Or.inl h0⟩
          · exact ⟨rfl, Or.inr (Or.inl h1)⟩
        closed := fun x y hx hDep => by
          rcases hx with rfl | rfl
          · rcases hDep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact absurd h hne.1
            · exact absurd h hne.2.1
            · exact absurd h hne.2.2.1
          · rcases hDep with ⟨_, hy⟩ | ⟨h, _⟩ | ⟨h, _⟩
            · exact Or.inl (Or.inl hy)
            · exact absurd h hne.2.2.2.1
            · exact absurd h hne.2.2.2.2.1 }
  let c2 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX2)
        (fun y => y = witnessX0 ∨ y = witnessX1)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp2 hb2
      { unlinked := rfl
        disjoint := fun x hx hy => by
          rcases hy with h0 | h1
          · exact hne.2.1 (h0.symm.trans hx)
          · exact hne.2.2.2.1 (h1.symm.trans hx)
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inr (Or.inr (Or.inl hx))⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨_, hy⟩ | ⟨h, _⟩
          · exact absurd h.symm hne.2.2.2.1
          · exact Or.inr hy
          · exact absurd h hne.2.2.2.2.2 }
  let c3 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.checkEnv (.validated witnessB) (fun x => x = witnessX3)
        (fun y => y = witnessX1 ∨ y = witnessX2)
        (fun _ => False) (fun _ => False) (fun _ => False)) :=
    .leaf vp3 hb3
      { unlinked := rfl
        disjoint := fun x hx hy => by
          rcases hy with h1 | h2
          · exact hne.2.2.2.2.1 (h1.symm.trans hx)
          · exact hne.2.2.2.2.2 (h2.symm.trans hx)
        checked_under_cond := fun _ x hx => ⟨rfl, Or.inr (Or.inr (Or.inr hx))⟩
        closed := fun x y hx hDep => by
          subst hx
          rcases hDep with ⟨h, _⟩ | ⟨h, _⟩ | ⟨_, hy⟩
          · exact absurd h.symm hne.2.2.2.2.1
          · exact absurd h.symm hne.2.2.2.2.2
          · exact Or.inr hy }
  .quadStructural false true false false rfl
    vp0 vp1 vp2 vp3 hb0 hb1 hb2 hb3
    c0 c1 c2 c3
    { subjects_iff := fun _ => by tauto
      a0_preserved := fun _ h => h
      discharge_1 := fun _ h _ => False.elim h
      discharge_2 := fun _ h _ => by
        rcases h with h0 | h1
        · exact Or.inl h0
        · exact Or.inr (Or.inr h1)
      discharge_3 := fun _ h _ => by
        rcases h with h1 | h2
        · exact Or.inr (Or.inl (Or.inr h1))
        · exact Or.inr (Or.inr h2)
      assumptions_sub := fun _ h => False.elim h }
    (fun _ => by tauto)

/-- Concrete 4-way contiguous `Fp5Model` range tree (`[0, 1) + [1, 2) + [2, 3) + [3, 4) -> [0, 4)`)
built from Shape `10` (`rangeLeaf`) and Shape `11` (`rangeJoin`) with claim-bound shard and
range-statement proofs. -/
private def witnessRangeQuadTree :
    AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.rangeStmt 0 0 4
        (((rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 0 1 +
           rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 1 2) +
          rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 2 3) +
         rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 3 4)) :=
  let hs0 : decodeWitnessRangeShardClaims? (witnessRangeShardClaimsBytes 0 0) = some (0, 0) := by decide +kernel
  let hs1 : decodeWitnessRangeShardClaims? (witnessRangeShardClaimsBytes 0 1) = some (0, 1) := by decide +kernel
  let hs2 : decodeWitnessRangeShardClaims? (witnessRangeShardClaimsBytes 0 2) = some (0, 2) := by decide +kernel
  let hs3 : decodeWitnessRangeShardClaims? (witnessRangeShardClaimsBytes 0 3) = some (0, 3) := by decide +kernel
  let hp01 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 0 1) = some (0, 0, 1) := by decide +kernel
  let hp12 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 1 2) = some (0, 1, 2) := by decide +kernel
  let hp02 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 0 2) = some (0, 0, 2) := by decide +kernel
  let hp23 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 2 3) = some (0, 2, 3) := by decide +kernel
  let hp03 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 0 3) = some (0, 0, 3) := by decide +kernel
  let hp34 : decodeWitnessRangeStmtClaims? (witnessRangeStmtClaimsBytes 0 3 4) = some (0, 3, 4) := by decide +kernel
  let s0 := witnessProofOfRangeShard (witnessRangeShardClaimsBytes 0 0) hs0
  let s1 := witnessProofOfRangeShard (witnessRangeShardClaimsBytes 0 1) hs1
  let s2 := witnessProofOfRangeShard (witnessRangeShardClaimsBytes 0 2) hs2
  let s3 := witnessProofOfRangeShard (witnessRangeShardClaimsBytes 0 3) hs3
  let p01 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 0 1) hp01
  let p12 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 1 2) hp12
  let p02 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 0 2) hp02
  let p23 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 2 3) hp23
  let p03 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 0 3) hp03
  let p34 := witnessProofOfRangeStmt (witnessRangeStmtClaimsBytes 0 3 4) hp34
  let r01 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.rangeStmt 0 0 1 (rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 0 1)) :=
    .rangeLeaf [s0] (by decide) (by decide) rfl
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hs0)
  let r12 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.rangeStmt 0 1 2 (rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 1 2)) :=
    .rangeLeaf [s1] (by decide) (by decide) rfl
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hs1)
  let r23 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.rangeStmt 0 2 3 (rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 2 3)) :=
    .rangeLeaf [s2] (by decide) (by decide) rfl
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hs2)
  let r34 : AcceptedAggrTreeV7 witnessChildVerifyV7 witnessClaimsBindingV7 witnessSemV7 witnessBatchClaim
      (.rangeStmt 0 3 4 (rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 3 4)) :=
    .rangeLeaf [s3] (by decide) (by decide) rfl
      (fun i hi => by
        have hi0 : i = 0 := by simp at hi; omega
        subst hi0; exact hs3)
  let r02 := AcceptedAggrTreeV7.rangeJoin p01 p12 hp01 hp12 r01 r12
  let r03 := AcceptedAggrTreeV7.rangeJoin p02 p23 hp02 hp23 r02 r23
  AcceptedAggrTreeV7.rangeJoin p03 p34 hp03 hp34 r03 r34

/-- **Negative Control (Red-Team A7):** `witnessChildVerifyV7` rejects empty and unframed
`claimsBytes` (`ByteArray.empty`, `ByteArray.mk #[10]`), and `LeafClaimsBind witnessClaimsBindingV7`
rejects valid claim frames whose subject or assumption sets disagree with the claimed statement. -/
theorem witnessChildVerifyV7_rejects_invalid_and_mismatched_claims :
    ¬ witnessChildVerifyV7 sampleValidV7Vk ByteArray.empty ∧
    ¬ witnessChildVerifyV7 sampleValidV7Vk (ByteArray.mk #[10]) ∧
    ¬ LeafClaimsBind witnessClaimsBindingV7 (witnessCheckEnvClaimsBytes 0 [2] [])
        (.validated witnessB) (fun x => x = witnessX0) (fun _ => False)
        (fun _ => False) (fun _ => False) ∧
    ¬ LeafClaimsBind witnessClaimsBindingV7 (witnessCheckEnvClaimsBytes 0 [1] [2])
        (.validated witnessB) (fun x => x = witnessX0) (fun _ => False)
        (fun _ => False) (fun _ => False) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have hf : validWitnessClaimFrame ByteArray.empty = false := by decide +kernel
    unfold witnessChildVerifyV7 at h
    rw [hf] at h
    exact Bool.noConfusion h.2
  · intro h
    have hf : validWitnessClaimFrame (ByteArray.mk #[10]) = false := by decide +kernel
    unfold witnessChildVerifyV7 at h
    rw [hf] at h
    exact Bool.noConfusion h.2
  · rintro ⟨bTag, subjTags, asmTags, hdec, _, hS, _⟩
    have hEq : decodeWitnessCheckEnvClaims? (witnessCheckEnvClaimsBytes 0 [2] []) =
        some (0, [2], []) := by decide +kernel
    rw [hEq] at hdec
    injection hdec with htuple
    have hSubj : subjTags = [2] := by
      have := congrArg (fun p => p.2.1) htuple
      exact this.symm
    subst hSubj
    have hmem := (hS witnessX0).mp rfl
    simp only [List.mem_singleton, exists_eq_left] at hmem
    exact witnessX_pairwise_ne.1 hmem
  · rintro ⟨bTag, subjTags, asmTags, hdec, _, _, hA⟩
    have hEq : decodeWitnessCheckEnvClaims? (witnessCheckEnvClaimsBytes 0 [1] [2]) =
        some (0, [1], [2]) := by decide +kernel
    rw [hEq] at hdec
    injection hdec with htuple
    have hAsm : asmTags = [2] := by
      have := congrArg (fun p => p.2.2) htuple
      exact this.symm
    subst hAsm
    exact (hA witnessX1).mpr ⟨2, by simp, rfl⟩

/-- **Concrete Non-Vacuity Witness (`acceptedAggrTreeV7_quadJoin_nonvacuous`):**
Constructively inhabits `AcceptedAggrTreeV7` over real Pure `v7` `sampleValidV7Vk` headers,
canonical `Wire.encodeClaims` claim frames, and 64-byte `Address`es, exercising **Shape `19`
(`quadFlat`)**, **Shape `20` (`quadStructural`)**, and **Shapes `10–11` (`Fp5Model` contiguous
4-range folding `[0,4)`)**, and applying `acceptedAggrTreeV7_sound`, `acceptedAggrTreeV7_checkEnv_sound`,
`acceptedAggrTreeV7_checkEnv_treeOrder`, and `acceptedAggrTreeV7_range_contiguity_sound` to derive
unconditional root soundness across all four DAG-ordered subjects `x0, x1, x2, x3` with
`dynamicLinkDischarges = 0` and every child proof's claims verified & bound. -/
theorem acceptedAggrTreeV7_quadJoin_nonvacuous :
    let S := fun x => x = witnessX0 ∨ x = witnessX1 ∨ x = witnessX2 ∨ x = witnessX3
    let Valid : Address → (Address → Prop) → Address → Prop :=
      fun b _ x => b = witnessB ∧ S x
    (witnessQuad19Tree.rootShape? = some .quadFlat ∧
     AggrShapeV7.quadFlat.code = 19 ∧
     witnessQuad19Tree.verificationCount = 8 ∧
     witnessQuad19Tree.dynamicLinkDischarges = 0 ∧
     witnessQuad19Tree.inOrderCheckEnvLeaves.length = 4 ∧
     TreeOrderDischarged witnessQuad19Tree.inOrderCheckEnvLeaves S (fun _ => False) ∧
     AggrNodeHolds witnessSemV7
       (.checkEnv (.validated witnessB) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
     (∀ x, S x → Valid witnessB (fun _ => False) x)) ∧
    (witnessQuad20Tree.rootShape? = some .quadStructural ∧
     AggrShapeV7.quadStructural.code = 20 ∧
     witnessQuad20Tree.verificationCount = 8 ∧
     witnessQuad20Tree.dynamicLinkDischarges = 0 ∧
     witnessQuad20Tree.inOrderCheckEnvLeaves.length = 4 ∧
     TreeOrderDischarged witnessQuad20Tree.inOrderCheckEnvLeaves S (fun _ => False) ∧
     AggrNodeHolds witnessSemV7
       (.checkEnv (.validated witnessB) S (fun _ => False) (fun _ => False) (fun _ => False) (fun _ => False)) ∧
     (∀ x, S x → Valid witnessB (fun _ => False) x)) ∧
    (witnessRangeQuadTree.rootShape? = some (.ofBase .rangeJoin) ∧
     witnessRangeQuadTree.dynamicLinkDischarges = 0 ∧
     (((rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 0 1 +
        rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 1 2) +
       rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 2 3) +
      rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 3 4) =
      rangeSum fp5ResidualMonoid (witnessSemV7.shardResidual 0) 0 4) := by
  have hStep : ∀ b Ax (leaf : OrderedLeaf Address),
      (∀ x, leaf.S x → witnessSemV7.Checked b Ax (fun _ => False) (fun _ => False) x) →
      (∀ x y, leaf.S x → witnessSemV7.Dep x y → leaf.S y ∨ leaf.A y) →
      (∀ a, leaf.A a → (b = witnessB ∧ (a = witnessX0 ∨ a = witnessX1 ∨ a = witnessX2 ∨ a = witnessX3))) →
      ∀ s, leaf.S s → (b = witnessB ∧ (s = witnessX0 ∨ s = witnessX1 ∨ s = witnessX2 ∨ s = witnessX3)) :=
    fun _ _ _ hChk _ _ s hs => hChk s hs
  have hSound19 := acceptedAggrTreeV7_sound witnessQuad19Tree
  have hChk19 := acceptedAggrTreeV7_checkEnv_sound hStep rfl witnessQuad19Tree
  have hOrd19 := acceptedAggrTreeV7_checkEnv_treeOrder witnessQuad19Tree
  have hSound20 := acceptedAggrTreeV7_sound witnessQuad20Tree
  have hChk20 := acceptedAggrTreeV7_checkEnv_sound hStep rfl witnessQuad20Tree
  have hOrd20 := acceptedAggrTreeV7_checkEnv_treeOrder witnessQuad20Tree
  have hRng := acceptedAggrTreeV7_range_contiguity_sound witnessRangeQuadTree
  exact ⟨⟨rfl, rfl, rfl, hChk19.2, rfl, hOrd19.1, hSound19.2.2.2.2.1, hChk19.1⟩,
         ⟨rfl, rfl, rfl, hChk20.2, rfl, hOrd20.1, hSound20.2.2.2.2.1, hChk20.1⟩,
         ⟨rfl, hRng.2.2, hRng.2.1⟩⟩

/-! ## 8. Mechanical `#guard_msgs` Axiom Fences (Strictly `⊆ [propext, Classical.choice, Quot.sound]`) -/

/-- info: 'Ix.Cert.Aggr.witnessChildVerifyV7_rejects_invalid_and_mismatched_claims' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms witnessChildVerifyV7_rejects_invalid_and_mismatched_claims

/-- info: 'Ix.Cert.Aggr.aggregationV7_ast_shape_dispatch_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregationV7_ast_shape_dispatch_ok

/-- info: 'Ix.Cert.Aggr.aggregateV7Program_ast_pinned' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateV7Program_ast_pinned

/-- info: 'Ix.Cert.Aggr.aggregateV7Program_no_blake3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggregateV7Program_no_blake3

/-- info: 'Ix.Cert.Aggr.aggr_range_telescoping_v7_quad' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggr_range_telescoping_v7_quad

/-- info: 'Ix.Cert.Aggr.quadJoinRel_iff_three_left_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadJoinRel_iff_three_left_joins

/-- info: 'Ix.Cert.Aggr.quadJoinRel_iff_balanced_joins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadJoinRel_iff_balanced_joins

/-- info: 'Ix.Cert.Aggr.quadStructuralJoinRel_of_merkleDischarge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadStructuralJoinRel_of_merkleDischarge

/-- info: 'Ix.Cert.Aggr.aggrDerivation21_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation21_invariant

/-- info: 'Ix.Cert.Aggr.aggrDerivation21_iff_derivation19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms aggrDerivation21_iff_derivation19

/-- info: 'Ix.Cert.Aggr.quadJoin_sound_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadJoin_sound_19

/-- info: 'Ix.Cert.Aggr.quadJoin_sound_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms quadJoin_sound_20

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_checkEnv_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_linked_checkEnv_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_linked_checkEnv_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_catalog_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_catalog_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_dynamicLink_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_dynamicLink_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_range_contiguity_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_range_contiguity_sound

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_checkEnv_treeOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_checkEnv_treeOrder

/-- info: 'Ix.Cert.Aggr.acceptedAggrTreeV7_quadJoin_nonvacuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms acceptedAggrTreeV7_quadJoin_nonvacuous

end Ix.Cert.Aggr
