import MultiStark.Program
import Ix.Cert.MultiStark.Types
import Ix.Cert.MultiStark.FieldModel
import Cryptix.CertiFRI.P3.GoldilocksExt5
import Aiur.Library.Bytes.Correctness
import Aiur.Optimized.Observed
import Ix.Address.Pure

/-! # MultiStark Recursive Verifier Program Pinning & Representation Seams (`ProgramPin`)

Pins the deployed `MultiStark.recursionSource` and `MultiStark.recursionProgram` ASTs by
kernel-checked proofs (`decide` / `rfl`) and defines the value representations and
BLAKE3 collision escape connecting observed `MultiStark::verify_multi_stark_proof`
executions to `Ix.Cert.MultiStark`.

Zero `sorry`, zero `native_decide`, zero `bv_decide`, standard axioms only.
-/

namespace Ix.Cert.MultiStarkRefinement

open Aiur Aiur.Generic Aiur.Modules
open Ix.Cert.MultiStark

/-! ## 1. Structural AST Inspection Predicates (Kernel-Reducible Mutual Recursion) -/

mutual
/-- Collect all callee names appearing anywhere inside an Aiur `Generic.Expr`. -/
def exprCalls {α : Type} : Generic.Expr α → List String
  | .literal _ | .var _ | .global _ _ => []
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs =>
      exprListCalls xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x | .control _ x =>
      exprCalls x
  | .letValue _ v b | .binary _ v b =>
      exprCalls v ++ exprCalls b
  | .call name _ args =>
      name :: exprListCalls args
  | .matchValue s arms =>
      exprCalls s ++ exprArmsCalls arms

def exprListCalls {α : Type} : List (Generic.Expr α) → List String
  | [] => []
  | x :: xs => exprCalls x ++ exprListCalls xs

def exprArmsCalls {α : Type} : List (Generic.Pattern α × Generic.Expr α) → List String
  | [] => []
  | (_, e) :: arms => exprCalls e ++ exprArmsCalls arms
end

mutual
/-- Count how many `assert_eq!` builtins appear inside an Aiur `Generic.Expr`. -/
def exprAssertCount {α : Type} : Generic.Expr α → Nat
  | .literal _ | .var _ | .global _ _ => 0
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs =>
      exprListAssertCount xs
  | .builtin (.assertEq _) xs =>
      1 + exprListAssertCount xs
  | .builtin _ xs =>
      exprListAssertCount xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x | .control _ x =>
      exprAssertCount x
  | .letValue _ v b | .binary _ v b =>
      exprAssertCount v + exprAssertCount b
  | .call _ _ args =>
      exprListAssertCount args
  | .matchValue s arms =>
      exprAssertCount s + exprArmsAssertCount arms

def exprListAssertCount {α : Type} : List (Generic.Expr α) → Nat
  | [] => 0
  | x :: xs => exprAssertCount x + exprListAssertCount xs

def exprArmsAssertCount {α : Type} : List (Generic.Pattern α × Generic.Expr α) → Nat
  | [] => 0
  | (_, e) :: arms => exprAssertCount e + exprArmsAssertCount arms
end

/-- Extract all literal match-arm patterns of the top-level (or nested) `matchValue` on `expr`. -/
def exprMatchLitArms : Generic.Expr Nat → List Nat
  | .matchValue _ arms =>
      arms.filterMap fun
        | (.literal n, _) => some n
        | _ => none
  | .letValue _ _ body => exprMatchLitArms body
  | .control _ body => exprMatchLitArms body
  | _ => []

/-- Look up a function by module name and function name inside a `Modules.Program`. -/
def findModuleFunction? {α : Type} (prog : Modules.Program α)
    (modName fnName : String) : Option (Generic.Function α) := do
  let m ← prog.findModule? modName
  match m.body with
  | .definitions defs => defs.program.findFunction? fnName
  | Modules.Body.alias _ => none

/-- Check whether `prog` contains module `modName` defining function `fnName`. -/
def hasModuleFunction {α : Type} (prog : Modules.Program α) (modName fnName : String) : Bool :=
  (findModuleFunction? prog modName fnName).isSome

/-- Check whether function `modName::fnName` in `prog` contains calls to every name in `callees`
and at least `minAsserts` `assert_eq!` constraints. -/
def fnHasCallsAndAsserts {α : Type} (prog : Modules.Program α)
    (modName fnName : String) (callees : List String) (minAsserts : Nat) : Bool :=
  match findModuleFunction? prog modName fnName with
  | none => false
  | some fdecl =>
      let calls := exprCalls fdecl.body
      callees.all (fun c => calls.contains c) && decide (minAsserts ≤ exprAssertCount fdecl.body)

/-! ## 2. `Program.map` Preservation Lemmas (lifting `Nat` pins to `_root_.MultiStark.F`) -/

mutual
theorem exprCalls_map {α β : Type} (f : α → β) :
    ∀ (e : Generic.Expr α), exprCalls (e.map f) = exprCalls e
  | .literal _ => by simp [Generic.Expr.map, exprCalls]
  | .var _ => by simp [Generic.Expr.map, exprCalls]
  | .global _ _ => by simp [Generic.Expr.map, exprCalls]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs | .builtin _ xs => by
      simp only [Generic.Expr.map, exprCalls]
      exact exprListCalls_map f xs
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x | .control _ x => by
      simp only [Generic.Expr.map, exprCalls]
      exact exprCalls_map f x
  | .letValue _ v b | .binary _ v b => by
      simp only [Generic.Expr.map, exprCalls, exprCalls_map f v, exprCalls_map f b]
  | .call _ _ args => by
      simp only [Generic.Expr.map, exprCalls, exprListCalls_map f args]
  | .matchValue s arms => by
      simp only [Generic.Expr.map, exprCalls, exprCalls_map f s, exprArmsCalls_map f arms]

theorem exprListCalls_map {α β : Type} (f : α → β) :
    ∀ (xs : List (Generic.Expr α)), exprListCalls (xs.map (Generic.Expr.map f)) = exprListCalls xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, exprListCalls, exprCalls_map f x, exprListCalls_map f xs]

theorem exprArmsCalls_map {α β : Type} (f : α → β) :
    ∀ (arms : List (Generic.Pattern α × Generic.Expr α)),
      exprArmsCalls (arms.map fun arm => (arm.1.map f, arm.2.map f)) = exprArmsCalls arms
  | [] => rfl
  | (_, e) :: arms => by
      simp only [List.map_cons, exprArmsCalls, exprCalls_map f e, exprArmsCalls_map f arms]
end

mutual
theorem exprAssertCount_map {α β : Type} (f : α → β) :
    ∀ (e : Generic.Expr α), exprAssertCount (e.map f) = exprAssertCount e
  | .literal _ => by simp [Generic.Expr.map, exprAssertCount]
  | .var _ => by simp [Generic.Expr.map, exprAssertCount]
  | .global _ _ => by simp [Generic.Expr.map, exprAssertCount]
  | .tuple xs | .array xs | .construct _ _ _ xs | .constructAs _ _ _ xs
  | .record _ xs | .update _ xs => by
      simp only [Generic.Expr.map, exprAssertCount]
      exact exprListAssertCount_map f xs
  | .builtin op xs => by
      cases op <;> simp only [Generic.Expr.map, exprAssertCount, exprListAssertCount_map f xs]
  | .repeat x _ | .index x _ | .slice x _ _ | .member x _
  | .project x _ | .store x | .load x | .hint _ x _ | .neg x | .control _ x => by
      simp only [Generic.Expr.map, exprAssertCount]
      exact exprAssertCount_map f x
  | .letValue _ v b | .binary _ v b => by
      simp only [Generic.Expr.map, exprAssertCount, exprAssertCount_map f v, exprAssertCount_map f b]
  | .call _ _ args => by
      simp only [Generic.Expr.map, exprAssertCount]
      exact exprListAssertCount_map f args
  | .matchValue s arms => by
      simp only [Generic.Expr.map, exprAssertCount, exprAssertCount_map f s, exprArmsAssertCount_map f arms]

theorem exprListAssertCount_map {α β : Type} (f : α → β) :
    ∀ (xs : List (Generic.Expr α)),
      exprListAssertCount (xs.map (Generic.Expr.map f)) = exprListAssertCount xs
  | [] => rfl
  | x :: xs => by
      simp only [List.map_cons, exprListAssertCount, exprAssertCount_map f x,
        exprListAssertCount_map f xs]

theorem exprArmsAssertCount_map {α β : Type} (f : α → β) :
    ∀ (arms : List (Generic.Pattern α × Generic.Expr α)),
      exprArmsAssertCount (arms.map fun arm => (arm.1.map f, arm.2.map f)) =
        exprArmsAssertCount arms
  | [] => rfl
  | (_, e) :: arms => by
      simp only [List.map_cons, exprArmsAssertCount, exprAssertCount_map f e,
        exprArmsAssertCount_map f arms]
end

private theorem list_find?_map_pred {α β : Type} (g : α → β) (p : β → Bool) (q : α → Bool)
    (hpq : ∀ a, p (g a) = q a) (xs : List α) :
    (xs.map g).find? p = (xs.find? q).map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.find?_cons, hpq]
    cases q x <;> simp [ih]

theorem findModuleFunction?_map {α β : Type} (f : α → β) (prog : Modules.Program α)
    (modName fnName : String) :
    findModuleFunction? (prog.map f) modName fnName =
      (findModuleFunction? prog modName fnName).map (fun fd => { fd with body := fd.body.map f }) := by
  unfold findModuleFunction? Modules.Program.findModule? Modules.Program.map
  rw [list_find?_map_pred _ _ (fun m => m.name == modName) (fun _ => rfl)]
  cases h : prog.modules.find? (fun m => m.name == modName) with
  | none => rfl
  | some m =>
    simp only [Option.map_some, bind, Option.bind]
    cases hm : m.body with
    | definitions d =>
      simp only [Modules.Definitions.map, Generic.Program.findFunction?, Generic.Program.map]
      exact list_find?_map_pred
        (fun (fd : Generic.Function α) => { fd with body := fd.body.map f })
        (fun (fd : Generic.Function β) => fd.name == fnName)
        (fun (fd : Generic.Function α) => fd.name == fnName)
        (fun _ => rfl) d.program.functions
    | «alias» _ => rfl

theorem fnHasCallsAndAsserts_map {α β : Type} (f : α → β) (prog : Modules.Program α)
    (modName fnName : String) (callees : List String) (minAsserts : Nat) :
    fnHasCallsAndAsserts (prog.map f) modName fnName callees minAsserts =
      fnHasCallsAndAsserts prog modName fnName callees minAsserts := by
  unfold fnHasCallsAndAsserts
  rw [findModuleFunction?_map]
  cases findModuleFunction? prog modName fnName with
  | none => rfl
  | some fdecl =>
    simp only [Option.map_some, exprCalls_map, exprAssertCount_map]

theorem findModule?_map_none {α β : Type} (f : α → β) (prog : Modules.Program α) (modName : String)
    (h : prog.findModule? modName = none) :
    (prog.map f).findModule? modName = none := by
  unfold Modules.Program.findModule? Modules.Program.map at *
  rw [list_find?_map_pred _ _ (fun m => m.name == modName) (fun _ => rfl), h]
  rfl

theorem findModule?_append_none {α : Type} (p q : Modules.Program α) (modName : String)
    (hp : p.findModule? modName = none) (hq : q.findModule? modName = none) :
    (p.append q).findModule? modName = none := by
  unfold Modules.Program.findModule? Modules.Program.append at *
  rw [List.find?_append, hp, hq]
  rfl

theorem findModuleFunction?_append_right {α : Type} (p q : Modules.Program α)
    (modName fnName : String) (hNotInP : p.findModule? modName = none) :
    findModuleFunction? (p.append q) modName fnName = findModuleFunction? q modName fnName := by
  unfold findModuleFunction? Modules.Program.findModule? Modules.Program.append at *
  rw [List.find?_append, hNotInP]
  rfl

/-! ## 3. Kernel-Checked Pinning of `MultiStark.recursionSource` and `MultiStark.recursionProgram` -/

/-- All nine MultiStark verifier modules present in `MultiStark.recursionSource`. -/
def recursionModuleNames : List String :=
  ["ProofDeserialize", "SystemDeserialize", "Pcs", "StarkIO",
   "StarkHash", "Mmcs", "StarkVerifier", "Transcript", "MultiStark"]

/-- Required core functions of the recursive Multi-STARK verifier. -/
def recursionCoreFunctions : List (String × String) :=
  [ ("MultiStark", "verify_multi_stark_proof")
  , ("StarkIO", "read_byte_stream")
  , ("SystemDeserialize", "read_system")
  , ("SystemDeserialize", "read_sys_circuit")
  , ("SystemDeserialize", "read_opt_idx_n")
  , ("SystemDeserialize", "lookup_groups_count")
  , ("ProofDeserialize", "read_u64_at")
  , ("ProofDeserialize", "read_batch")
  , ("ProofDeserialize", "read_proof")
  , ("Transcript", "ch_sample8")
  , ("Transcript", "ch_sample_field")
  , ("Transcript", "ch_sample_ext")
  , ("Transcript", "ch_sample_bits")
  , ("Transcript", "batch_fiat_shamir")
  , ("Transcript", "shard_fiat_shamir")
  , ("StarkHash", "v6_merkle_leaf_cv")
  , ("StarkHash", "v6_merkle_compress_cv")
  , ("StarkHash", "v6_transcript_batch_cv")
  , ("StarkHash", "b3_dk_hash")
  , ("StarkHash", "b3_rows")
  , ("StarkHash", "b3_to_digest")
  , ("Mmcs", "mmcs_verify_multi")
  , ("Pcs", "eg3_inv_nonzero")
  , ("Pcs", "tensor_weights")
  , ("Pcs", "rows_pop")
  , ("Pcs", "fri_fold2")
  , ("Pcs", "ro_fold_1pt")
  , ("Pcs", "ro_fold_2pt")
  , ("Pcs", "bucket_update_1pt")
  , ("Pcs", "bucket_update_2pt")
  , ("Pcs", "finalize_buckets")
  , ("Pcs", "pcs_fri_verify")
  , ("StarkVerifier", "ext_is_zero")
  , ("StarkVerifier", "two_adic_gen")
  , ("StarkVerifier", "quotient_degree_of")
  , ("StarkVerifier", "eval_at")
  , ("StarkVerifier", "ood_composition")
  , ("StarkVerifier", "ood_loop")
  , ("StarkVerifier", "claims_acc")
  , ("StarkVerifier", "messages_acc")
  , ("StarkVerifier", "assert_shard_count_ok")
  , ("StarkVerifier", "assert_row_budget")
  , ("StarkVerifier", "rows_budget_le")
  , ("StarkVerifier", "shard_budget_rows")
  , ("StarkVerifier", "batch_budget_rows")
  , ("StarkVerifier", "budget_le")
  , ("StarkVerifier", "checked_mul")
  , ("StarkVerifier", "checked_add")
  , ("StarkVerifier", "assert_unpinned_shards")
  , ("StarkVerifier", "pins_ok")
  , ("StarkVerifier", "pinning_point_ok")
  , ("StarkVerifier", "split_pins")
  , ("Transcript", "pinned_fiat_shamir")
  , ("StarkVerifier", "at_most_row_bound")
  , ("StarkVerifier", "rom_lanes_of")
  , ("StarkVerifier", "circuit_memseg_width")
  , ("StarkVerifier", "circuit_row_weights")
  , ("StarkVerifier", "system_rom_widths")
  , ("StarkVerifier", "batch_rows")
  , ("StarkVerifier", "lookups_ok")
  , ("StarkVerifier", "assert_batch_bounds")
  , ("StarkVerifier", "bytes8_le")
  , ("StarkVerifier", "assert_closure_pairs_n")
  , ("StarkVerifier", "assert_closure_pairs")
  , ("SystemDeserialize", "assert_pinning_budget")
  , ("StarkVerifier", "headers_claims_stats")
  , ("StarkVerifier", "assert_no_forbidden_memseg")
  , ("StarkVerifier", "assert_closure_widths_loop")
  , ("StarkVerifier", "assert_closure_widths_ok")
  , ("StarkVerifier", "assert_u64s_zero")
  , ("StarkVerifier", "verify_shard")
  , ("StarkVerifier", "verify_shards")
  , ("StarkVerifier", "verify_batch")
  , ("StarkVerifier", "verify_batch_at")
  , ("StarkVerifier", "read_claims")
  ]

/-- Required Goldilocks library functions (including strict nonzero inverse guards). -/
def goldilocksCoreFunctions : List (String × String) :=
  [ ("Goldilocks", "gl_val")
  , ("Goldilocks", "gl_lt_p")
  , ("Goldilocks", "gl_to_bytes")
  , ("Goldilocks", "gl_inverse")
  , ("Goldilocks", "gl_inv_nonzero")
  , ("Goldilocks", "eg_inverse")
  , ("Goldilocks", "eg_inv_nonzero")
  , ("Goldilocks", "eg_div")
  , ("Goldilocks", "eg_div_nonzero")
  , ("Goldilocks", "eg_eq")
  ]

/-- Kernel-checked pin: every required MultiStark module and verifier function exists in
`MultiStark.recursionSource`. -/
theorem recursionSource_core_functions_present :
    recursionModuleNames.all (fun m => (MultiStark.recursionSource.findModule? m).isSome) = true ∧
    recursionCoreFunctions.all (fun p => hasModuleFunction MultiStark.recursionSource p.1 p.2) = true := by
  decide

/-- Kernel-checked pin: every required Goldilocks library function (including strict nonzero
inverse guards `gl_inv_nonzero`, `eg_inv_nonzero`, `eg_div_nonzero`) exists with its required
`assert_eq!` constraints in `Aiur.Library.Field.Goldilocks.declarations`. -/
theorem goldilocksLibrary_nonzero_inverses_pinned :
    goldilocksCoreFunctions.all (fun p =>
      hasModuleFunction Aiur.Library.Field.Goldilocks.declarations p.1 p.2) = true ∧
    fnHasCallsAndAsserts Aiur.Library.Field.Goldilocks.declarations "Goldilocks" "gl_inv_nonzero" [] 1 = true ∧
    fnHasCallsAndAsserts Aiur.Library.Field.Goldilocks.declarations "Goldilocks" "eg_inv_nonzero"
      ["gl_inv_nonzero"] 0 = true ∧
    fnHasCallsAndAsserts Aiur.Library.Field.Goldilocks.declarations "Goldilocks" "eg_div_nonzero"
      ["eg_mul", "eg_inv_nonzero"] 0 = true := by
  decide

/-- Required calls inside `MultiStark::verify_multi_stark_proof`. -/
def entryRequiredCalls : List String :=
  ["StarkIO::read_byte_stream", "Blake3::hash", "Blake3::pack_digest",
   "SystemDeserialize::read_system", "StarkVerifier::read_claims", "StarkVerifier::verify_batch_at"]

/-- Required calls inside `StarkVerifier::verify_batch`. -/
def verifyBatchRequiredCalls : List String :=
  ["assert_shard_count_ok", "assert_batch_bounds", "assert_row_budget",
   "assert_closure_pairs", "assert_no_forbidden_memseg", "assert_closure_widths_ok",
   "assert_unsegmented_rom_shards_ok",
   "sys_pinning", "Transcript::batch_fiat_shamir", "pins_ok", "Transcript::pinned_fiat_shamir",
   "messages_acc", "verify_shards", "ext_is_zero", "batch_claims"]

/-- Required calls inside `StarkVerifier::verify_shard`. -/
def verifyShardRequiredCalls : List String :=
  ["UInt32::less_than_fields", "assert_u64s_zero", "UInt64::is_zero",
   "Transcript::shard_fiat_shamir", "claims_acc", "SystemDeserialize::assert_circuits_qd_ok",
   "ood_loop", "pinning_point_ok", "split_pins", "Pcs::pcs_fri_verify", "last_acc"]

/-- Required calls inside `StarkVerifier::assert_row_budget`: under pinning, the checked `u64` row
sums and actual claim statistics (`headers_claims_stats`, Vector C) compared with the row and round
budgets; without pinning, the rule for a batch of several shards (`assert_unpinned_shards`). -/
def rowBudgetRequiredCalls : List String :=
  ["headers_claims_stats", "SystemDeserialize::u64_max",
   "checked_mul", "checked_add", "message_len_max", "batch_budget_rows",
   "rows_budget_le", "budget_le", "assert_unpinned_shards"]

/-- Required calls inside `StarkVerifier::assert_unpinned_shards`: the 128-bit unique-decoding
floor and the checked products of the key's lookup rounds at `2^16` shards. -/
def unpinnedShardsRequiredCalls : List String :=
  ["UInt32::less_than_fields", "SystemDeserialize::u64_max", "field_max",
   "checked_mul", "checked_add", "lookups_total", "message_len_max", "budget_le"]

/-- Required calls inside `StarkVerifier::budget_le`. -/
def budgetLeRequiredCalls : List String :=
  ["UInt64::sub_with_borrow"]

/-- Required calls inside `StarkVerifier::checked_mul`. -/
def checkedMulRequiredCalls : List String :=
  ["UInt64::mul", "UInt64::is_zero"]

/-- Required calls inside `SystemDeserialize::read_sys_circuit` (structural fixed-table invariants:
`main_width > 0`, `preprocessed_width == 0 ↔ preprocessed_height == 0`, `preprocessed_height` zero or
a power of two `≤ 2^(32 - log_blowup)`, `Stage2`/public-in-`zeros` isolation, derived
`max_constraint_degree`, `quotientFits`, and `circuit_zeta_ub` for Vector E pinning). -/
def readSysCircuitRequiredCalls : List String :=
  ["byte_popcount", "Fields::is_zero", "UInt32::less_than_fields",
   "validate_sys_circuit", "circuit_zeta_ub"]

/-- Required calls inside `SystemDeserialize::read_opt_idx_n` (requires `has_commit == 1` whenever
a preprocessed index is present). -/
def readOptIdxNRequiredCalls : List String :=
  ["read_vk_u16", "read_opt_idx_n"]

/-- Required calls inside `StarkVerifier::assert_closure_pairs_n`. -/
def closurePairsNRequiredCalls : List String :=
  ["UInt32::less_than_fields", "Goldilocks::gl_lt_p", "bytes8_le"]

/-- Required calls inside `StarkVerifier::assert_closure_widths_ok`. -/
def closureWidthsOkRequiredCalls : List String :=
  ["system_rom_widths", "assert_closure_widths_loop", "UInt32::less_than_fields"]

/-- Required calls inside `Pcs::rows_pop`. -/
def rowsPopRequiredCalls : List String :=
  ["Goldilocks::gl_lt_p"]

/-- Required calls inside `Pcs::finalize_buckets`. -/
def finalizeBucketsRequiredCalls : List String :=
  ["eg3_inv_nonzero", "eg3_eq"]

/-- Required calls inside `StarkVerifier::ood_loop`: the trace height `pow2(l)` of the
proof's log degree `l = UInt8::to_field(ld8)` that the fixed-table assertion compares, the
out-of-domain composition and quotient check, and the recursion over the circuits. -/
def oodLoopRequiredCalls : List String :=
  ["UInt8::to_field", "pow2", "trace_selectors", "ood_composition", "quotient_eval",
   "Pcs::eg3_eq", "ood_loop"]

/-- AST-level pin predicate on any MultiStark verifier program: checks entry point,
`SystemDeserialize::{read_sys_circuit, read_opt_idx_n}`, `verify_batch`, `verify_shard` (including
its security-floor and zero-bit PoW canonicalization checks), `assert_closure_pairs_n`,
`assert_closure_widths_ok`, `Pcs::eg3_inv_nonzero`, `Pcs::rows_pop`, `Pcs::finalize_buckets`, and
`StarkVerifier::ood_loop` (whose ten assertions include the fixed-table height binding,
`OodLoopBindsFixedHeights`), the stage-1 pinning functions (`pins_ok`,
`Transcript::pinned_fiat_shamir`, `pinning_point_ok`, `split_pins`) and the row-budget check
`assert_row_budget` retain all mandatory subcalls and `assert_eq!` constraints. -/
def RecursionVerifierAstPinned {α : Type} (prog : Modules.Program α) : Bool :=
  fnHasCallsAndAsserts prog "MultiStark" "verify_multi_stark_proof" entryRequiredCalls 3 &&
  fnHasCallsAndAsserts prog "SystemDeserialize" "read_system" ["assert_circuits_qd_ok", "assert_pinning_budget"] 8 &&
  fnHasCallsAndAsserts prog "SystemDeserialize" "read_sys_circuit" readSysCircuitRequiredCalls 8 &&
  fnHasCallsAndAsserts prog "SystemDeserialize" "read_opt_idx_n" readOptIdxNRequiredCalls 2 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_batch" verifyBatchRequiredCalls 10 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "assert_row_budget" rowBudgetRequiredCalls 2 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "assert_unpinned_shards" unpinnedShardsRequiredCalls 2 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "budget_le" budgetLeRequiredCalls 0 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "checked_mul" checkedMulRequiredCalls 0 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "verify_shard" verifyShardRequiredCalls 32 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "assert_closure_pairs_n" closurePairsNRequiredCalls 16 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "assert_closure_widths_ok" closureWidthsOkRequiredCalls 1 &&
  fnHasCallsAndAsserts prog "Pcs" "pcs_fri_verify" ["UInt32::less_than_fields", "tensor_num_challenges"] 10 &&
  fnHasCallsAndAsserts prog "Pcs" "eg3_inv_nonzero" ["Goldilocks::eg_inv_nonzero"] 0 &&
  fnHasCallsAndAsserts prog "Pcs" "rows_pop" rowsPopRequiredCalls 1 &&
  fnHasCallsAndAsserts prog "Pcs" "finalize_buckets" finalizeBucketsRequiredCalls 1 &&
  fnHasCallsAndAsserts prog "StarkVerifier" "ood_loop" oodLoopRequiredCalls 10

/-- Kernel-checked AST pin of the deployed `MultiStark.recursionSource`. -/
theorem recursionSource_ast_pinned :
    RecursionVerifierAstPinned MultiStark.recursionSource = true := by
  decide

/-! ## The fixed-table height binding of `StarkVerifier::ood_loop`

A circuit with a fixed (preprocessed) table must be proved at its table's height: `ood_loop`
asserts `(1 - Fields::is_zero(ph)) * (height - ph) = 0`, with `height = pow2(l)` and `l` the
circuit's log degree from the proof. Without it the recursion circuit accepted inner proofs
whose fixed tables were not bound to their heights (a historical soundness bug). The count
pin in `RecursionVerifierAstPinned` sees the assertion's removal; `OodLoopBindsFixedHeights`
sees its exact form, and `MutationControl` shows that dropping it breaks both. -/

mutual
/-- Whether `p` holds of some subexpression of an Aiur `Generic.Expr`. -/
def exprSomeSub {α : Type} (p : Generic.Expr α → Bool) : Generic.Expr α → Bool
  | e@(.literal _) | e@(.var _) | e@(.global _ _) => p e
  | e@(.tuple xs) | e@(.array xs) | e@(.construct _ _ _ xs) | e@(.constructAs _ _ _ xs)
  | e@(.record _ xs) | e@(.update _ xs) | e@(.builtin _ xs) =>
      p e || exprListSomeSub p xs
  | e@(.repeat x _) | e@(.index x _) | e@(.slice x _ _) | e@(.member x _)
  | e@(.project x _) | e@(.store x) | e@(.load x) | e@(.hint _ x _) | e@(.neg x)
  | e@(.control _ x) =>
      p e || exprSomeSub p x
  | e@(.letValue _ v b) | e@(.binary _ v b) =>
      p e || exprSomeSub p v || exprSomeSub p b
  | e@(.call _ _ args) =>
      p e || exprListSomeSub p args
  | e@(.matchValue s arms) =>
      p e || exprSomeSub p s || exprArmsSomeSub p arms

def exprListSomeSub {α : Type} (p : Generic.Expr α → Bool) : List (Generic.Expr α) → Bool
  | [] => false
  | x :: xs => exprSomeSub p x || exprListSomeSub p xs

def exprArmsSomeSub {α : Type} (p : Generic.Expr α → Bool) :
    List (Generic.Pattern α × Generic.Expr α) → Bool
  | [] => false
  | (_, e) :: arms => exprSomeSub p e || exprArmsSomeSub p arms
end

/-- `Fields::is_zero(ph)`. -/
def isIsZeroOfPh : Generic.Expr Nat → Bool
  | .call "Fields::is_zero" _ [.var "ph"] => true
  | _ => false

/-- `assert_eq!(g * (height - ph), 0)` with `Fields::is_zero(ph)` in `g`: a circuit with a
fixed table (`ph ≠ 0`) has height `ph`. -/
def isFixedHeightAssert : Generic.Expr Nat → Bool
  | .builtin (.assertEq _) [.binary .mul g (.binary .sub (.var "height") (.var "ph")), .literal 0] =>
      exprSomeSub isIsZeroOfPh g
  | _ => false

/-- `let height = pow2(l)`. -/
def isHeightOfLogDegree : Generic.Expr Nat → Bool
  | .letValue (.bind "height") (.call "pow2" _ [.var "l"]) _ => true
  | _ => false

/-- `let l = UInt8::to_field(ld8)`: the log degree read from the proof. -/
def isLogDegreeField : Generic.Expr Nat → Bool
  | .letValue (.bind "l") (.call "UInt8::to_field" _ [.var "ld8"]) _ => true
  | _ => false

/-- `StarkVerifier::ood_loop` binds each circuit's fixed table to its height. -/
def OodLoopBindsFixedHeights (prog : Modules.Program Nat) : Bool :=
  match findModuleFunction? prog "StarkVerifier" "ood_loop" with
  | none => false
  | some f =>
    exprSomeSub isFixedHeightAssert f.body && exprSomeSub isHeightOfLogDegree f.body &&
      exprSomeSub isLogDegreeField f.body

/-- Kernel-checked pin: the deployed `ood_loop` binds fixed tables to their heights. -/
theorem recursionSource_ood_loop_binds_fixed_heights :
    OodLoopBindsFixedHeights MultiStark.recursionSource = true := by
  decide

/-- None of the MultiStark-owned modules appear in the library prefix of `withLibraries`. -/
theorem libraries_disjoint_multistark :
    let libPrefix : Modules.Program Fp :=
      (Aiur.Library.Blake3.Goldilocks.program.append
        (Aiur.Library.Option.declarations.toField Fp)).append
        Aiur.Library.Field.Goldilocks.program
    libPrefix.findModule? "MultiStark" = none ∧
    libPrefix.findModule? "SystemDeserialize" = none ∧
    libPrefix.findModule? "StarkVerifier" = none ∧
    libPrefix.findModule? "Pcs" = none := by
  have hb1 : Aiur.Library.Blake3.Goldilocks.program.findModule? "MultiStark" = none := rfl
  have hb2 : Aiur.Library.Blake3.Goldilocks.program.findModule? "SystemDeserialize" = none := rfl
  have hb3 : Aiur.Library.Blake3.Goldilocks.program.findModule? "StarkVerifier" = none := rfl
  have hb4 : Aiur.Library.Blake3.Goldilocks.program.findModule? "Pcs" = none := rfl
  have ho : Aiur.Library.Option.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Option.declarations.findModule? "SystemDeserialize" = none ∧
      Aiur.Library.Option.declarations.findModule? "StarkVerifier" = none ∧
      Aiur.Library.Option.declarations.findModule? "Pcs" = none := by
    decide
  have hf : Aiur.Library.Field.Goldilocks.declarations.findModule? "MultiStark" = none ∧
      Aiur.Library.Field.Goldilocks.declarations.findModule? "SystemDeserialize" = none ∧
      Aiur.Library.Field.Goldilocks.declarations.findModule? "StarkVerifier" = none ∧
      Aiur.Library.Field.Goldilocks.declarations.findModule? "Pcs" = none := by
    decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply findModule?_append_none
    · exact findModule?_append_none _ _ _ hb1 (findModule?_map_none _ _ _ ho.1)
    · exact findModule?_map_none _ _ _ hf.1
  · apply findModule?_append_none
    · exact findModule?_append_none _ _ _ hb2 (findModule?_map_none _ _ _ ho.2.1)
    · exact findModule?_map_none _ _ _ hf.2.1
  · apply findModule?_append_none
    · exact findModule?_append_none _ _ _ hb3 (findModule?_map_none _ _ _ ho.2.2.1)
    · exact findModule?_map_none _ _ _ hf.2.2.1
  · apply findModule?_append_none
    · exact findModule?_append_none _ _ _ hb4 (findModule?_map_none _ _ _ ho.2.2.2)
    · exact findModule?_map_none _ _ _ hf.2.2.2

/-- Kernel-checked AST pin lifted to the actual Goldilocks `MultiStark.recursionProgram`. -/
theorem recursionProgram_ast_pinned :
    RecursionVerifierAstPinned MultiStark.recursionProgram = true := by
  have hdisj := libraries_disjoint_multistark
  unfold MultiStark.recursionProgram MultiStark.withLibraries RecursionVerifierAstPinned
  unfold fnHasCallsAndAsserts
  rw [findModuleFunction?_append_right _ _ "MultiStark" _ hdisj.1]
  rw [findModuleFunction?_append_right _ _ "SystemDeserialize" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "SystemDeserialize" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "SystemDeserialize" _ hdisj.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  rw [findModuleFunction?_append_right _ _ "Pcs" _ hdisj.2.2.2]
  rw [findModuleFunction?_append_right _ _ "Pcs" _ hdisj.2.2.2]
  rw [findModuleFunction?_append_right _ _ "Pcs" _ hdisj.2.2.2]
  rw [findModuleFunction?_append_right _ _ "Pcs" _ hdisj.2.2.2]
  rw [findModuleFunction?_append_right _ _ "StarkVerifier" _ hdisj.2.2.1]
  have hsrc := recursionSource_ast_pinned
  unfold RecursionVerifierAstPinned fnHasCallsAndAsserts at hsrc
  have h1 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "MultiStark" "verify_multi_stark_proof" entryRequiredCalls 3
  have h1s := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "SystemDeserialize" "read_system" ["assert_circuits_qd_ok", "assert_pinning_budget"] 8
  have h1a := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "SystemDeserialize" "read_sys_circuit" readSysCircuitRequiredCalls 8
  have h1b := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "SystemDeserialize" "read_opt_idx_n" readOptIdxNRequiredCalls 2
  have h2 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "verify_batch" verifyBatchRequiredCalls 10
  have h2a := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "assert_row_budget" rowBudgetRequiredCalls 2
  have h2d := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "assert_unpinned_shards" unpinnedShardsRequiredCalls 2
  have h2b := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "budget_le" budgetLeRequiredCalls 0
  have h2c := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "checked_mul" checkedMulRequiredCalls 0
  have h3 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "verify_shard" verifyShardRequiredCalls 32
  have h4 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "assert_closure_pairs_n" closurePairsNRequiredCalls 16
  have h5 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "assert_closure_widths_ok" closureWidthsOkRequiredCalls 1
  have h5p := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "Pcs" "pcs_fri_verify" ["UInt32::less_than_fields", "tensor_num_challenges"] 10
  have h6 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "Pcs" "eg3_inv_nonzero" ["Goldilocks::eg_inv_nonzero"] 0
  have h7 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "Pcs" "rows_pop" rowsPopRequiredCalls 1
  have h8 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "Pcs" "finalize_buckets" finalizeBucketsRequiredCalls 1
  have h9 := fnHasCallsAndAsserts_map (Nat.cast : Nat → Fp) MultiStark.recursionSource
    "StarkVerifier" "ood_loop" oodLoopRequiredCalls 10
  unfold fnHasCallsAndAsserts at h1 h1s h1a h1b h2 h2a h2d h2b h2c h3 h4 h5 h5p h6 h7 h8 h9
  unfold Modules.Program.toField
  rw [h1, h1s, h1a, h1b, h2, h2a, h2d, h2b, h2c, h3, h4, h5, h5p, h6, h7, h8, h9]
  exact hsrc

/-! ## 4. Public Digest Packing (`64 B` `B2M16` + Legacy `32 B` `AddressV05`), Value Representations, and Collision Escape -/

/-- Entry point name of the recursive verifier program. -/
def verifyMultiStarkEntry : String := "MultiStark::verify_multi_stark_proof"

/-- Entry point name of the `64 B` `B2M16` hash function in `v7` recursive verifier circuits. -/
def b2m16HashEntry : String := "B2M16::hash"

/-- Legacy entry point name of the `32 B` BLAKE3 hash function in `MultiStark.recursionProgram`. -/
def blake3HashEntry : String := "Blake3::hash"

/-- Canonical `Lists::Node<UInt8::U8>` byte-stream enum instance symbol. -/
def byteStreamEnumSymbol : String := "${\"name\":\"Lists::Node\",\"types\":[\"field\"]}"

/-- Sixteen-word little-endian packing of a `64 B` `B2M16` `Address` into Goldilocks field elements
(`16 × u32`, every word strictly below `2^32 < p = 2^64 - 2^32 + 1`). -/
def packDigest16 (a : Address) : Fin 16 → Fp := fun i =>
  let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((b (4 * i.val) + 256 * b (4 * i.val + 1) + 65536 * b (4 * i.val + 2) +
    16777216 * b (4 * i.val + 3) : Nat) : Fp)

/-- The `Aiur.SourceValue Fp` representation of a `[Field; 16]` `64 B` `B2M16` public digest argument. -/
def digest16SourceValue (d : Fin 16 → Fp) : Aiur.SourceValue Fp :=
  .tuple (List.ofFn fun i => .field (d i))

/-- Legacy eight-word little-endian packing of a `32 B` digest into Goldilocks field elements
(`Blake3::pack_digest`). -/
def packDigest8 (a : Address) : Fin 8 → Fp := fun i =>
  let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((b (4 * i.val) + 256 * b (4 * i.val + 1) + 65536 * b (4 * i.val + 2) +
    16777216 * b (4 * i.val + 3) : Nat) : Fp)

/-- Legacy eight-word little-endian packing of a `32 B` `AddressV05` into Goldilocks field elements. -/
def packDigest8V05 (a : AddressV05) : Fin 8 → Fp := fun i =>
  let b (k : Nat) : Nat := (a.hash.data.getD k 0).toNat
  ((b (4 * i.val) + 256 * b (4 * i.val + 1) + 65536 * b (4 * i.val + 2) +
    16777216 * b (4 * i.val + 3) : Nat) : Fp)

/-- The `Aiur.SourceValue Fp` representation of a legacy `[Field; 8]` public digest argument. -/
def digest8SourceValue (d : Fin 8 → Fp) : Aiur.SourceValue Fp :=
  .tuple (List.ofFn fun i => .field (d i))

/-- Every `Address.b2m16Pure` (`64 B` `B2M16`) digest has exact byte length `64`. -/
theorem address_b2m16Pure_size (x : ByteArray) : (Address.b2m16Pure x).hash.size = 64 :=
  Address.b2m16Pure_size x

/-- Transition alias: `Address.blake3Pure` is definitionally `Address.b2m16Pure`, so every
`Address.blake3Pure` digest has exact byte length `64`. -/
theorem address_blake3Pure_size (x : ByteArray) : (Address.blake3Pure x).hash.size = 64 :=
  Address.b2m16Pure_size x

/-- Legacy `v0.5` `AddressV05.blake3Pure` digest has exact byte length `32`. -/
theorem addressV05_blake3Pure_size (x : ByteArray) : (AddressV05.blake3Pure x).hash.size = 32 :=
  (Blake3.Pure.hash x).property

/-- Packing a `64 B` `B2M16` `Address` into 16 Goldilocks field elements is injective: each
32-bit word is strictly below `2^32 < p = 2^64 - 2^32 + 1`. -/
theorem packDigest16_inj {a b : Address}
    (ha64 : a.hash.size = 64) (hb64 : b.hash.size = 64)
    (h : packDigest16 a = packDigest16 b) : a = b := by
  have hdata : a.hash.data = b.hash.data := by
    apply Array.ext
    · change a.hash.size = b.hash.size; rw [ha64, hb64]
    · intro k hk1 hk2
      have hk64 : k < 64 := by change k < a.hash.size at hk1; omega
      set wi : Fin 16 := ⟨k / 4, by omega⟩
      have hwi := congrFun h wi
      unfold packDigest16 at hwi
      have hba : ∀ j < 64, (a.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hbb : ∀ j < 64, (b.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hwi_val : wi.val = k / 4 := rfl
      have h0a := hba (4 * wi.val) (by omega)
      have h1a := hba (4 * wi.val + 1) (by omega)
      have h2a := hba (4 * wi.val + 2) (by omega)
      have h3a := hba (4 * wi.val + 3) (by omega)
      have h0b := hbb (4 * wi.val) (by omega)
      have h1b := hbb (4 * wi.val + 1) (by omega)
      have h2b := hbb (4 * wi.val + 2) (by omega)
      have h3b := hbb (4 * wi.val + 3) (by omega)
      have hltA : (a.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (a.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (a.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (a.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hltB : (b.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (b.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (b.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (b.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hwi
      rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hmod
      have hbyte : (a.hash.data.getD k 0).toNat = (b.hash.data.getD k 0).toNat := by
        have hrem : k = 4 * wi.val ∨ k = 4 * wi.val + 1 ∨
            k = 4 * wi.val + 2 ∨ k = 4 * wi.val + 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · rw [h0]; omega
        · rw [h1]; omega
        · rw [h2]; omega
        · rw [h3]; omega
      have hgetA : a.hash.data.getD k 0 = a.hash.data[k] := by
        unfold Array.getD; simp only [hk1, ↓reduceDIte]; rfl
      have hgetB : b.hash.data.getD k 0 = b.hash.data[k] := by
        unfold Array.getD; simp only [hk2, ↓reduceDIte]; rfl
      rw [hgetA, hgetB] at hbyte
      exact UInt8.toNat_inj.mp hbyte
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha; cases hb
  simp only at hdata
  subst hdata
  rfl

/-- Packing a legacy `32 B` `Address` into 8 Goldilocks field elements is injective: each 32-bit
word is strictly below `2^32 < p = 2^64 - 2^32 + 1`. -/
theorem packDigest8_inj {a b : Address}
    (ha32 : a.hash.size = 32) (hb32 : b.hash.size = 32)
    (h : packDigest8 a = packDigest8 b) : a = b := by
  have hdata : a.hash.data = b.hash.data := by
    apply Array.ext
    · change a.hash.size = b.hash.size; rw [ha32, hb32]
    · intro k hk1 hk2
      have hk32 : k < 32 := by change k < a.hash.size at hk1; omega
      set wi : Fin 8 := ⟨k / 4, by omega⟩
      have hwi := congrFun h wi
      unfold packDigest8 at hwi
      have hba : ∀ j < 32, (a.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hbb : ∀ j < 32, (b.hash.data.getD j 0).toNat < 256 := fun j _ => UInt8.toNat_lt _
      have hwi_val : wi.val = k / 4 := rfl
      have h0a := hba (4 * wi.val) (by omega)
      have h1a := hba (4 * wi.val + 1) (by omega)
      have h2a := hba (4 * wi.val + 2) (by omega)
      have h3a := hba (4 * wi.val + 3) (by omega)
      have h0b := hbb (4 * wi.val) (by omega)
      have h1b := hbb (4 * wi.val + 1) (by omega)
      have h2b := hbb (4 * wi.val + 2) (by omega)
      have h3b := hbb (4 * wi.val + 3) (by omega)
      have hltA : (a.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (a.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (a.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (a.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hltB : (b.hash.data.getD (4 * wi.val) 0).toNat +
          256 * (b.hash.data.getD (4 * wi.val + 1) 0).toNat +
          65536 * (b.hash.data.getD (4 * wi.val + 2) 0).toNat +
          16777216 * (b.hash.data.getD (4 * wi.val + 3) 0).toNat <
          Aiur.Library.U32.Goldilocks.modulus := by
        unfold Aiur.Library.U32.Goldilocks.modulus; omega
      have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hwi
      rw [Nat.mod_eq_of_lt hltA, Nat.mod_eq_of_lt hltB] at hmod
      have hbyte : (a.hash.data.getD k 0).toNat = (b.hash.data.getD k 0).toNat := by
        have hrem : k = 4 * wi.val ∨ k = 4 * wi.val + 1 ∨
            k = 4 * wi.val + 2 ∨ k = 4 * wi.val + 3 := by omega
        rcases hrem with h0 | h1 | h2 | h3
        · rw [h0]; omega
        · rw [h1]; omega
        · rw [h2]; omega
        · rw [h3]; omega
      have hgetA : a.hash.data.getD k 0 = a.hash.data[k] := by
        unfold Array.getD; simp only [hk1, ↓reduceDIte]; rfl
      have hgetB : b.hash.data.getD k 0 = b.hash.data[k] := by
        unfold Array.getD; simp only [hk2, ↓reduceDIte]; rfl
      rw [hgetA, hgetB] at hbyte
      exact UInt8.toNat_inj.mp hbyte
  cases a with | mk ha =>
  cases b with | mk hb =>
  cases ha; cases hb
  simp only at hdata
  subst hdata
  rfl

/-- Packing a legacy `32 B` `AddressV05` into 8 Goldilocks field elements is injective. -/
theorem packDigest8V05_inj {a b : AddressV05}
    (ha32 : a.hash.size = 32) (hb32 : b.hash.size = 32)
    (h : packDigest8V05 a = packDigest8V05 b) : a = b := by
  have heq : (⟨a.hash⟩ : Address) = ⟨b.hash⟩ := packDigest8_inj ha32 hb32 h
  cases a; cases b
  injection heq with hhash
  subst hhash
  rfl

/-- Representation of a base Goldilocks field element in `SourceValue Fp`. -/
def RepFp (x : Cryptix.CertiFRI.P3.Goldilocks) (v : Aiur.SourceValue Fp) : Prop :=
  v = .field (baseToFp x)

/-- Representation of a cubic extension element `[Field; 3]` in `SourceValue Fp`. -/
def RepExt (e : Cryptix.CertiFRI.P3.GoldilocksExt3) (v : Aiur.SourceValue Fp) : Prop :=
  v = .tuple [.field (baseToFp e.c0), .field (baseToFp e.c1), .field (baseToFp e.c2)]

/-- Representation of a quintic extension element `[Field; 5]` (`v7` `GoldilocksExt5`) in `SourceValue Fp`. -/
def RepExt5 (e : Cryptix.CertiFRI.P3.GoldilocksExt5) (v : Aiur.SourceValue Fp) : Prop :=
  v = .tuple [.field (baseToFp e.c0), .field (baseToFp e.c1), .field (baseToFp e.c2),
    .field (baseToFp e.c3), .field (baseToFp e.c4)]

/-- Representation of an 8-byte little-endian `UInt64::U64` (`[UInt8::U8; 8]`). -/
def RepU64 (x : UInt64) (v : Aiur.SourceValue Fp) : Prop :=
  v = .tuple (List.ofFn fun i : Fin 8 => .field ((((x.toNat / 2 ^ (8 * i.val)) % 256) : Nat) : Fp))

/-- Representation of a `64 B` `Cryptix.CertiFRI.P3.Digest64` (`[UInt8::U8; 64]`). -/
def RepDigest64 (d : Cryptix.CertiFRI.P3.Digest64) (v : Aiur.SourceValue Fp) : Prop :=
  v = .tuple (List.ofFn fun i : Fin 64 => .field ((d.toBytes.data.getD i.val 0).toNat : Fp))

/-- Representation of a legacy 32-byte `Cryptix.CertiFRI.P3.Digest` (`[UInt8::U8; 32]` / 4×8 bytes). -/
def RepDigest (d : Cryptix.CertiFRI.P3.Digest) (v : Aiur.SourceValue Fp) : Prop :=
  v = .tuple (List.ofFn fun i : Fin 32 => .field ((d.toBytes.data.getD i.val 0).toNat : Fp))

/-- A byte string hashed by an observed `MultiStark` execution (`B2M16::hash` or legacy `Blake3::hash`). -/
def HashedInMultiStark (calls : List (Aiur.Generic.SourceSemantics.Call Fp))
    (bytes : ByteArray) : Prop :=
  ∃ c ∈ calls, (c.name = b2m16HashEntry ∨ c.name = blake3HashEntry) ∧
    ∃ input : Aiur.SourceValue Fp,
      c.args = [input] ∧
      Aiur.Library.Bytes.RepByteStream byteStreamEnumSymbol c.heap bytes.data.toList input

/-- A concrete `64 B` `B2M16` collision exhibited by an observed `MultiStark` execution against
any byte string in `anchors` (e.g. `[vkBytes, claimsBytes]`) or against another byte string
the run itself hashed. -/
def MultiStarkCollision (anchors : List ByteArray)
    (calls : List (Aiur.Generic.SourceSemantics.Call Fp)) : Prop :=
  ∃ (b₁ b₂ : ByteArray),
    (b₁ ∈ anchors ∨ HashedInMultiStark calls b₁) ∧
    HashedInMultiStark calls b₂ ∧
    b₁ ≠ b₂ ∧
    Address.b2m16Pure b₁ = Address.b2m16Pure b₂

/-- Legacy `32 B` `BLAKE3` (`AddressV05`) collision predicate (migration-only). -/
def MultiStarkCollisionV05 (anchors : List ByteArray)
    (calls : List (Aiur.Generic.SourceSemantics.Call Fp)) : Prop :=
  ∃ (b₁ b₂ : ByteArray),
    (b₁ ∈ anchors ∨ HashedInMultiStark calls b₁) ∧
    HashedInMultiStark calls b₂ ∧
    b₁ ≠ b₂ ∧
    AddressV05.blake3Pure b₁ = AddressV05.blake3Pure b₂

/-- If an observed run hashes `b` whose `16`-word packed `64 B` `B2M16` digest equals
`packDigest16 (Address.b2m16Pure a)` for an anchor `a ∈ anchors`, then either `b = a` or a
concrete `64 B` `B2M16` collision occurred. -/
theorem hashed_eq_or_collision {anchors : List ByteArray}
    {calls : List (Aiur.Generic.SourceSemantics.Call Fp)} {a b : ByteArray}
    (ha : a ∈ anchors) (hb : HashedInMultiStark calls b)
    (hdig : packDigest16 (Address.b2m16Pure b) = packDigest16 (Address.b2m16Pure a)) :
    b = a ∨ MultiStarkCollision anchors calls := by
  by_cases hEq : b = a
  · exact Or.inl hEq
  · refine Or.inr ⟨a, b, Or.inl ha, hb, Ne.symm hEq,
      (packDigest16_inj (address_b2m16Pure_size b) (address_b2m16Pure_size a) hdig).symm⟩

/-- Legacy `32 B` `AddressV05` counterpart of `hashed_eq_or_collision`. -/
theorem hashed_eq_or_collision_v05 {anchors : List ByteArray}
    {calls : List (Aiur.Generic.SourceSemantics.Call Fp)} {a b : ByteArray}
    (ha : a ∈ anchors) (hb : HashedInMultiStark calls b)
    (hdig : packDigest8V05 (AddressV05.blake3Pure b) = packDigest8V05 (AddressV05.blake3Pure a)) :
    b = a ∨ MultiStarkCollisionV05 anchors calls := by
  by_cases hEq : b = a
  · exact Or.inl hEq
  · refine Or.inr ⟨a, b, Or.inl ha, hb, Ne.symm hEq,
      (packDigest8V05_inj (addressV05_blake3Pure_size b) (addressV05_blake3Pure_size a) hdig).symm⟩

/-! ## Strict Axiom Fences -/

/-- info: 'Ix.Cert.MultiStarkRefinement.address_b2m16Pure_size' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms address_b2m16Pure_size

/-- info: 'Ix.Cert.MultiStarkRefinement.packDigest16_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms packDigest16_inj

/-- info: 'Ix.Cert.MultiStarkRefinement.hashed_eq_or_collision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hashed_eq_or_collision

end Ix.Cert.MultiStarkRefinement
