import IxVM_A_Refinement.FamilyGraph.ProducersCallTree
import IxCK.Kernel.Audit.Axioms

/-! # Native reconstruction with the model payload reader disabled

The static closure is checked on the emitted Aiur source. Replay preserves
the inputs, result, heap and complete subcall trace. This is local to
reconstruction. Other checks in a claim can reach a modeled dependency.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace IxVM.Refinement.NativeReplay

open Aiur (Heap SourceValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM_A (F)

/-- Model payloads are keyed by the inductive block address on I/O channel 7.
Disabling resolution leaves every other declaration and the static tables intact. -/
def withoutPayload (w : World F) : World F :=
  { w with prepare := fun name args =>
    if name = "KernelModeled::read_payload" then .error (.unboundVariable name)
    else w.prepare name args }

private def Avoids (calls : List (Call F)) : Prop :=
  ∀ c ∈ calls, c.name ≠ "KernelModeled::read_payload"

private theorem Avoids.left {xs ys : List (Call F)} (h : Avoids (xs ++ ys)) : Avoids xs :=
  fun c hc => h c (List.mem_append_left _ hc)

private theorem Avoids.right {xs ys : List (Call F)} (h : Avoids (xs ++ ys)) : Avoids ys :=
  fun c hc => h c (List.mem_append_right _ hc)

private theorem selectArm_disabled (w : World F) (types : Types) (h : Heap F)
    (v : SourceValue F) (arms : List (Pattern F × Expr F)) :
    selectArm (withoutPayload w) types h v arms = selectArm w types h v arms := by
  induction arms with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨pat, body⟩ := pair
    rw [selectArm, selectArm, ih]
    rfl

private theorem replay {w : World F} {name : String} {args : List (SourceValue F)}
    {h h' : Heap F} {result : SourceValue F} {calls : List (Call F)}
    (ev : ObsFn w name args h result h' calls)
    (root : name ≠ "KernelModeled::read_payload") (clean : Avoids calls) :
    ObsFn (withoutPayload w) name args h result h' calls := by
  revert root clean
  induction ev using ObsFn.rec
    (motive_1 := fun types locals e b v a cs _ =>
      Avoids cs → ObsExpr (withoutPayload w) types locals e b v a cs)
    (motive_2 := fun types locals es b vs a cs _ =>
      Avoids cs → ObsArgs (withoutPayload w) types locals es b vs a cs)
    (motive_4 := fun types locals e b tgt v a cs _ =>
      Avoids cs → ObsExit (withoutPayload w) types locals e b tgt v a cs)
    (motive_5 := fun types locals es b tgt v a cs _ =>
      Avoids cs → ObsArgsExit (withoutPayload w) types locals es b tgt v a cs) with
  | block _ ih clean => exact .block (ih clean)
  | blockExit _ ih clean => exact .blockExit (ih clean)
  | literal _ => exact .literal
  | var lookup _ => exact .var lookup
  | global lookup interpreted _ ih clean => exact .global lookup interpreted (ih clean)
  | tuple _ ih clean => exact .tuple (ih clean)
  | array _ ih clean => exact .array (ih clean)
  | «repeat» _ ih clean => exact .«repeat» (ih clean)
  | index _ projected ih clean => exact .index (ih clean) projected
  | slice _ sliced ih clean => exact .slice (ih clean) sliced
  | builtin _ applied ih clean => exact .builtin (ih clean) applied
  | update _ updated ih clean => exact .update (ih clean) updated
  | record _ ih clean => exact .record (ih clean)
  | member _ projected ih clean => exact .member (ih clean) projected
  | construct _ ih clean => exact .construct (ih clean)
  | constructAs _ ih clean => exact .constructAs (ih clean)
  | project _ projected ih clean => exact .project (ih clean) projected
  | letValue _ matched _ ih₁ ih₂ clean => exact .letValue (ih₁ clean.left) matched (ih₂ clean.right)
  | store _ ih clean => exact .store (ih clean)
  | load _ loaded ih clean => exact .load (ih clean) loaded
  | hint _ typed ih clean => exact .hint (ih clean) typed
  | neg _ operation ih clean => exact .neg (ih clean) operation
  | binary _ _ operation ih₁ ih₂ clean => exact .binary (ih₁ clean.left) (ih₂ clean.right) operation
  | call _ _ ih₁ ih₂ clean =>
    exact .call (ih₁ clean.left)
      (ih₂ (clean.right _ List.mem_cons_self)
        (fun c hc => clean.right c (List.mem_cons_of_mem _ hc)))
  | matchValue _ selected _ ih₁ ih₂ clean =>
    exact .matchValue (ih₁ clean.left) (by rw [selectArm_disabled]; exact selected) (ih₂ clean.right)
  | nil _ => exact .nil
  | cons _ _ ih₁ ih₂ clean => exact .cons (ih₁ clean.left) (ih₂ clean.right)
  | intro prepared _ ih =>
    intro ne clean
    exact .intro (by simp only [withoutPayload, ite_eq_right ne]; exact prepared) (ih clean)
  | returned prepared _ ih =>
    intro ne clean
    exact .returned (by simp only [withoutPayload, ite_eq_right ne]; exact prepared) (ih clean)
  | exit _ ih clean => exact .exit (ih clean)
  | exitPayload _ ih clean => exact .exitPayload (ih clean)
  | fromBlock different _ ih clean => exact .fromBlock different (ih clean)
  | fromGlobal lookup interpreted _ ih clean => exact .fromGlobal lookup interpreted (ih clean)
  | fromTuple _ ih clean => exact .fromTuple (ih clean)
  | fromArray _ ih clean => exact .fromArray (ih clean)
  | fromRepeat _ ih clean => exact .fromRepeat (ih clean)
  | fromIndex _ ih clean => exact .fromIndex (ih clean)
  | fromSlice _ ih clean => exact .fromSlice (ih clean)
  | fromBuiltin _ ih clean => exact .fromBuiltin (ih clean)
  | fromUpdate _ ih clean => exact .fromUpdate (ih clean)
  | fromRecord _ ih clean => exact .fromRecord (ih clean)
  | fromMember _ ih clean => exact .fromMember (ih clean)
  | fromConstruct _ ih clean => exact .fromConstruct (ih clean)
  | fromConstructAs _ ih clean => exact .fromConstructAs (ih clean)
  | fromProject _ ih clean => exact .fromProject (ih clean)
  | fromLetValue _ ih clean => exact .fromLetValue (ih clean)
  | letBody _ matched _ ih₁ ih₂ clean => exact .letBody (ih₁ clean.left) matched (ih₂ clean.right)
  | fromStore _ ih clean => exact .fromStore (ih clean)
  | fromLoad _ ih clean => exact .fromLoad (ih clean)
  | fromHint _ ih clean => exact .fromHint (ih clean)
  | fromNeg _ ih clean => exact .fromNeg (ih clean)
  | binaryLeft _ ih clean => exact .binaryLeft (ih clean)
  | binaryRight _ _ ih₁ ih₂ clean => exact .binaryRight (ih₁ clean.left) (ih₂ clean.right)
  | fromCall _ ih clean => exact .fromCall (ih clean)
  | fromMatchValue _ ih clean => exact .fromMatchValue (ih clean)
  | matchBody _ selected _ ih₁ ih₂ clean =>
    exact .matchBody (ih₁ clean.left) (by rw [selectArm_disabled]; exact selected) (ih₂ clean.right)
  | head _ ih clean => exact .head (ih clean)
  | tail _ _ ih₁ ih₂ clean => exact .tail (ih₁ clean.left) (ih₂ clean.right)

open IxVM.Refinement.Typing (callsWithin strBytesEq strStartsWith obsFn_no_call_of_closed)

/-- The reconstruction functions, their reference loads and structural
helpers. The kernel checks closure under every syntactic call, including
branches omitted from any particular execution. -/
private def reconstruction (s : String) : Bool :=
  (!strStartsWith "Kernel" s && !strStartsWith "IxVM" s) ||
  [
    "KernelModeled::nested_", "KernelModeled::occ_", "KernelModeled::aux_",
    "KernelCheck::collect_spine_zeta", "KernelCheck::peel_n_foralls", "KernelCheck::nat_",
    "KernelTypes::", "KernelSubst::", "KernelLevels::", "KernelCheck::kexpr_",
    "KernelCheck::wrap_", "KernelGuard::expr_inst_raw", "KernelNatPrim::utf8_",
    "KernelCheck::extract_aux_", "KernelCheck::find_peer_", "KernelCheck::muts_",
    "KernelCheck::spec_params_"].any (fun pre => strStartsWith pre s) ||
  [
    "IxVMCompat::io_get_info", "KernelCheck::addr_list_contains",
    "KernelCheck::assert_first_args_are_param_bvars", "KernelCheck::assert_lvls_are_params",
    "KernelCheck::assert_occ_param_bvars", "KernelCheck::assert_return_head_is_parent",
    "KernelCheck::aux_already_in", "KernelCheck::aux_from_recrs_walk_ex",
    "KernelCheck::build_apply_bvars_decreasing", "KernelCheck::build_flat_block",
    "KernelCheck::canonical_flat",
    "KernelCheck::build_flat_originals", "KernelCheck::build_major_indices",
    "KernelCheck::build_param_lvls_range", "KernelCheck::build_rec_lvls_list",
    "KernelCheck::caddr_is_peer", "KernelCheck::check_block_member_kinds",
    "KernelCheck::check_ctor_return_type", "KernelCheck::check_positivity_aug",
    "KernelCheck::check_positivity_fields", "KernelCheck::check_rec_header_lets",
    "KernelCheck::check_rec_major_plain", "KernelCheck::check_rec_major_spine",
    "KernelCheck::check_valid_ind_app", "KernelCheck::compute_k_target",
    "KernelCheck::consume_wrapper", "KernelCheck::ctors_safety_counts",
    "KernelCheck::detect_aux_from_recrs_ex", "KernelCheck::doms_have_let",
    "KernelCheck::expr_has_let", "KernelCheck::expr_mentions_block",
    "KernelCheck::first_recr_parent_block", "KernelCheck::flat_originals_walk",
    "KernelCheck::get_result_sort_level", "KernelCheck::head_has_let", "KernelCheck::ind_is_solo",
    "KernelCheck::is_muts_block", "KernelCheck::lam_first_arity",
    "KernelCheck::level_list_struct_eq", "KernelCheck::list_any_mentions_block",
    "KernelCheck::primary_parent_block_of", "KernelCheck::projection_addr_ctor",
    "KernelCheck::rec_to_parent_addr", "KernelCheck::zeta_head", "KernelGuard::definition_value",
    "KernelGuard::head", "KernelGuard::level_inst_raw", "KernelGuard::levels_inst_raw",
    "KernelModeled::add_block_members", "KernelModeled::addr_is_inductive",
    "KernelModeled::block_is_modeled", "KernelModeled::check_carriers",
    "KernelModeled::check_carriers_go", "KernelModeled::check_nested_aux",
    "KernelModeled::check_rec_motive", "KernelModeled::check_uniform_occs",
    "KernelModeled::ctors_nested", "KernelModeled::ctors_scan", "KernelModeled::first_indc_pos",
    "KernelModeled::reconstruct_flat", "KernelModeled::inst_ctor_params",
    "KernelModeled::last_binder_dom", "KernelModeled::muts_indc_count",
    "KernelModeled::rec_family_block", "KernelRoleSpec::wrapper_arity",
    "KernelRoles::role_addr_index", "KernelRoles::role_ctx_table", "KernelRoles::role_index_of",
    "KernelWhnf::se_addr_in", "KernelWhnf::se_mentions"].any
    (fun name => strBytesEq name s)

private theorem reconstruction_closed :
    IxVM_A.program.functions.all (fun f =>
      !reconstruction f.name || callsWithin reconstruction f.body) = true := by
  decide +kernel

/-- The dispatch, native constructor and recursor checks, and the structural
part of mutual and nested family reconstruction. These checks consult the
record store. The family locator itself is still an input. -/
def roots : List String :=
  ["KernelModeled::block_is_modeled", "KernelModeled::ctors_nested",
   "KernelCheck::check_block_member_kinds", "KernelCheck::check_ctor_return_type",
   "KernelCheck::nat_rec_check", "KernelCheck::nat_ctor", "KernelCheck::nat_positivity",
   "KernelCheck::nat_minors", "KernelCheck::nat_check_rules", "KernelCheck::nat_rule_rhs", "KernelModeled::reconstruct_flat",
   "KernelModeled::aux_count", "KernelModeled::aux_all_in",
    "KernelCheck::check_rec_major_plain", "KernelCheck::check_rec_header_lets",
    "KernelCheck::check_rec_major_spine", "KernelCheck::compute_k_target",
    "KernelCheck::get_result_sort_level", "KernelCheck::build_flat_block",
    "KernelCheck::canonical_flat",
    "KernelCheck::build_flat_originals", "KernelCheck::check_positivity_aug",
    "KernelCheck::check_positivity_fields", "KernelCheck::rec_to_parent_addr",
    "KernelModeled::rec_family_block", "KernelModeled::check_nested_aux",
    "KernelModeled::nested_walk", "KernelModeled::check_uniform_occs",
    "KernelModeled::check_rec_motive", "KernelModeled::check_carriers", "Ingress::get_ci"]

private theorem roots_ok : roots.all (fun name =>
    reconstruction name && decide (name.toList.head? ≠ some '$')) = true := by
  decide +kernel

/-- Every observed reconstruction under the shipped source still succeeds
with the model reader disabled. In particular even a discarded payload
lookup would violate the call-list conclusion. -/
theorem replay_root {name : String} {args : List (SourceValue F)} {h h' : Heap F}
    {r : SourceValue F} {cs : List (Call F)} (root : name ∈ roots)
    (ev : ObsFn IxVM_A.source.world name args h r h' cs) :
    (∀ cl ∈ cs, cl.name ≠ "KernelModeled::read_payload") ∧
    ObsFn (withoutPayload IxVM_A.source.world) name args h r h' cs := by
  obtain ⟨allowed, plain⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp roots_ok name root)
  have blocked : reconstruction "KernelModeled::read_payload" = false := by decide +kernel
  have clean : Avoids cs := by
    refine obsFn_no_call_of_closed reconstruction_closed (by decide) blocked ev ?_
    intro key parsed
    have sym := Instance.ofSymbol_symbol ⟨name, []⟩ (fun _ => of_decide_eq_true plain)
    change Instance.ofSymbol (Instance.symbol ⟨name, []⟩) = .ok key at parsed
    cases Except.ok.inj (parsed.symm.trans sym)
    exact allowed
  exact ⟨clean, replay ev (fun eq => Bool.noConfusion ((eq ▸ allowed :
    reconstruction "KernelModeled::read_payload" = true).symm.trans blocked)) clean⟩

end IxVM.Refinement.NativeReplay

#guard_kernel_axioms IxVM.Refinement.NativeReplay.replay_root [propext, Classical.choice, Quot.sound]
