import Lean.Data.Json
import IxCK.Kernel.Ixon.Prelude
import IxCK.Kernel.Frontend.Prepare
import IxCK.Kernel.Cached.Installed
import IxCK.Kernel.Checker.FinalCheck
import IxCK.Kernel.Checker.Native

/-! # Upstream `con-leche` 683-Fixture Conformance Battery

Conformance battery over all 683 plain `.ndjson` fixtures from the upstream
`con-leche` end-to-end suite, with every fixture pinned to its ground-truth
Lean `v4.34.1` kernel verdict (`Lean.Kernel.Environment.addDecl` + structural
replay equality up to `Expr.eqv`).

## Usage (zero hardcoded machine-local paths)

* Manifest summary (no corpus directory required):
  ```
  lake env lean --run Tests/Conformance/ConLecheBattery.lean --summary
  ```
  (Aliases: `--checker corefinal` maps to `circuit`; `--checker cachedfinal` maps to `native`.)
* Report-only run against a local checkout of upstream `con-leche`'s `tests/e2e/` directory:
  ```
  lake env lean --run Tests/Conformance/ConLecheBattery.lean \
    --corpus-dir <path/to/con-leche/tests/e2e> [--checker host|circuit|native|both|all] \
    [--pins <path/to/nat-op-pins.json>] [--filter <substr>]
  ```
  (Alternatively pass the corpus directory via `CON_LECHE_E2E_DIR` and optional pins
  via `CON_LECHE_PINS_JSON`.)
* Enforcing gate: pass `--enforcing` to fail closed (exit `1`) on any missing fixture
  or any in-scope over-acceptance outside the exact audited ZFC-sound `namedSupersets`
  allowlist (documented in `docs/claims.md` IX-46). Pass `--strict-no-supersets` with
  `--enforcing` to fail on any in-scope over-acceptance including named IX-46 supersets.
-/

namespace Tests.Conformance.ConLecheBattery

open Lean (Json)
open Ix.Kernel
open Ix.Kernel.Reader

/-! ## 1. Pinned 683-Fixture Lean `v4.34.1` Verdict Table -/

/-- Ground-truth verdict obtained by replaying the fixture through Lean `v4.34.1`'s
kernel (`Lean.Kernel.Environment.addDecl` + replay equality up to `Expr.eqv`). -/
inductive LeanVerdict where
  | accept
  | reject
  | timeout
  | parseErr
  deriving BEq, Repr

instance : ToString LeanVerdict where
  toString
    | .accept => "ACCEPT"
    | .reject => "REJECT"
    | .timeout => "TIMEOUT"
    | .parseErr => "PARSE_ERR"

/-- Whether a fixture is in scope for Lean `v4.34.1` single-stream conformance. -/
inductive FixtureScope where
  | inScope
  | outOfScopeFormat320
  | outOfScopeIndFlags
  | outOfScopeCompare
  | outOfScopeMalformed
  deriving BEq, Repr

instance : ToString FixtureScope where
  toString
    | .inScope => "in-scope"
    | .outOfScopeFormat320 => "out-of-scope(format-3.2.0)"
    | .outOfScopeIndFlags => "out-of-scope(ind-flags)"
    | .outOfScopeCompare => "out-of-scope(compare/base)"
    | .outOfScopeMalformed => "out-of-scope(malformed)"

/-- One fixture entry pinned to its Lean `v4.34.1` verdict and upstream expected exit code. -/
structure FixtureSpec where
  name : String
  leanV4341 : LeanVerdict
  upstreamExp : Option UInt8
  scope : FixtureScope
  deriving BEq, Repr

/-- All 683 plain `.ndjson` fixtures from upstream `con-leche/tests/e2e/`, sorted by
filename and pinned to their measured Lean `v4.34.1` kernel verdicts. -/
def pinnedFixtures : Array FixtureSpec := #[
  ⟨"acc_major_reduce.ndjson", .accept, some 1, .inScope⟩,
  ⟨"acc_rec_opaque.ndjson", .accept, some 1, .inScope⟩,
  ⟨"and_rec_def.ndjson", .accept, some 0, .inScope⟩,
  ⟨"and_rec_opaque.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_binderinfo.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_binderinfo_rec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_eq_mixed_block.ndjson", .accept, some 1, .inScope⟩,
  ⟨"basis_eq_other_names.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_eq_rec_motive_name.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_eq_rec_swapped_names_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"basis_eq_refl_other_name_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"basis_nat_rule_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"basis_nat_rule_used_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"basis_quot_all_other_names.ndjson", .accept, some 0, .inScope⟩,
  ⟨"basis_quot_lift_type_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"basis_quot_other_names.ndjson", .accept, some 0, .inScope⟩,
  ⟨"binder_name_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"binder_pw_field.ndjson", .accept, some 1, .inScope⟩,
  ⟨"binder_shared_local.ndjson", .accept, some 0, .inScope⟩,
  ⟨"blank_line_final.ndjson", .accept, some 1, .inScope⟩,
  ⟨"blank_line_mid.ndjson", .accept, some 1, .inScope⟩,
  ⟨"block_ctor_levels.ndjson", .reject, some 1, .inScope⟩,
  ⟨"block_ctor_params.ndjson", .reject, some 1, .inScope⟩,
  ⟨"block_no_rec.ndjson", .accept, some 1, .inScope⟩,
  ⟨"block_no_type.ndjson", .reject, some 1, .inScope⟩,
  ⟨"block_params_exceed.ndjson", .reject, some 1, .inScope⟩,
  ⟨"bool_ctor_name_former.ndjson", .accept, some 1, .inScope⟩,
  ⟨"budget_block.ndjson", .accept, some 0, .inScope⟩,
  ⟨"byte_get_before_ofnat.ndjson", .reject, some 0, .outOfScopeFormat320⟩,
  ⟨"byte_get_nonstandard.ndjson", .reject, some 2, .outOfScopeFormat320⟩,
  ⟨"byte_get_wrong.ndjson", .reject, some 1, .outOfScopeFormat320⟩,
  ⟨"byte_lit_nonhex.ndjson", .reject, some 1, .outOfScopeFormat320⟩,
  ⟨"byte_lit_odd_hex.ndjson", .reject, some 1, .outOfScopeFormat320⟩,
  ⟨"byte_lit_upper_hex.ndjson", .reject, some 1, .outOfScopeFormat320⟩,
  ⟨"byte_lits.ndjson", .reject, some 0, .outOfScopeFormat320⟩,
  ⟨"byte_size_nonstandard.ndjson", .reject, some 2, .outOfScopeFormat320⟩,
  ⟨"byte_table_other.ndjson", .reject, some 2, .outOfScopeFormat320⟩,
  ⟨"charofnat_nonstandard.ndjson", .accept, some 2, .inScope⟩,
  ⟨"cmp_attack_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_attack_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_ax_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_def_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_def_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_false_ax_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_false_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_false_other_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_hole_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_hole_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_ind_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_ind_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_kind_bad_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_kind_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_kind_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_lv_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_lv_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_lvind_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_lvind_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_missing_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_missing_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_redecl_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_redecl_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_stmt_c.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"cmp_stmt_s.ndjson", .accept, none, .outOfScopeCompare⟩,
  ⟨"complete_c02_self_delta_sort.ndjson", .accept, some 0, .inScope⟩,
  ⟨"complete_c10_idx_delta_recfield.ndjson", .accept, some 0, .inScope⟩,
  ⟨"complete_m3_proj_param.ndjson", .accept, some 0, .inScope⟩,
  ⟨"complete_m3_proj_phantom.ndjson", .reject, some 1, .inScope⟩,
  ⟨"complete_m3_proj_unapplied.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_checkdel_d_anc.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_checkdel_d_anc_bad.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_checkdel_d_anc_nocall.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_checkdel_d_anc_nocall_bad.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_fuseloop_order_base.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_genrec_nest_missing_class.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_idx_container.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_keynamed_d3_level.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_keynamed_d3_level_split.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_keynamed_level_inst.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_mutual_prop_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_mutual_redex_other.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_mutual_redex_other_neg_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_mutual_redex_other_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_mutual_redex_other_vanish.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nest_and_prop_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nest_or_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nest_or_prop_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestind_d_dep.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_idxred.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_indexed.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_levels.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_mutual.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_redex_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestind_d_reduce.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_d_tele.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_f13_listrose.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_f13_listrose_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_f18_bare_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestind_f18_bare_free.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestind_k53_callee_bad.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_nestind_k53_callee_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_unreached_f13.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_unreached_mates.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestind_unreached_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestkern_f4_prop_aux_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_eqidx_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_eqidx_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_eqlocal_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_eqlocal_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_eqret_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_eqret_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_group_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_group_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_idxty_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_idxty_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_idxval_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_idxval_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_levelcount_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_local_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_local_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_neg_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_neg_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_negdeep_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_negdeep_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_redex_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_redex_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_sort_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_sort_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestpos_sortprop_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestpos_sortprop_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestw_u4_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestw_u4_beta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestw_u4_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestw_u4frame_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_nestw_u4frame_beta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestw_u4frame_def.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_nestw_u4frame_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_pin_eq_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_pin_eq_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_pin_quot_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_pin_quot_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_major_delta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_major_group.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_mention_beta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_mention_binder.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_mention_delta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_posderiv_mention_mutual.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_prop_mutual_small.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_prop_refl_large.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_punit_own.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_punit_unit_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_rec_alien_rule.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_body_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_rec_call_const_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_call_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_rec_closed_major.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_dom_recursor.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_rec_empty_prefix.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_extra_binder.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_hoolahoop.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_k4_foreign_level_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_k6_param_dom_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_k7_let_major_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_major_params.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_mono_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_no_ih.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_redex_nonindex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_rec_reserved_name.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_rule_missing.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_rule_nfields.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_rules_swapped.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_two_callees.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_two_recursors.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rec_wtype_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_recpos_merge_defeq.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_recpos_missing_rec_1.ndjson", .accept, some 1, .inScope⟩,
  ⟨"corner_recpos_missing_rec_2.ndjson", .accept, some 1, .inScope⟩,
  ⟨"corner_recpos_missing_unreached.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_recpos_mutual_delta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_recpos_mutual_missing_unreached.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_recpos_perm_names.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_recpos_split_copy.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_rptie_order_base.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_rpwhnf_erasedread_frame.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_rpwhnf_erasedread_member.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_rpwhnf_erasedread_nonrec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_rule_selfref.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_rule_selfref_reduce.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_simpd_order_decline.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_tshadow_aux_good.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_tshadow_aux_nonfield_bad.ndjson", .reject, some 0, .inScope⟩,
  ⟨"corner_tshadow_aux_prop_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_tshadow_aux_unreached.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_unitcaps_mutual_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_unitcaps_mutual_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"corner_unitcaps_post_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"corner_unitcaps_post_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_decide.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_decide_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ctor_sc_diff_ctor_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ctor_sc_eager.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_nat.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_partial_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_same_ctor.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_same_ctor_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ctor_sc_struct_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ctor_sc_unit_like.ndjson", .accept, some 0, .inScope⟩,
  ⟨"custom_axiom_declined.ndjson", .accept, some 2, .inScope⟩,
  ⟨"cycle_forward.ndjson", .reject, some 1, .inScope⟩,
  ⟨"cycle_mutual.ndjson", .reject, some 1, .inScope⟩,
  ⟨"cycle_self_def.ndjson", .reject, some 1, .inScope⟩,
  ⟨"decide_native_axiom.ndjson", .accept, some 2, .inScope⟩,
  ⟨"defeq_binding_lam.ndjson", .accept, some 0, .inScope⟩,
  ⟨"defeq_binding_pi.ndjson", .accept, some 0, .inScope⟩,
  ⟨"defer_axiom_then_value_reject.ndjson", .reject, some 2, .inScope⟩,
  ⟨"defer_value_reject_then_axiom.ndjson", .reject, some 1, .inScope⟩,
  ⟨"delta_chain.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_acc.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_acc_large.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_le.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_nat.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_nat_ih_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_nat_neg_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_prop_large.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_refl_ih_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_refl_neg_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_struct_eta.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_struct_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_struct_proj_idx_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_struct_proj_iota_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_term.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_tree.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_vec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_vec_idx_occ_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_vec_ih_idx_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_vec_res_occ_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_wtype.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_fix_wtype_ih_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_fix_wtype_neg_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_idx_defhead.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_idx_eq.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_idx_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_idx_prop_idx_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_idx_prop_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"direct_idx_vec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_nested_dep.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_struct_raw.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_sum_enum.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_sum_option.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_sum_or.ndjson", .accept, some 0, .inScope⟩,
  ⟨"direct_sum_or_large_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"eager_memo_shared.ndjson", .accept, some 0, .inScope⟩,
  ⟨"eager_open_nat.ndjson", .accept, some 0, .inScope⟩,
  ⟨"eager_open_nat_control.ndjson", .accept, some 0, .inScope⟩,
  ⟨"empty_file.ndjson", .accept, some 0, .inScope⟩,
  ⟨"empty_redefined.ndjson", .accept, some 1, .inScope⟩,
  ⟨"eta_partial_ctor.ndjson", .reject, some 0, .inScope⟩,
  ⟨"eta_partial_ctor_alias_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"eta_partial_ctor_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"eta_prop_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"eta_struct_major_and_no_whnf.ndjson", .timeout, some 0, .inScope⟩,
  ⟨"eta_struct_major_no_whnf.ndjson", .timeout, some 0, .inScope⟩,
  ⟨"false_rec_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"false_redefined.ndjson", .reject, some 1, .inScope⟩,
  ⟨"final_line_no_newline.ndjson", .accept, some 0, .inScope⟩,
  ⟨"genrec_k2_caseson.ndjson", .reject, some 1, .inScope⟩,
  ⟨"genrec_k3_caseson.ndjson", .reject, some 1, .inScope⟩,
  ⟨"genrec_rules_garbage.ndjson", .reject, some 1, .inScope⟩,
  ⟨"genrec_rules_garbage_nested.ndjson", .reject, some 1, .inScope⟩,
  ⟨"get_cone.ndjson", .reject, some 0, .outOfScopeFormat320⟩,
  ⟨"grind_field_cancel_inv.ndjson", .accept, some 0, .inScope⟩,
  ⟨"iff_rec_opaque.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_ctor_cidx_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_ctor_induct_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_ctor_levels_use.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_ctor_numfields_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_ctor_order.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_ctors_dup_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_ctors_missing_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_defhead_chain.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_fix.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_k.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_lit_char.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_lit_family.ndjson", .accept, some 2, .inScope⟩,
  ⟨"ind_defhead_mutual.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_opaque_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_defhead_param_bad.ndjson", .reject, some 0, .inScope⟩,
  ⟨"ind_defhead_param_base.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_prop_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_prop_field_proj_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_defhead_sort_u.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_defhead_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_empty_idx.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_flags_acc_large_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_eq_k_off_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_impred_type_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_mixed_block_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_mutual.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_mutual_disagree_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nat.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nest.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nest_bound_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nest_impred_proj_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nest_prop.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_nested.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_no_reflexive.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_or.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_or_k_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_or_large_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_or_rules_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_parse.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_partial_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_prop_data_bound_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_prop_data_struct_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_prop_struct.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_prop_struct_eta_off_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_rec_struct.ndjson", .accept, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_rec_struct_eta_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_rec_struct_proj_off_bad.ndjson", .accept, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_unitlike.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_unitlike_eta_off_bad.ndjson", .reject, some 1, .outOfScopeIndFlags⟩,
  ⟨"ind_flags_vec.ndjson", .reject, some 0, .outOfScopeIndFlags⟩,
  ⟨"ind_former_redex.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_idx_defhead_sort.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_lit_shape_char.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_idxsort.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_idxsort_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_mutual_param_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_mutual_param_defeq.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_sort_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_mutual_sort_defeq.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_three.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_wide_telescope.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_mutual_zero_ctor.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_nest_inf.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_nest_key_own_ctor.ndjson", .accept, some 1, .inScope⟩,
  ⟨"ind_nest_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_nest_two_pins.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_nest_via_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_numparams_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_numparams_indices.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_pos_whnf_fn.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_pos_whnf_id.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_proj_mutual_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_rec_all_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_rec_all_missing.ndjson", .accept, some 1, .inScope⟩,
  ⟨"ind_rec_k_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_rec_struct_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_rec_struct_proj_raw.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_redundant_fields.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_reflexive_tool.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_rule_binder_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_sort_u.ndjson", .accept, some 0, .inScope⟩,
  ⟨"ind_stub_pos.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_stub_rec.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_stub_reclps.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_stub_recname.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_stub_resid.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_stub_univ.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_type_all_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"ind_unsafe.ndjson", .accept, some 2, .inScope⟩,
  ⟨"indexed_one_ctor.ndjson", .accept, some 0, .inScope⟩,
  ⟨"indexed_one_ctor_proj.ndjson", .accept, some 2, .inScope⟩,
  ⟨"indexed_one_ctor_proj_oob.ndjson", .reject, some 1, .inScope⟩,
  ⟨"indexed_vec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"inmodel_groups.ndjson", .accept, some 0, .inScope⟩,
  ⟨"inmodel_mutual.ndjson", .accept, some 0, .inScope⟩,
  ⟨"inmodel_mutual_idx.ndjson", .accept, some 0, .inScope⟩,
  ⟨"inmodel_mutual_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"inmodel_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"irrel_commit.ndjson", .reject, some 0, .inScope⟩,
  ⟨"json_escaped_key.ndjson", .accept, some 0, .inScope⟩,
  ⟨"json_escaped_spelling.ndjson", .accept, some 0, .inScope⟩,
  ⟨"json_neg_zero.ndjson", .accept, some 0, .inScope⟩,
  ⟨"k_major_raw.ndjson", .accept, some 0, .inScope⟩,
  ⟨"k_rescue_stuck.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_closed_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"k_skip_funext_rfl.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_omega_closed.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_omega_open.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_open_cast_lit.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_open_contra.ndjson", .reject, some 1, .inScope⟩,
  ⟨"k_skip_open_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"let_bad_thm.ndjson", .reject, some 1, .inScope⟩,
  ⟨"let_bad_type.ndjson", .reject, some 1, .inScope⟩,
  ⟨"let_bad_value.ndjson", .reject, some 1, .inScope⟩,
  ⟨"let_bad_value_used.ndjson", .reject, some 1, .inScope⟩,
  ⟨"let_ctor_spine_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"let_former_spine.ndjson", .accept, some 0, .inScope⟩,
  ⟨"letfold_inline.ndjson", .accept, some 0, .inScope⟩,
  ⟨"letfold_let.ndjson", .accept, some 0, .inScope⟩,
  ⟨"letfold_pair_let.ndjson", .accept, some 0, .inScope⟩,
  ⟨"level_complete_equiv.ndjson", .reject, some 0, .inScope⟩,
  ⟨"level_complete_leq.ndjson", .reject, some 0, .inScope⟩,
  ⟨"level_dag_tower.ndjson", .accept, some 0, .inScope⟩,
  ⟨"lit_hash_low_bits.ndjson", .timeout, some 0, .inScope⟩,
  ⟨"malformed_midstream.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"meta_line_absent.ndjson", .accept, some 1, .inScope⟩,
  ⟨"meta_line_free.ndjson", .accept, some 1, .inScope⟩,
  ⟨"meta_line_free_int.ndjson", .accept, some 0, .inScope⟩,
  ⟨"meta_line_late.ndjson", .accept, some 1, .inScope⟩,
  ⟨"meta_line_not_json.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"meta_line_second.ndjson", .accept, some 1, .inScope⟩,
  ⟨"model_name_plain.ndjson", .accept, some 0, .inScope⟩,
  ⟨"mutual_rec_body_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"mutual_rec_elim_levels.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_missing_rule.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_motive_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"mutual_rec_nonfield.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_prefix_mismatch.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_prop_concl.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_rules_swapped.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_unguarded.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_rec_wrong_member.ndjson", .reject, some 1, .inScope⟩,
  ⟨"mutual_struct_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"name_invalid_byte.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"name_lone_surrogate.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"name_surrogate_pair.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_add_levelpoly.ndjson", .reject, some 2, .inScope⟩,
  ⟨"nat_add_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_beq_bad_base.ndjson", .accept, none, .inScope⟩,
  ⟨"nat_beq_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_ble_bad_base.ndjson", .accept, none, .inScope⟩,
  ⟨"nat_ble_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_div_declined.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_divmod_ok.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_mod_perturbed.ndjson", .accept, some 2, .inScope⟩,
  ⟨"nat_mul_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_ops.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_ops_bad_base.ndjson", .accept, none, .inScope⟩,
  ⟨"nat_ops_edge.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_ops_nonstandard.ndjson", .accept, some 2, .inScope⟩,
  ⟨"nat_pow_exp_32bit.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_pow_over_max_size.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_pow_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_pred_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_shift_exp_32bit.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_shift_over_max_size.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_size.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_size_limit_big_lit.ndjson", .accept, some 1, .inScope⟩,
  ⟨"nat_size_limit_mul_big.ndjson", .accept, some 1, .inScope⟩,
  ⟨"nat_size_limit_mul_ok.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_size_limit_pow_32bit.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nat_size_limit_pow_big.ndjson", .accept, some 1, .inScope⟩,
  ⟨"nat_size_limit_pow_huge_exp.ndjson", .accept, some 1, .inScope⟩,
  ⟨"nat_size_limit_shift_big.ndjson", .accept, some 1, .inScope⟩,
  ⟨"nat_size_ok.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nat_sub_wrong.ndjson", .reject, some 1, .inScope⟩,
  ⟨"native_decide_axiom.ndjson", .accept, some 2, .inScope⟩,
  ⟨"natmul_deep_major.ndjson", .accept, some 0, .inScope⟩,
  ⟨"natop_arg_order.ndjson", .accept, some 0, .inScope⟩,
  ⟨"natop_before_ble.ndjson", .accept, some 0, .inScope⟩,
  ⟨"natop_before_eq.ndjson", .accept, some 0, .inScope⟩,
  ⟨"natop_booltrue_alias.ndjson", .reject, some 2, .inScope⟩,
  ⟨"natop_dep_absent.ndjson", .accept, some 2, .inScope⟩,
  ⟨"natop_dep_axiom.ndjson", .accept, some 1, .inScope⟩,
  ⟨"natop_dep_opaque.ndjson", .accept, some 1, .inScope⟩,
  ⟨"natop_dep_thm.ndjson", .accept, some 1, .inScope⟩,
  ⟨"natop_foreign_former.ndjson", .accept, some 1, .inScope⟩,
  ⟨"natop_foreign_thm.ndjson", .accept, some 1, .inScope⟩,
  ⟨"natop_order.ndjson", .accept, some 0, .inScope⟩,
  ⟨"natop_perturbed_later_reject.ndjson", .reject, some 2, .inScope⟩,
  ⟨"natop_perturbed_used_later.ndjson", .accept, some 2, .inScope⟩,
  ⟨"natop_typepin_foreign.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nest_rose_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nest_rose_tree.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_aux_clash.ndjson", .reject, some 0, .inScope⟩,
  ⟨"nested_bvar_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_comp_tower.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_idx_closed.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_idx_forall2.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_idx_param.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_idx_param_nat.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_idx_param_type.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_lam_pin_prop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_lam_pin_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_nonuniform_param.ndjson", .reject, some 1, .inScope⟩,
  ⟨"nested_p01.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p02.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p03.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p04.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p05.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p06.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p07.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p10.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p13.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p20.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p22.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p24.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p25.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p26.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p30.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_p31.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_pi_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_pin_collide.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_pin_collide2.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_pin_collide2_nomodel.ndjson", .reject, some 0, .inScope⟩,
  ⟨"nested_pin_collide_nomodel.ndjson", .reject, some 0, .inScope⟩,
  ⟨"nested_pin_nocollide.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_pin_prop_cod.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_prop_idx.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_rec.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_redex_owner.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_redex_tower.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_refl_pin.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_struct_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"nested_unused_param.ndjson", .reject, some 1, .inScope⟩,
  ⟨"oflist_lits.ndjson", .accept, some 0, .outOfScopeFormat320⟩,
  ⟨"oflist_nonstandard.ndjson", .reject, some 2, .inScope⟩,
  ⟨"omega_demo2.ndjson", .reject, some 0, .inScope⟩,
  ⟨"omega_kloop.ndjson", .accept, some 0, .inScope⟩,
  ⟨"opaque_decl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"pre_decline_imax_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"prelude_bool_redefined.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_cheap_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_guard_data_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_guard_past_used_data_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_guard_prop_after_data.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_guard_unfold.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_guard_used_data_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_lazy_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_lits.ndjson", .reject, some 0, .outOfScopeFormat320⟩,
  ⟨"proj_name_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_non_structure.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_of_subst_prop.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_pi_subject.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_share.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_stuck_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proj_typename_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"proj_zero_field.ndjson", .reject, some 1, .inScope⟩,
  ⟨"projtable_name_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"proof_major_stuck.ndjson", .reject, some 1, .inScope⟩,
  ⟨"prop_eta_rec_opaque.ndjson", .accept, some 0, .inScope⟩,
  ⟨"prop_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"prop_proj_raw.ndjson", .accept, some 0, .inScope⟩,
  ⟨"prop_struct_proj_wide.ndjson", .accept, some 0, .inScope⟩,
  ⟨"psigma_rec_eta.ndjson", .accept, some 0, .inScope⟩,
  ⟨"quot_lift_iota.ndjson", .accept, some 0, .inScope⟩,
  ⟨"quot_lifted.ndjson", .reject, some 0, .inScope⟩,
  ⟨"quot_lifted_mixed_sound_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"quot_lifted_no_sound.ndjson", .reject, some 0, .inScope⟩,
  ⟨"quot_lifted_no_sound_rfl_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"quot_lifted_rfl_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"quot_other_sort_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"quot_released_rfl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"rec_eta.ndjson", .reject, some 0, .inScope⟩,
  ⟨"rec_eta_andrec_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_eta_eqrec_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_eta_noeta_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_eta_struct_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_nested_container_params.ndjson", .accept, some 0, .inScope⟩,
  ⟨"rec_record_ctor_numparams_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_record_k_off_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_record_k_on_nested_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"rec_record_nfields_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"reduce_name_def.ndjson", .accept, some 1, .inScope⟩,
  ⟨"reduce_name_thm.ndjson", .accept, some 1, .inScope⟩,
  ⟨"reducenat_guard.ndjson", .accept, some 0, .inScope⟩,
  ⟨"render_name_axiom.ndjson", .accept, some 2, .inScope⟩,
  ⟨"render_name_progress.ndjson", .accept, some 0, .inScope⟩,
  ⟨"render_safety.ndjson", .parseErr, some 2, .outOfScopeMalformed⟩,
  ⟨"restrict_a01_ctorless_container.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a01b_ctorless_indexed.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a02_nest_sigma.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a03_nest_idx_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a04_nest_idx_param.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a05_nest_idx_member.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a06_nest_refl.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a07_nest_mutual_cont.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a08_nest_wcont.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a09_nest_two_keys.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a10_dep_indices.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a11_let_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a12_mutual_indexed.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a14_univ_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a15_nest_option_list.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a16_prop_large_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a25_nest_let_param.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a26_u4_attempt.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a27_m2prime_redex.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_a28_m2prime_phantom.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_a29_m3_phantom_unapplied.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_a32_nest_partial_param.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a33c_nest_proj_param_kernel.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a34b_sort_u_kernel.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a37_myeq_k.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a43_nest_prod_list.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a44_structure_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a45_mutual_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a46_univ_max.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a47_empty_prop_idx.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a48_univ_live.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a49_imax_field.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_a50_neverzero_shapes.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_b01_idx_only_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_b01_idx_only_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_b02_m2prime_direct_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_b02_m2prime_direct_free.ndjson", .accept, some 0, .inScope⟩,
  ⟨"restrict_big_nest_level_illtyped_large.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_l9_nest_level_illtyped.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_l9c1_nest_ctorless_illtyped.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_l9c2_nest_phantom_illtyped.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_m2_defeq_levels.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_m2_mutual_mate.ndjson", .reject, some 1, .inScope⟩,
  ⟨"restrict_m2_own_levels_ok.ndjson", .accept, some 0, .inScope⟩,
  ⟨"rounds_decreasing_id.ndjson", .accept, some 0, .inScope⟩,
  ⟨"rounds_error_late.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"rounds_forward_ref.ndjson", .parseErr, some 1, .outOfScopeMalformed⟩,
  ⟨"rounds_gappy_ids.ndjson", .accept, some 0, .inScope⟩,
  ⟨"rounds_huge_gaps.ndjson", .accept, some 0, .inScope⟩,
  ⟨"sorry_name_def.ndjson", .accept, some 1, .inScope⟩,
  ⟨"sorry_unused.ndjson", .accept, some 0, .inScope⟩,
  ⟨"sorry_use.ndjson", .accept, some 2, .inScope⟩,
  ⟨"sorry_use_before_invalid.ndjson", .reject, some 2, .inScope⟩,
  ⟨"sorry_use_midstream.ndjson", .accept, some 2, .inScope⟩,
  ⟨"spine_arg_order.ndjson", .accept, some 0, .inScope⟩,
  ⟨"std_axioms.ndjson", .accept, some 0, .inScope⟩,
  ⟨"stored_rec_outparam.ndjson", .accept, some 0, .inScope⟩,
  ⟨"stored_rule_dom_redex.ndjson", .reject, some 0, .inScope⟩,
  ⟨"stored_rule_lams_short.ndjson", .reject, some 1, .inScope⟩,
  ⟨"stored_type_dom_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"stored_type_dom_redex.ndjson", .reject, some 1, .inScope⟩,
  ⟨"str_lit.ndjson", .accept, some 0, .inScope⟩,
  ⟨"str_lit_declined.ndjson", .reject, some 2, .inScope⟩,
  ⟨"str_lits.ndjson", .reject, some 0, .outOfScopeFormat320⟩,
  ⟨"str_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"str_proj_declined.ndjson", .accept, some 2, .inScope⟩,
  ⟨"strict_succ_counter.ndjson", .accept, some 0, .inScope⟩,
  ⟨"subject_reduction_redex.ndjson", .accept, some 1, .inScope⟩,
  ⟨"tolerated_axiom_unused.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tolerated_axiom_use.ndjson", .accept, some 2, .inScope⟩,
  ⟨"tower_axiom.ndjson", .accept, some 2, .inScope⟩,
  ⟨"tower_axiom_nonstd.ndjson", .accept, some 2, .inScope⟩,
  ⟨"tower_axiom_pin.ndjson", .accept, some 2, .inScope⟩,
  ⟨"tower_beqpair.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_mutual.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_nested.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_prelude.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_proj.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_quot.ndjson", .reject, some 1, .inScope⟩,
  ⟨"tower_recfield.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_struct.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_thm.ndjson", .accept, some 0, .inScope⟩,
  ⟨"tower_usedlater.ndjson", .accept, some 0, .inScope⟩,
  ⟨"trust_family.ndjson", .accept, some 0, .inScope⟩,
  ⟨"trust_native_use.ndjson", .reject, some 1, .inScope⟩,
  ⟨"trust_reduce_perturbed.ndjson", .accept, some 2, .inScope⟩,
  ⟨"uh_let_erase_type.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_let_erase_value.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_nest_key_beta_param.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_nest_key_erase.ndjson", .accept, some 0, .inScope⟩,
  ⟨"uh_nest_key_redex.ndjson", .accept, some 0, .inScope⟩,
  ⟨"uh_param_domain.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_root_beta_param.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_root_erase_nonunif.ndjson", .reject, some 1, .inScope⟩,
  ⟨"uh_root_erase_unif.ndjson", .accept, some 0, .inScope⟩,
  ⟨"uint8_ofnat_nonstandard.ndjson", .reject, some 2, .outOfScopeFormat320⟩,
  ⟨"unit_sizeof_rescue.ndjson", .accept, some 0, .inScope⟩,
  ⟨"unitlike_fieldless.ndjson", .reject, some 0, .inScope⟩,
  ⟨"unitlike_lean4_13371.ndjson", .reject, some 0, .inScope⟩,
  ⟨"unitlike_lean4_match4.ndjson", .reject, some 0, .inScope⟩,
  ⟨"unitlike_wide.ndjson", .reject, some 0, .inScope⟩,
  ⟨"unitlike_wide_boolwrap_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"unitlike_wide_foo_nat_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"unitlike_wide_pi_bad.ndjson", .reject, some 1, .inScope⟩,
  ⟨"whnf_core_loop.ndjson", .reject, some 1, .inScope⟩,
  ⟨"whnf_core_memo.ndjson", .accept, some 0, .inScope⟩,
  ⟨"whnf_core_memo_cheap.ndjson", .accept, some 0, .inScope⟩,
  ⟨"whnf_delta_loop.ndjson", .timeout, some 1, .inScope⟩,
  ⟨"wide_dup.ndjson", .reject, some 1, .inScope⟩,
  ⟨"wide_ok.ndjson", .accept, some 0, .inScope⟩,
  ⟨"wide_reject_mid.ndjson", .reject, some 1, .inScope⟩,
  ⟨"yolo_arg_escape.ndjson", .reject, some 1, .inScope⟩,
  ⟨"yolo_arg_escape_univs.ndjson", .reject, some 1, .inScope⟩,
  ⟨"yolo_decline_vs_accept.ndjson", .reject, some 1, .inScope⟩,
  ⟨"zero_ctor.ndjson", .accept, some 0, .inScope⟩,
  ⟨"zero_ctor_bad_rec.ndjson", .reject, some 1, .inScope⟩,
  ⟨"zero_ctor_false_proof.ndjson", .reject, some 1, .inScope⟩
]

#guard pinnedFixtures.size == 683
#guard (pinnedFixtures.foldl (init := ({} : Std.HashSet String)) fun s f => s.insert f.name).size == 683

/-! ## 2. Optional Pin JSON Evidence Loader (for `Nat.div`/`mod`/`gcd`/bitwise) -/

private inductive PinRef where
  | idx (i : Nat)
  | anon
  | lzero

private def parsePinRef (j : Json) : Except String PinRef :=
  match j with
  | Json.num _ => .idx <$> j.getNat?
  | Json.str "anon" => pure .anon
  | Json.str "lzero" => pure .lzero
  | _ => throw s!"bad pin ref: {j.compress}"

private inductive PinVal where
  | name (n : Ix.Kernel.Name)
  | level (l : Ix.Kernel.Level)
  | expr (e : Ix.Kernel.Expr .source)
  deriving Inhabited

private def decodePinBlob (j : Json) : Except String (Ix.Kernel.Expr .source) := do
  let rootRef ← parsePinRef (← j.getObjVal? "root")
  let entriesJ ← (← j.getObjVal? "entries").getArr?
  let mut vals : Array PinVal := Array.emptyWithCapacity entriesJ.size
  let mut lpIds : Std.HashMap Ix.Kernel.Name Nat := {}
  let mut nextLp : Nat := 0
  let getName (vals : Array PinVal) : PinRef → Except String Ix.Kernel.Name
    | .anon => pure .anonymous
    | .idx i =>
      match vals[i]? with
      | some (.name n) => pure n
      | _ => throw s!"pin ref {i} is not a name"
    | _ => throw "lzero used as name"
  let getLevel (vals : Array PinVal) : PinRef → Except String Ix.Kernel.Level
    | .lzero => pure .zero
    | .idx i =>
      match vals[i]? with
      | some (.level l) => pure l
      | _ => throw s!"pin ref {i} is not a level"
    | _ => throw "anon used as level"
  let getExpr (vals : Array PinVal) : PinRef → Except String (Ix.Kernel.Expr .source)
    | .idx i =>
      match vals[i]? with
      | some (.expr e) => pure e
      | _ => throw s!"pin ref {i} is not an expr"
    | _ => throw "anon/lzero used as expr"
  for ej in entriesJ do
    let a ← ej.getArr?
    let at? (i : Nat) : Except String Json :=
      match a[i]? with
      | some v => pure v
      | none => throw s!"pin entry missing field {i}"
    let tag ← (← at? 0).getStr?
    let v ← match tag with
      | "ns" =>
        let p ← getName vals (← parsePinRef (← at? 1))
        let s ← (← at? 2).getStr?
        pure (PinVal.name (.str p s))
      | "nn" =>
        let p ← getName vals (← parsePinRef (← at? 1))
        let n ← (← at? 2).getNat?
        pure (PinVal.name (.num p n))
      | "ls" =>
        let u ← getLevel vals (← parsePinRef (← at? 1))
        pure (PinVal.level (.succ u))
      | "lM" =>
        let u ← getLevel vals (← parsePinRef (← at? 1))
        let w ← getLevel vals (← parsePinRef (← at? 2))
        pure (PinVal.level (.max u w))
      | "lI" =>
        let u ← getLevel vals (← parsePinRef (← at? 1))
        let w ← getLevel vals (← parsePinRef (← at? 2))
        pure (PinVal.level (.imax u w))
      | "lp" =>
        let nm ← getName vals (← parsePinRef (← at? 1))
        let id := match lpIds[nm]? with
          | some i => i
          | none => nextLp
        if !lpIds.contains nm then
          lpIds := lpIds.insert nm nextLp
          nextLp := nextLp + 1
        pure (PinVal.level (.param id))
      | "b" =>
        pure (PinVal.expr (.bvar (← (← at? 1).getNat?)))
      | "f" =>
        let idx ← (← at? 1).getNat?
        let ty ← getExpr vals (← parsePinRef (← at? 2))
        pure (PinVal.expr (.fvar idx ty))
      | "s" =>
        let u ← getLevel vals (← parsePinRef (← at? 1))
        pure (PinVal.expr (.sort u))
      | "c" =>
        let nm ← getName vals (← parsePinRef (← at? 1))
        let usJ ← (← at? 2).getArr?
        let us ← usJ.toList.mapM fun uj => do getLevel vals (← parsePinRef uj)
        pure (PinVal.expr (.const (Key.ofName nm) us))
      | "a" =>
        let f ← getExpr vals (← parsePinRef (← at? 1))
        let arg ← getExpr vals (← parsePinRef (← at? 2))
        pure (PinVal.expr (.app f arg))
      | "lam" =>
        let ty ← getExpr vals (← parsePinRef (← at? 1))
        let bd ← getExpr vals (← parsePinRef (← at? 2))
        pure (PinVal.expr (.lam ty bd .leanNever))
      | "fa" =>
        let ty ← getExpr vals (← parsePinRef (← at? 1))
        let bd ← getExpr vals (← parsePinRef (← at? 2))
        pure (PinVal.expr (.forallE ty bd .leanNever))
      | "le" =>
        let ty ← getExpr vals (← parsePinRef (← at? 1))
        let vl ← getExpr vals (← parsePinRef (← at? 2))
        let bd ← getExpr vals (← parsePinRef (← at? 3))
        pure (PinVal.expr (.letE ty vl bd {}))
      | "ln" =>
        pure (PinVal.expr (.lit (.natVal (← (← at? 1).getNat?))))
      | "lstr" =>
        pure (PinVal.expr (.lit (.strVal (← (← at? 1).getStr?))))
      | "p" =>
        let sn ← getName vals (← parsePinRef (← at? 1))
        let idx ← (← at? 2).getNat?
        let sub ← getExpr vals (← parsePinRef (← at? 3))
        pure (PinVal.expr (.proj (Key.ofName sn) idx sub))
      | other => throw s!"unknown pin entry tag {other}"
    vals := vals.push v
  getExpr vals rootRef

private def roleOfOpName : String → Option Role
  | "Nat.div" => some .natDiv
  | "Nat.mod" => some .natMod
  | "Nat.gcd" => some .natGcd
  | "Nat.land" => some .natLand
  | "Nat.lor" => some .natLor
  | "Nat.xor" => some .natXor
  | "Nat.shiftLeft" => some .natShiftLeft
  | "Nat.shiftRight" => some .natShiftRight
  | _ => none

/-- Default structural-Nat operation evidence (no external pin file required). -/
def structuralNatOpEvidence : Evidences .source :=
  let roles : List Role := [.natPred, .natAdd, .natSub, .natMul, .natPow, .natBeq, .natBle]
  roles.map fun r =>
    let n := (natOpEquationsFO (md := .source) 0 (roleKey r)).length
    (r, List.replicate n .defeq)

/-- Load optional non-structural `Nat` operation pin proofs from a JSON file. -/
def loadPinEvidence (pinPath? : Option System.FilePath) : IO (Evidences .source) := do
  let base := structuralNatOpEvidence
  let some path := pinPath? | return base
  let text ← IO.FS.readFile path
  let j ← IO.ofExcept (Json.parse text)
  let ops ← IO.ofExcept (j.getObjVal? "ops" >>= Json.getArr?)
  let mut extra : Evidences .source := []
  for opJ in ops do
    let opName ← IO.ofExcept (opJ.getObjVal? "op" >>= Json.getStr?)
    if let some r := roleOfOpName opName then
      let proofsJ ← IO.ofExcept (opJ.getObjVal? "proofs" >>= Json.getArr?)
      let mut es : List (Evidence (Key .source × Ix.Kernel.Expr .source)) := []
      for pj in proofsJ do
        let e ← IO.ofExcept (decodePinBlob pj)
        es := es ++ [.proof (roleKey r, e)]
      extra := extra ++ [(r, es)]
  return base ++ extra

/-! ## 3. NDJSON Parser → `Array (Declaration .source)` via `IxCK` Reader -/

private structure ParseState where
  seenMeta : Bool := false
  names : Std.HashMap Nat Ix.Kernel.Name := Std.HashMap.emptyWithCapacity 1024 |>.insert 0 .anonymous
  levels : Std.HashMap Nat Ix.Kernel.Level := Std.HashMap.emptyWithCapacity 64 |>.insert 0 .zero
  exprs : Std.HashMap Nat (Ix.Kernel.Expr .source) := Std.HashMap.emptyWithCapacity 2048
  lpIds : Std.HashMap Ix.Kernel.Name Nat := {}
  nextLp : Nat := 0
  readerSt : Ix.Kernel.Reader.State .source
  decls : Array (Declaration .source) := #[]
  metaNotes : Array String := #[]

private def addNote (st : ParseState) (note : String) : ParseState :=
  if st.metaNotes.contains note then st else { st with metaNotes := st.metaNotes.push note }

private def internLp (st : ParseState) (nm : Ix.Kernel.Name) : Nat × ParseState :=
  match st.lpIds[nm]? with
  | some id => (id, st)
  | none =>
    let id := st.nextLp
    (id, { st with lpIds := st.lpIds.insert nm id, nextLp := id + 1 })

private def getNameIdx (st : ParseState) (j : Json) : Except String Ix.Kernel.Name := do
  let i ← j.getNat?
  match st.names[i]? with
  | some n => pure n
  | none => throw s!"undefined name index {i}"

private def getLevelIdx (st : ParseState) (j : Json) : Except String Ix.Kernel.Level := do
  let i ← j.getNat?
  match st.levels[i]? with
  | some l => pure l
  | none => throw s!"undefined level index {i}"

private def getExprIdx (st : ParseState) (j : Json) : Except String (Ix.Kernel.Expr .source) := do
  let i ← j.getNat?
  match st.exprs[i]? with
  | some e => pure e
  | none => throw s!"undefined expr index {i}"

private def getNameList (st : ParseState) (j : Json) : Except String (List Ix.Kernel.Name) := do
  let a ← j.getArr?
  a.toList.mapM (getNameIdx st)

private def getLevelList (st : ParseState) (j : Json) : Except String (List Ix.Kernel.Level) := do
  let a ← j.getArr?
  a.toList.mapM (getLevelIdx st)

private def parseHints (j : Json) : Except String ReducibilityHint :=
  match j with
  | .str "opaque" => pure .opaque
  | .str "abbrev" => pure .abbrev
  | .obj _ => do
    let n ← j.getObjVal? "regular" >>= Json.getNat?
    pure (.regular n)
  | _ => throw s!"bad hints: {j.compress}"

private def parseQuotKind (s : String) : Except String QuotKind :=
  match s with
  | "type" => pure .type
  | "ctor" => pure .ctor
  | "lift" => pure .lift
  | "ind" => pure .ind
  | other => throw s!"unknown quot kind {other}"

private def piTeleLen : Ix.Kernel.Expr .source → Nat
  | .forallE _ b _ => 1 + piTeleLen b
  | _ => 0

inductive ParseOutcome where
  | ok (prepared : Array (Declaration .source)) (rawDeclCount : Nat) (metaNotes : Array String)
  | parseErr (msg : String) (metaNotes : Array String)
  | unsupported (what : String) (metaNotes : Array String)
  | lowerReject (msg : String) (metaNotes : Array String)
  | lowerDecline (msg : String) (metaNotes : Array String)

private def parseCV (st : ParseState) (j : Json) :
    Except String (ConstantVal .source × ParseState × Ix.Kernel.Name) := do
  let nm ← getNameIdx st (← j.getObjVal? "name")
  let lpsNames ← getNameList st (← j.getObjVal? "levelParams")
  let mut st := st
  let mut lps : List LevelParam := []
  for ln in lpsNames do
    let (id, st') := internLp st ln
    st := st'
    lps := lps ++ [id]
  let ty ← getExprIdx st (← j.getObjVal? "type")
  pure (⟨Key.ofName nm, lps, ty⟩, st, nm)

private def remapLevel (σ : Nat → Nat) : Ix.Kernel.Level → Ix.Kernel.Level
  | .zero => .zero
  | .succ u => .succ (remapLevel σ u)
  | .max u v => .max (remapLevel σ u) (remapLevel σ v)
  | .imax u v => .imax (remapLevel σ u) (remapLevel σ v)
  | .param p => .param (σ p)

private def remapExprGo (σ : Nat → Nat)
    (memo : Std.HashMap (Ix.Kernel.Expr .source) (Ix.Kernel.Expr .source))
    (e : Ix.Kernel.Expr .source) :
    Ix.Kernel.Expr .source × Std.HashMap (Ix.Kernel.Expr .source) (Ix.Kernel.Expr .source) :=
  if !lpOfData e.data then (e, memo)
  else
    match memo[e]? with
    | some r => (r, memo)
    | none =>
      let (r, memo') := match e with
        | .bvar _ | .lit _ => (e, memo)
        | .fvar i ty =>
          let (ty', m1) := remapExprGo σ memo ty
          (.fvar i ty', m1)
        | .sort u => (.sort (remapLevel σ u), memo)
        | .const n us => (.const n (us.map (remapLevel σ)), memo)
        | .app f a =>
          let (f', m1) := remapExprGo σ memo f
          let (a', m2) := remapExprGo σ m1 a
          (.app f' a', m2)
        | .lam ty b bm =>
          let (ty', m1) := remapExprGo σ memo ty
          let (b', m2) := remapExprGo σ m1 b
          (.lam ty' b' bm, m2)
        | .forallE ty b bm =>
          let (ty', m1) := remapExprGo σ memo ty
          let (b', m2) := remapExprGo σ m1 b
          (.forallE ty' b' bm, m2)
        | .letE ty v b lm =>
          let (ty', m1) := remapExprGo σ memo ty
          let (v', m2) := remapExprGo σ m1 v
          let (b', m3) := remapExprGo σ m2 b
          (.letE ty' v' b' lm, m3)
        | .proj s i sub =>
          let (sub', m1) := remapExprGo σ memo sub
          (.proj s i sub', m1)
      (r, memo'.insert e r)

private def mkPosMap (lps : List LevelParam) : Nat → Nat :=
  let base := lps.length + 1
  fun p =>
    match lps.idxOf? p with
    | some i => i
    | none => base + p

private def mkRecPosMap (blockLps rLps : List LevelParam) : Nat → Nat :=
  let n := blockLps.length
  match rLps with
  | elim :: rest =>
    if rest == blockLps && !blockLps.contains elim then
      let base := n + 2
      fun p =>
        if p == elim then n
        else match blockLps.idxOf? p with
          | some i => i
          | none => base + p
    else mkPosMap blockLps
  | [] => mkPosMap blockLps

private def remapCVWith (σ : Nat → Nat) (cv : ConstantVal .source) : ConstantVal .source :=
  { cv with levelParams := cv.levelParams.map σ, type := (remapExprGo σ {} cv.type).1 }

private def remapCVAndVal (cv : ConstantVal .source) (val : Ix.Kernel.Expr .source) :
    ConstantVal .source × Ix.Kernel.Expr .source :=
  let σ := mkPosMap cv.levelParams
  let (ty', m1) := remapExprGo σ {} cv.type
  let (val', _) := remapExprGo σ m1 val
  ({ cv with levelParams := cv.levelParams.map σ, type := ty' }, val')

private def hexDigitVal? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def parseHex4 (cs : Array Char) (i : Nat) : Option Nat := do
  let d0 ← cs[i]? >>= hexDigitVal?
  let d1 ← cs[i+1]? >>= hexDigitVal?
  let d2 ← cs[i+2]? >>= hexDigitVal?
  let d3 ← cs[i+3]? >>= hexDigitVal?
  pure (((d0 * 16 + d1) * 16 + d2) * 16 + d3)

private def hasInvalidJsonSurrogate (line : String) : Bool := Id.run do
  let cs := line.toList.toArray
  let n := cs.size
  let mut inStr := false
  let mut i := 0
  while i < n do
    let c := cs[i]!
    if !inStr then
      if c == '"' then inStr := true
      i := i + 1
    else
      if c == '"' then
        inStr := false
        i := i + 1
      else if c == '\\' then
        if i + 1 < n && cs[i + 1]! == 'u' then
          match parseHex4 cs (i + 2) with
          | none => return true
          | some cp =>
            if 0xD800 ≤ cp && cp ≤ 0xDBFF then
              if i + 11 < n && cs[i + 6]! == '\\' && cs[i + 7]! == 'u' then
                match parseHex4 cs (i + 8) with
                | some lo =>
                  if 0xDC00 ≤ lo && lo ≤ 0xDFFF then i := i + 12 else return true
                | none => return true
              else return true
            else if 0xDC00 ≤ cp && cp ≤ 0xDFFF then return true
            else i := i + 6
        else i := i + 2
      else i := i + 1
  return false

private def parseRecRule (st : ParseState) (j : Json) : Except String (RecRule .source) := do
  let ctorNm ← getNameIdx st (← j.getObjVal? "ctor")
  let nfields ← (← j.getObjVal? "nfields").getNat?
  let rhs ← getExprIdx st (← j.getObjVal? "rhs")
  pure { ctor := Key.ofName ctorNm, nfields, ctorParams := 0, fire := .inert, rhs }

private def processInductive (st : ParseState) (body : Json) :
    Except ParseOutcome ParseState := do
  let toParseErr {α} (e : Except String α) : Except ParseOutcome α :=
    e.mapError fun m => .parseErr m st.metaNotes
  let mut st := st
  let tysJ ← toParseErr (body.getObjVal? "types" >>= Json.getArr?)
  let ctsJ ← toParseErr (body.getObjVal? "ctors" >>= Json.getArr?)
  let rcsJ ← toParseErr (body.getObjVal? "recs" >>= Json.getArr?)

  let mut rawTypes : Array (ConstantVal .source × Nat × Nat × List Ix.Kernel.Name × List Ix.Kernel.Name × Ix.Kernel.Name) := #[]
  let mut flagCount := 0
  let mut partialFlag := false
  for tj in tysJ do
    let isUns ← toParseErr (match tj.getObjVal? "isUnsafe" with
      | .ok v => v.getBool?
      | .error _ => pure false)
    if isUns then
      throw (.lowerDecline "unsafe inductive declaration" st.metaNotes)
    let (cv, st', nm) ← toParseErr (parseCV st tj)
    st := st'
    let nP ← toParseErr (tj.getObjVal? "numParams" >>= Json.getNat?)
    let nIdx ← toParseErr (match tj.getObjVal? "numIndices" with
      | .ok v => v.getNat?
      | .error _ => pure 0)
    let allNs ← toParseErr (match tj.getObjVal? "all" with
      | .ok v => getNameList st v
      | .error _ => pure [nm])
    let ctorNs ← toParseErr (tj.getObjVal? "ctors" >>= getNameList st)
    let fKeys := #["isImpredicative", "isK", "hasProjections", "hasEta", "hasLargeElim"]
    let present := fKeys.foldl (fun acc k => if (tj.getObjVal? k).isOk then acc + 1 else acc) 0
    if present == 5 then flagCount := flagCount + 1
    else if present > 0 then partialFlag := true
    rawTypes := rawTypes.push (cv, nP, nIdx, allNs, ctorNs, nm)

  if flagCount > 0 then st := addNote st "has_ind_flags"
  if partialFlag || (flagCount > 0 && flagCount != rawTypes.size) then
    st := addNote st "partial_ind_flags"

  let nPd := rawTypes[0]?.map (·.2.1) |>.getD 0
  unless rawTypes.all (fun t => t.2.1 == nPd) do
    throw (.lowerDecline "inductive block whose type records disagree on numParams" st.metaNotes)

  let tyNames := rawTypes.toList.map (·.2.2.2.2.2)
  for t in rawTypes do
    if t.2.2.2.1 != tyNames then
      st := addNote st "all_mismatch"

  let mut ctorMap : Std.HashMap Ix.Kernel.Name (ConstantVal .source × Nat × Nat × Option Nat × Option Ix.Kernel.Name) := {}
  let mut rawCtorList : Array (ConstantVal .source × Nat × Nat × Ix.Kernel.Name) := #[]
  for cj in ctsJ do
    let isUns ← toParseErr (match cj.getObjVal? "isUnsafe" with
      | .ok v => v.getBool?
      | .error _ => pure false)
    if isUns then
      throw (.lowerDecline "unsafe constructor declaration" st.metaNotes)
    let (cv, st', nm) ← toParseErr (parseCV st cj)
    st := st'
    let cnP ← toParseErr (cj.getObjVal? "numParams" >>= Json.getNat?)
    let cnF ← toParseErr (cj.getObjVal? "numFields" >>= Json.getNat?)
    let cidx? : Option Nat := match cj.getObjVal? "cidx" with
      | .ok v => v.getNat?.toOption
      | .error _ => none
    let induct? : Option Ix.Kernel.Name := match cj.getObjVal? "induct" with
      | .ok v => (getNameIdx st v).toOption
      | .error _ => none
    ctorMap := ctorMap.insert nm (cv, cnP, cnF, cidx?, induct?)
    rawCtorList := rawCtorList.push (cv, cnP, cnF, nm)

  let listedFlat := rawTypes.toList.flatMap (·.2.2.2.2.1)
  if !listedFlat.Nodup then
    st := addNote st "dup_ctor_listed"
  if listedFlat.length != ctsJ.size then
    st := addNote st "ctor_count_mismatch"

  let mut orderedCtors : Array (CVal .source × Nat × Nat) := #[]
  let mut ctorLookupOk := true
  for t in rawTypes do
    let T := t.2.2.2.2.2
    let mut j := 0
    for cn in t.2.2.2.2.1 do
      match ctorMap[cn]? with
      | none =>
        st := addNote st "missing_listed_ctor"
        ctorLookupOk := false
      | some (cv, cnP, cnF, cidx?, induct?) =>
        if let some ci := cidx? then
          if ci != j then st := addNote st "cidx_mismatch"
        if let some iw := induct? then
          if iw != T then st := addNote st "induct_mismatch"
        if nPd + cnF != piTeleLen cv.type then
          st := addNote st "numFields_mismatch"
        orderedCtors := orderedCtors.push (cv, cnP, cnF)
      j := j + 1

  if !ctorLookupOk then
    orderedCtors := rawCtorList.map fun (cv, cnP, cnF, _) => (cv, cnP, cnF)

  let mut recs : Array (CVal .source × RecCounts × List (RecRule .source)) := #[]
  for rj in rcsJ do
    let isUns ← toParseErr (match rj.getObjVal? "isUnsafe" with
      | .ok v => v.getBool?
      | .error _ => pure false)
    if isUns then
      throw (.lowerDecline "unsafe recursor declaration" st.metaNotes)
    let (cv, st', rnm) ← toParseErr (parseCV st rj)
    st := st'
    let rAll ← toParseErr (match rj.getObjVal? "all" with
      | .ok v => getNameList st v
      | .error _ => pure tyNames)
    if rAll != tyNames then
      st := addNote st "rec_all_mismatch"
    let rP ← toParseErr (rj.getObjVal? "numParams" >>= Json.getNat?)
    let rM ← toParseErr (rj.getObjVal? "numMotives" >>= Json.getNat?)
    let rMin ← toParseErr (rj.getObjVal? "numMinors" >>= Json.getNat?)
    let rI ← toParseErr (rj.getObjVal? "numIndices" >>= Json.getNat?)
    let rK ← toParseErr (rj.getObjVal? "k" >>= Json.getBool?)
    let rulesJ ← toParseErr (rj.getObjVal? "rules" >>= Json.getArr?)
    let rules ← toParseErr (rulesJ.toList.mapM (parseRecRule st))
    let motive? : Option Nat := match rnm with
      | .str T "rec" => tyNames.idxOf? T
      | _ => none
    recs := recs.push (cv, { params := rP, motives := rM, minors := rMin, indices := rI, k := rK, motive := motive? }, rules)

  let blockLps : List LevelParam := rawTypes[0]?.map (·.1.levelParams) |>.getD []
  let σBlock := mkPosMap blockLps
  let remapIndOrCtorCV (cv : ConstantVal .source) : ConstantVal .source :=
    remapCVWith σBlock cv
  let remapRec (cv : ConstantVal .source) (rules : List (RecRule .source)) :
      ConstantVal .source × List (RecRule .source) :=
    let σ := mkRecPosMap blockLps cv.levelParams
    let (ty', m1) := remapExprGo σ {} cv.type
    let (rules', _) := rules.foldl (init := ([], m1)) fun (acc, m) rl =>
      let (rhs', m') := remapExprGo σ m rl.rhs
      (acc ++ [{ rl with rhs := rhs' }], m')
    ({ cv with levelParams := cv.levelParams.map σ, type := ty' }, rules')

  let rb : BlockRead .source := {
    numParams := nPd
    types := rawTypes.map fun (cv, nP, nIdx, _, _, _) => (remapIndOrCtorCV cv, nP, nIdx)
    ctors := orderedCtors.map fun (cv, cnP, cnF) => (remapIndOrCtorCV cv, cnP, cnF)
    ctorNames := rawTypes.map fun t => t.2.2.2.2.1.map Key.ofName
    recs := recs.map fun (cv, rc, rules) =>
      let (cv', rules') := remapRec cv rules
      (cv', rc, rules')
  }
  match lowerInductive st.readerSt rb with
  | .error (.malformed m) => throw (.lowerReject m st.metaNotes)
  | .error (.declined m) => throw (.lowerDecline m st.metaNotes)
  | .ok rd =>
    let st' := { st with
      readerSt := st.readerSt.commit rd
      decls := st.decls ++ rd.decls }
    return st'

private def parseLine (st : ParseState) (line : String) (lineNo : Nat) :
    Except ParseOutcome ParseState := do
  let mut st := st
  let toParseErr {α} (st : ParseState) (e : Except String α) : Except ParseOutcome α :=
    e.mapError fun m => .parseErr s!"line {lineNo}: {m}" st.metaNotes
  if line.isEmpty then
    st := addNote st "blank_line"
    return st
  if hasInvalidJsonSurrogate line then
    throw (.parseErr s!"line {lineNo}: invalid_json_surrogate" (st.metaNotes.push "json_lone_surrogate"))
  let j ← toParseErr st (Json.parse line)
  let .obj kvs := j | throw (.parseErr s!"line {lineNo}: expected JSON object" st.metaNotes)
  if !st.seenMeta then
    if let some _ := kvs.get? "meta" then
      return { st with seenMeta := true }
    else
      st := addNote st "meta_absent"
      st := { st with seenMeta := true }
  else if let some _ := kvs.get? "meta" then
    st := addNote st "meta_repeated"
    return st

  if let some inJ := kvs.get? "in" then
    let idx ← toParseErr st inJ.getNat?
    if st.names.contains idx then st := addNote st "rebound_name"
    let nm ← if let some body := kvs.get? "str" then do
        let pre ← toParseErr st (body.getObjVal? "pre" >>= getNameIdx st)
        let s ← toParseErr st (body.getObjVal? "str" >>= Json.getStr?)
        pure (Ix.Kernel.Name.str pre s)
      else if let some body := kvs.get? "num" then do
        let pre ← toParseErr st (body.getObjVal? "pre" >>= getNameIdx st)
        let n ← toParseErr st (body.getObjVal? "i" >>= Json.getNat?)
        pure (Ix.Kernel.Name.num pre n)
      else throw (.parseErr s!"line {lineNo}: unknown name record" st.metaNotes)
    return { st with names := st.names.insert idx nm }
  else if let some ilJ := kvs.get? "il" then
    let idx ← toParseErr st ilJ.getNat?
    if st.levels.contains idx then st := addNote st "rebound_level"
    let (lv, st') ← if let some body := kvs.get? "succ" then do
        let u ← toParseErr st (getLevelIdx st body)
        pure (Ix.Kernel.Level.succ u, st)
      else if let some body := kvs.get? "max" then do
        let a ← toParseErr st body.getArr?
        if a.size != 2 then throw (.parseErr s!"line {lineNo}: max expects 2" st.metaNotes)
        let u ← toParseErr st (getLevelIdx st a[0]!)
        let v ← toParseErr st (getLevelIdx st a[1]!)
        pure (Ix.Kernel.Level.max u v, st)
      else if let some body := kvs.get? "imax" then do
        let a ← toParseErr st body.getArr?
        if a.size != 2 then throw (.parseErr s!"line {lineNo}: imax expects 2" st.metaNotes)
        let u ← toParseErr st (getLevelIdx st a[0]!)
        let v ← toParseErr st (getLevelIdx st a[1]!)
        pure (Ix.Kernel.Level.imax u v, st)
      else if let some body := kvs.get? "param" then do
        let nm ← toParseErr st (getNameIdx st body)
        let (id, st1) := internLp st nm
        pure (Ix.Kernel.Level.param id, st1)
      else throw (.parseErr s!"line {lineNo}: unknown level record" st.metaNotes)
    return { st' with levels := st'.levels.insert idx lv }
  else if let some ieJ := kvs.get? "ie" then
    let idx ← toParseErr st ieJ.getNat?
    if st.exprs.contains idx then st := addNote st "rebound_expr"
    let e ← if let some body := kvs.get? "bvar" then do
        pure (Ix.Kernel.Expr.bvar (← toParseErr st body.getNat?))
      else if let some body := kvs.get? "sort" then do
        pure (Ix.Kernel.Expr.sort (← toParseErr st (getLevelIdx st body)))
      else if let some body := kvs.get? "const" then do
        let nm ← toParseErr st (body.getObjVal? "name" >>= getNameIdx st)
        let us ← toParseErr st (body.getObjVal? "us" >>= getLevelList st)
        pure (Ix.Kernel.Expr.const (Key.ofName nm) us)
      else if let some body := kvs.get? "app" then do
        let f ← toParseErr st (body.getObjVal? "fn" >>= getExprIdx st)
        let a ← toParseErr st (body.getObjVal? "arg" >>= getExprIdx st)
        pure (Ix.Kernel.Expr.app f a)
      else if let some body := kvs.get? "lam" then do
        let ty ← toParseErr st (body.getObjVal? "type" >>= getExprIdx st)
        let bd ← toParseErr st (body.getObjVal? "body" >>= getExprIdx st)
        pure (Ix.Kernel.Expr.lam ty bd .leanNever)
      else if let some body := kvs.get? "forallE" then do
        let ty ← toParseErr st (body.getObjVal? "type" >>= getExprIdx st)
        let bd ← toParseErr st (body.getObjVal? "body" >>= getExprIdx st)
        pure (Ix.Kernel.Expr.forallE ty bd .leanNever)
      else if let some body := kvs.get? "letE" then do
        let ty ← toParseErr st (body.getObjVal? "type" >>= getExprIdx st)
        let vl ← toParseErr st (body.getObjVal? "value" >>= getExprIdx st)
        let bd ← toParseErr st (body.getObjVal? "body" >>= getExprIdx st)
        let nd ← toParseErr st (match body.getObjVal? "nondep" with
          | .ok v => v.getBool?
          | .error _ => pure false)
        pure (Ix.Kernel.Expr.letE ty vl bd ⟨nd, LetDisplay.anon⟩)
      else if let some body := kvs.get? "proj" then do
        let tn ← toParseErr st (body.getObjVal? "typeName" >>= getNameIdx st)
        let i ← toParseErr st (body.getObjVal? "idx" >>= Json.getNat?)
        let s ← toParseErr st (body.getObjVal? "struct" >>= getExprIdx st)
        pure (Ix.Kernel.Expr.proj (Key.ofName tn) i s)
      else if let some body := kvs.get? "natVal" then do
        let s ← toParseErr st body.getStr?
        let some n := s.toNat?
          | throw (.parseErr s!"line {lineNo}: bad natVal {String.ofList (s.toList.take 40)}" st.metaNotes)
        if toString n != s then st := addNote st "non_canonical_natVal"
        pure (Ix.Kernel.Expr.lit (.natVal n))
      else if let some body := kvs.get? "strVal" then do
        let s ← toParseErr st body.getStr?
        pure (Ix.Kernel.Expr.lit (.strVal s))
      else if let some body := kvs.get? "mdata" then do
        toParseErr st (body.getObjVal? "expr" >>= getExprIdx st)
      else if (kvs.get? "byteArrayVal").isSome then do
        throw (.unsupported "byteArrayVal" st.metaNotes)
      else throw (.parseErr s!"line {lineNo}: unknown expr record" st.metaNotes)
    return { st with exprs := st.exprs.insert idx e }
  else if let some body := kvs.get? "axiom" then
    let isUns ← toParseErr st (match body.getObjVal? "isUnsafe" with
      | .ok v => v.getBool?
      | .error _ => pure false)
    if isUns then throw (.lowerDecline "unsafe axiom" st.metaNotes)
    let (cv0, st', _) ← toParseErr st (parseCV st body)
    let cv := remapCVWith (mkPosMap cv0.levelParams) cv0
    let decl := Declaration.axiomDecl cv
    let rd : Ix.Kernel.Reader.Read .source := { decls := #[decl] }
    return { st' with readerSt := st'.readerSt.commit rd, decls := st'.decls.push decl }
  else if let some body := kvs.get? "def" then
    let safetyS ← toParseErr st (body.getObjVal? "safety" >>= Json.getStr?)
    if safetyS != "safe" then
      throw (.lowerDecline s!"definition with safety {safetyS}" st.metaNotes)
    let (cv0, st', _) ← toParseErr st (parseCV st body)
    let vl0 ← toParseErr st' (body.getObjVal? "value" >>= getExprIdx st')
    let (cv, vl) := remapCVAndVal cv0 vl0
    let hint ← toParseErr st' (match body.getObjVal? "hints" with
      | .ok hj => parseHints hj
      | .error _ => pure (.regular 0))
    let heights := fun n => st'.readerSt.heights.getD n 0
    match lowerDefinition (some hint) st'.readerSt heights cv vl .defn .safe with
    | .error (.malformed m) => throw (.lowerReject m st'.metaNotes)
    | .error (.declined m) => throw (.lowerDecline m st'.metaNotes)
    | .ok (decl, rew) =>
      let rd : Ix.Kernel.Reader.Read .source := { decls := #[decl], projRewrites := if rew then 1 else 0 }
      return { st' with readerSt := st'.readerSt.commit rd, decls := st'.decls.push decl }
  else if let some body := kvs.get? "thm" then
    let (cv0, st', _) ← toParseErr st (parseCV st body)
    let vl0 ← toParseErr st' (body.getObjVal? "value" >>= getExprIdx st')
    let (cv, vl) := remapCVAndVal cv0 vl0
    let heights := fun n => st'.readerSt.heights.getD n 0
    match lowerDefinition none st'.readerSt heights cv vl .thm .safe with
    | .error (.malformed m) => throw (.lowerReject m st'.metaNotes)
    | .error (.declined m) => throw (.lowerDecline m st'.metaNotes)
    | .ok (decl, rew) =>
      let rd : Ix.Kernel.Reader.Read .source := { decls := #[decl], projRewrites := if rew then 1 else 0 }
      return { st' with readerSt := st'.readerSt.commit rd, decls := st'.decls.push decl }
  else if let some body := kvs.get? "opaque" then
    let isUns ← toParseErr st (match body.getObjVal? "isUnsafe" with
      | .ok v => v.getBool?
      | .error _ => pure false)
    if isUns then throw (.lowerDecline "unsafe opaque declaration" st.metaNotes)
    let (cv0, st', _) ← toParseErr st (parseCV st body)
    let vl0 ← toParseErr st' (body.getObjVal? "value" >>= getExprIdx st')
    let (cv, vl) := remapCVAndVal cv0 vl0
    let heights := fun n => st'.readerSt.heights.getD n 0
    match lowerDefinition none st'.readerSt heights cv vl .opaq .safe with
    | .error (.malformed m) => throw (.lowerReject m st'.metaNotes)
    | .error (.declined m) => throw (.lowerDecline m st'.metaNotes)
    | .ok (decl, _) =>
      let rd : Ix.Kernel.Reader.Read .source := { decls := #[decl] }
      return { st' with readerSt := st'.readerSt.commit rd, decls := st'.decls.push decl }
  else if let some body := kvs.get? "quot" then
    let (cv0, st', _) ← toParseErr st (parseCV st body)
    let cv := remapCVWith (mkPosMap cv0.levelParams) cv0
    let qk ← toParseErr st' (body.getObjVal? "kind" >>= Json.getStr? >>= parseQuotKind)
    let decl := Declaration.quotDecl qk cv
    let rd : Ix.Kernel.Reader.Read .source := { decls := #[decl] }
    return { st' with readerSt := st'.readerSt.commit rd, decls := st'.decls.push decl }
  else if let some body := kvs.get? "inductive" then
    processInductive st body
  else
    throw (.parseErr s!"line {lineNo}: unknown record" st.metaNotes)

/-- Parse one `.ndjson` fixture file and lower it via `IxCK`'s reader and prelude prep. -/
def parseFixture (pre : Ix.Kernel.Reader.Prelude .source) (path : System.FilePath) :
    IO ParseOutcome := do
  let rawBytes ← IO.FS.readBinFile path
  let some text := String.fromUTF8? rawBytes
    | return .parseErr "invalid_utf8" #["invalid_utf8"]
  let mut st : ParseState := { readerSt := pre.state }
  let lines := text.splitOn "\n"
  let effectiveLines :=
    if lines.length >= 1 && lines.getLast! == "" then lines.dropLast else lines
  let mut lineNo := 0
  for rawLine in effectiveLines do
    lineNo := lineNo + 1
    let line := if rawLine.endsWith "\r" then String.ofList rawLine.toList.dropLast else rawLine
    match parseLine st line lineNo with
    | .ok st' => st := st'
    | .error out => return out
  let prepared := Ix.Kernel.Frontend.preparePrelude pre.ix st.decls
  return .ok prepared st.decls.size st.metaNotes

/-! ## 4. `IxCK` Host & `Circuit` Drivers -/

structure CheckRes where
  status : String
  detail : String := ""
  pos : Option Nat := none
  deriving Repr

/-- Run `IxCK` host verified checker (`Ix.Kernel.Cached.checkDecls .verified`). -/
def runHost (ev : Evidences .source) (ds : Array (Declaration .source)) : CheckRes :=
  match Ix.Kernel.Cached.checkDecls .verified ev ds { workers := some 1 } with
  | .ok _ => { status := "ACCEPT" }
  | .error (err, pos) =>
    match err with
    | .invalid m => { status := "REJECT", detail := Ix.Kernel.Msg.render toString m, pos := some pos }
    | .notImplemented m => { status := "DECLINE", detail := Ix.Kernel.Msg.render toString m, pos := some pos }
    | .internal m => { status := "INTERNAL", detail := Ix.Kernel.Msg.render toString m, pos := some pos }

private def insertPlannedSafe (trie : FinalTrie .source) (limit : Nat)
    (cis : List (ConstantInfo .source)) : FinalTrie .source := Id.run do
  let mut t := trie
  let mut slot := limit
  for ci in cis do
    slot := slot + 1
    if (t.find? ci.name).isNone then
      t := t.insert ci.name (slot, ci)
  return t

private def planOneCircuit (fuel : Nat) (ctx : FinalEnv .source)
    (env : Env .source) (d : Declaration .source) : List (ConstantInfo .source) :=
  match d with
  | .basisDecl kind => kind.declsA
  | .quotDecl k cv =>
    if quotPinHitFO k cv then
      match k with
      | .type => BasisKind.quotK.declsA
      | _ => []
    else []
  | .axiomDecl cv =>
    if keyEqFO cv.name quotSoundName || keyIsCompilerTrustAxiomFO cv.name ||
        keyEqFO cv.name sorryAxName then []
    else
      let ty' := match annotateFinal fuel ctx false 0 cv.type with
        | .ok t => t | .error _ => cv.type
      [.axiomInfo { cv with type := ty' }]
  | .defnDecl cv val hint =>
    let ty' := match annotateFinal fuel ctx false 0 cv.type with
      | .ok t => t | .error _ => cv.type
    let jv := match annotateFinal fuel ctx false 0 val with
      | .ok v => v | .error _ => val
    [.defnInfo { cv with type := ty' } jv hint]
  | .thmDecl cv val =>
    let ty' := match annotateFinal fuel ctx false 0 cv.type with
      | .ok t => t | .error _ => cv.type
    let jv := match annotateFinal fuel ctx false 0 val with
      | .ok v => v | .error _ => val
    [.thmInfo { cv with type := ty' } jv]
  | .opaqueDecl cv _ =>
    if keyIsCompilerTrustOpaqueFO cv.name then []
    else
      let ty' := match annotateFinal fuel ctx false 0 cv.type with
        | .ok t => t | .error _ => cv.type
      [.axiomInfo { cv with type := ty' }]
  | .indDecl block nP =>
    match basisPinHitFO block with
    | some kind => kind.declsA
    | none =>
      if indParamsOkFO nP block then
        match blockParts?FO nP block with
        | some p =>
          match checkBlockFast env block p ctx.natOps with
          | .ok env' =>
            let k := env'.consts.length - env.consts.length
            (env'.consts.take k).reverse
          | .error _ => []
        | none => []
      else []

/-- Run `IxCK` circuit core (`checkDeclTrieFinal` step-by-step + `checkDeclsTrieFinal`). -/
def runCircuit (ev : Evidences .source) (ds : Array (Declaration .source)) : CheckRes := Id.run do
  let mut ctx : FinalEnv .source := mkFinalEnvAt0 KeyTrie.empty
  let mut limit : Nat := 0
  let mut env : Env .source := Env.empty
  let mut idx : Nat := 0
  for d in ds do
    let plannedNew := planOneCircuit checkFuel ctx env d
    let trie' := insertPlannedSafe ctx.trie limit plannedNew
    let ctxStep : FinalEnv .source := { ctx with trie := trie' }
    match checkDeclTrieFinal checkFuel false ev (ctxStep, limit, env) d with
    | .error () =>
      return { status := "REJECT", detail := "checkDeclTrieFinal returned error", pos := some idx }
    | .ok (ctx', limit', env') =>
      ctx := ctx'
      limit := limit'
      env := env'
    idx := idx + 1
  match checkDeclsTrieFinal checkFuel false ev env.consts.reverse ds.toList with
  | .ok _ => return { status := "ACCEPT" }
  | .error () => return { status := "REJECT", detail := "whole-stream checkDeclsTrieFinal mismatch" }

/-- Run `IxCK` certified pure-`Array` hash-consed sequential checker
(`Ix.Kernel.checkDeclsNativeSeq`). -/
def runNativeSeq (ev : Evidences .source) (ds : Array (Declaration .source)) : CheckRes :=
  match checkDeclsNativeSeq checkFuel false ev ds.toList with
  | .ok _ => { status := "ACCEPT" }
  | .error () => { status := "REJECT", detail := "checkDeclsNativeSeq returned error" }

/-! ## 5. Enforcing / Report-Only Battery Driver -/

/-- Exact audited ZFC-sound Lean `v4.34.1` accept-supersets allowed under `--enforcing`
(each mapped to its documented `docs/claims.md` IX-46 category; zero wildcards).
Any in-scope over-accept outside this exact list causes `--enforcing` to exit `1`. -/
def namedSupersets : Array (String × String) := #[
  -- S5: stream recursor type & rule RHSs compared by `isDefEq` rather than structural replay
  ("corner_rec_body_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("corner_rec_call_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("corner_rec_dom_recursor.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("corner_rec_redex_nonindex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("corner_rec_wtype_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("corner_tshadow_aux_nonfield_bad.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("mutual_rec_motive_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("stored_rule_dom_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  ("stored_type_dom_redex.ndjson", "IX-46 S5: isDefEq recursor replay"),
  -- S7: budgeted Géran complete level comparison
  ("level_complete_equiv.ndjson", "IX-46 S7: Géran complete level check"),
  ("level_complete_leq.ndjson", "IX-46 S7: Géran complete level check"),
  -- IX-46: non-committing Bool proof-irrelevance fall-through
  ("irrel_commit.ndjson", "IX-46: proof-irrel Bool fall-through"),
  -- IX-46: independent basis-pin levelParams canonicalization & unreserved non-basis rec name
  ("basis_eq_rec_swapped_names_bad.ndjson", "IX-46: basis-pin independent levelParams"),
  ("basis_eq_refl_other_name_bad.ndjson", "IX-46: basis-pin independent levelParams"),
  ("corner_rec_hoolahoop.ndjson", "IX-46: unreserved non-basis recursor name"),
  -- NDJSON-only redundant metadata fields absent from Ixon wire format (also ignored by lean4checker)
  ("ind_ctor_cidx_bad.ndjson", "NDJSON-only: unread ctor.cidx field"),
  ("ind_ctor_induct_bad.ndjson", "NDJSON-only: unread ctor.induct field"),
  ("ind_type_all_bad.ndjson", "NDJSON-only: unread type.all field"),
  -- IX-46: annotate pass zeta-inlines `let` binders in constructor telescopes (defeq, ZFC-sound)
  ("let_ctor_spine_bad.ndjson", "IX-46: annotate zeta-inlines let in ctor telescope")
]

#guard (namedSupersets.foldl (fun (s : Std.HashSet String) p => s.insert p.1) {}).size == namedSupersets.size

private def namedSupersetMap : Std.HashMap String String :=
  namedSupersets.foldl (fun m (k, v) => m.insert k v) {}

private def printManifestSummary : IO Unit := do
  let mut byScope : Std.HashMap String Nat := {}
  let mut inAccept := 0
  let mut inReject := 0
  let mut inTimeout := 0
  for f in pinnedFixtures do
    let k := toString f.scope
    byScope := byScope.insert k (byScope.getD k 0 + 1)
    if f.scope == .inScope then
      match f.leanV4341 with
      | .accept => inAccept := inAccept + 1
      | .reject => inReject := inReject + 1
      | .timeout => inTimeout := inTimeout + 1
      | .parseErr => pure ()
  IO.println s!"ConLecheBattery pinned manifest: {pinnedFixtures.size} plain .ndjson fixtures (Lean v4.34.1 verdicts)"
  IO.println s!"  in-scope ({inAccept + inReject + inTimeout}): ACCEPT={inAccept}, REJECT={inReject}, TIMEOUT={inTimeout}"
  IO.println s!"  named ZFC-sound IX-46 supersets allowlisted under --enforcing: {namedSupersets.size}"
  for (k, v) in byScope.toList.mergeSort (fun a b => a.1 < b.1) do
    IO.println s!"  {k}: {v}"

private def runBattery (corpusDir : System.FilePath) (pins? : Option System.FilePath)
    (checker : String) (filter? : Option String) (limit? : Option Nat)
    (enforcing : Bool) (strictNoSupersets : Bool) (skipSlow : Bool)
    (verbose : Bool := false) : IO UInt32 := do
  let pre ← IO.ofExcept (Ix.Kernel.Reader.builtinPrelude (md := .source))
  let ev ← loadPinEvidence pins?
  let mut selected := pinnedFixtures
  if let some flt := filter? then
    selected := selected.filter fun f => (f.name.splitOn flt).length > 1
  if let some lim := limit? then
    selected := selected.extract 0 (min lim selected.size)
  -- Known pathological / non-terminating / 2^60-DAG fixtures in single-process runs
  -- (skip unless `--include-slow` or `--filter` is supplied).
  let slowHost : Std.HashSet String :=
    ([-- Hash-collision & Coquand-paradox non-terminating majors (4 also timeout in Lean v4.34.1)
      "lit_hash_low_bits.ndjson", "whnf_core_loop.ndjson", "whnf_delta_loop.ndjson",
      "eta_struct_major_no_whnf.ndjson", "eta_struct_major_and_no_whnf.ndjson",
      "omega_kloop.ndjson", "omega_demo2.ndjson",
      -- Unary 999,999 `Nat.ble` peeling without `eagerReduce` (post-0.5 perf item)
      "eager_memo_shared.ndjson", "eager_open_nat.ndjson",
      -- Unmemoized `Expr` walk in uniform inductive installer on 2^60-node DAG towers / large mutual blocks
      "mutual_rec_elim_levels.ndjson", "mutual_rec_motive_redex.ndjson",
      "tower_mutual.ndjson", "tower_proj.ndjson", "tower_recfield.ndjson",
      "tower_struct.ndjson", "tower_usedlater.ndjson"]).foldl (·.insert ·) {}
  let slowCachedFinal : Std.HashSet String :=
    ([-- Same non-terminating / unary 999,999 `Nat.ble` fixtures as `slowHost`
      "lit_hash_low_bits.ndjson", "whnf_core_loop.ndjson", "whnf_delta_loop.ndjson",
      "eta_struct_major_no_whnf.ndjson", "eta_struct_major_and_no_whnf.ndjson",
      "omega_kloop.ndjson", "omega_demo2.ndjson",
      "eager_memo_shared.ndjson", "eager_open_nat.ndjson",
      -- Unmemoized `Expr` walk / wide projections in uniform inductive installer
      "mutual_rec_elim_levels.ndjson", "mutual_rec_motive_redex.ndjson",
      "proj_share.ndjson", "prop_struct_proj_wide.ndjson",
      "tower_axiom_nonstd.ndjson", "tower_axiom_pin.ndjson",
      "tower_beqpair.ndjson", "tower_mutual.ndjson",
      "tower_proj.ndjson", "tower_recfield.ndjson",
      "tower_struct.ndjson", "tower_thm.ndjson",
      "tower_usedlater.ndjson"]).foldl (·.insert ·) {}
  let slowCircuit : Std.HashSet String :=
    (["proj_share.ndjson", "tower_thm.ndjson", "tower_struct.ndjson", "tower_proj.ndjson",
      "tower_axiom_pin.ndjson", "tower_axiom_nonstd.ndjson", "tower_usedlater.ndjson",
      "tower_recfield.ndjson", "tower_beqpair.ndjson", "tower_mutual.ndjson",
      "tower_nested.ndjson", "tower_prelude.ndjson", "tower_axiom.ndjson",
      "dag_tower.ndjson", "dag_tower_unfold.ndjson", "dag_beta_tower.ndjson",
      "budget_model.ndjson", "letfold_let.ndjson", "letfold_pair_let.ndjson",
      "letfold_inline.ndjson", "natop_perturbed_used_later.ndjson",
      "natop_perturbed_later_reject.ndjson", "defeq_binding_pi.ndjson",
      "defeq_binding_lam.ndjson", "nat_land_ok.ndjson", "nat_land_perturbed.ndjson",
      "nat_lor_ok.ndjson", "nat_lor_perturbed.ndjson", "nat_xor_ok.ndjson",
      "nat_xor_perturbed.ndjson", "nat_land_cone.ndjson",
      "mutual_rec_elim_levels.ndjson", "mutual_rec_motive_redex.ndjson",
      "proj_stuck_struct.ndjson", "prop_struct_proj_wide.ndjson",
      "proj_cheap_struct.ndjson", "nat_shift_exp_32bit.ndjson",
      "nat_shift_over_max_size.ndjson", "whnf_delta_loop.ndjson",
      "whnf_core_loop.ndjson", "corner_rule_selfref_reduce.ndjson",
      "omega_kloop.ndjson", "omega_demo2.ndjson", "k_rescue_stuck.ndjson",
      "strict_succ_counter.ndjson", "lit_hash_low_bits.ndjson",
      "eta_struct_major_no_whnf.ndjson", "eta_struct_major_and_no_whnf.ndjson",
      "budget_block.ndjson", "presieve_ofarrows_cone.ndjson",
      "natmul_deep_major.ndjson"]).foldl (·.insert ·) {}

  let runH := checker == "host" || checker == "both" || checker == "all"
  let runC := checker == "circuit" || checker == "corefinal" || checker == "both" || checker == "all"
  let runS := checker == "native" || checker == "cachedfinal" || checker == "all"

  let mut missing := 0
  let mut hCounts : Std.HashMap String Nat := {}
  let mut cCounts : Std.HashMap String Nat := {}
  let mut sCounts : Std.HashMap String Nat := {}
  let mut allowedHost : Array (FixtureSpec × String) := #[]
  let mut unexpectedHost : Array (FixtureSpec × String) := #[]
  let mut allowedCF : Array (FixtureSpec × String) := #[]
  let mut unexpectedCF : Array (FixtureSpec × String) := #[]
  let mut allowedSeq : Array (FixtureSpec × String) := #[]
  let mut unexpectedSeq : Array (FixtureSpec × String) := #[]
  let mut compGapHost : Array (FixtureSpec × String) := #[]
  let mut hostVsCfDiff : Array (String × String × String) := #[]
  let mut hostVsSeqDiff : Array (String × String × String) := #[]
  let bump (m : Std.HashMap String Nat) (k : String) : Std.HashMap String Nat :=
    m.insert k (m.getD k 0 + 1)

  for f in selected do
    let path := corpusDir / f.name
    unless ← path.pathExists do
      missing := missing + 1
      continue
    if verbose then
      let stderr ← IO.getStderr
      stderr.putStrLn s!"[run] {f.name}"
      stderr.flush
    let outcome ← parseFixture pre path
    let (hSt, cSt, sSt, detail) : String × String × String × String := match outcome with
      | .parseErr msg _ => ("PARSE_ERR", "PARSE_ERR", "PARSE_ERR", msg)
      | .unsupported what _ => ("UNSUPPORTED", "UNSUPPORTED", "UNSUPPORTED", what)
      | .lowerReject msg _ => ("LOWER_REJECT", "LOWER_REJECT", "LOWER_REJECT", msg)
      | .lowerDecline msg _ => ("LOWER_DECLINE", "LOWER_DECLINE", "LOWER_DECLINE", msg)
      | .ok prepared _ _ =>
        let hr :=
          if !runH then { status := "SKIP" }
          else if skipSlow && filter?.isNone && slowHost.contains f.name then
            { status := "SKIP_SLOW" }
          else runHost ev prepared
        let cr :=
          if !runC then { status := "SKIP" }
          else if skipSlow && filter?.isNone && slowCircuit.contains f.name then
            { status := "SKIP_DAG_SLOW" }
          else runCircuit ev prepared
        let sr :=
          if !runS then { status := "SKIP" }
          else if skipSlow && filter?.isNone && slowCachedFinal.contains f.name then
            { status := "SKIP_SLOW" }
          else runNativeSeq ev prepared
        (hr.status, cr.status, sr.status, hr.detail)
    let supersetReason? := namedSupersetMap.get? f.name
    if runH then
      hCounts := bump hCounts s!"{f.scope}|{f.leanV4341}|{hSt}"
      if f.scope == .inScope && f.leanV4341 == .reject && hSt == "ACCEPT" then
        match supersetReason? with
        | some why => allowedHost := allowedHost.push (f, why)
        | none => unexpectedHost := unexpectedHost.push (f, detail)
      if f.scope == .inScope && f.leanV4341 == .accept && hSt != "ACCEPT" then
        compGapHost := compGapHost.push (f, hSt)
    if runC then
      cCounts := bump cCounts s!"{f.scope}|{f.leanV4341}|{cSt}"
      if f.scope == .inScope && f.leanV4341 == .reject && cSt == "ACCEPT" then
        match supersetReason? with
        | some why => allowedCF := allowedCF.push (f, why)
        | none => unexpectedCF := unexpectedCF.push (f, detail)
    if runS then
      sCounts := bump sCounts s!"{f.scope}|{f.leanV4341}|{sSt}"
      if f.scope == .inScope && f.leanV4341 == .reject && sSt == "ACCEPT" then
        match supersetReason? with
        | some why => allowedSeq := allowedSeq.push (f, why)
        | none => unexpectedSeq := unexpectedSeq.push (f, detail)
    if runH && runC && hSt != "SKIP_SLOW" && cSt != "SKIP_DAG_SLOW" && hSt != cSt then
      hostVsCfDiff := hostVsCfDiff.push (f.name, hSt, cSt)
    if runH && runS && hSt != "SKIP_SLOW" && sSt != "SKIP_SLOW" && hSt != sSt then
      hostVsSeqDiff := hostVsSeqDiff.push (f.name, hSt, sSt)

  let modeLabel :=
    if !enforcing then "REPORT-ONLY"
    else if strictNoSupersets then "ENFORCING (STRICT NO SUPERSETS)"
    else "ENFORCING (NAMED IX-46 SUPERSETS ONLY)"
  IO.println s!"=== ConLecheBattery Report ({modeLabel}) ==="
  IO.println s!"Selected: {selected.size} / {pinnedFixtures.size} fixtures (missing files: {missing})"
  if runH then
    IO.println "\n--- Host (`Ix.Kernel.Cached.checkDecls .verified`) Matrix ---"
    for (k, v) in hCounts.toList.mergeSort (fun a b => a.1 < b.1) do
      IO.println s!"  {k}: {v}"
    IO.println s!"\n--- In-Scope Allowed Named Supersets (Host): {allowedHost.size} ---"
    for (f, why) in allowedHost do
      IO.println s!"  NAMED_SUPERSET  {f.name}  [{why}]"
    IO.println s!"\n--- In-Scope UNEXPECTED Over-Accepts (Host): {unexpectedHost.size} ---"
    for (f, _) in unexpectedHost do
      IO.println s!"  UNEXPECTED_OVER_ACCEPT  {f.name}  (upstream_exp={f.upstreamExp})"
    IO.println s!"\n--- In-Scope Completeness Gaps vs Lean v4.34.1 (Host): {compGapHost.size} ---"
    let mut gapByStatus : Std.HashMap String Nat := {}
    for (_, st) in compGapHost do gapByStatus := bump gapByStatus st
    for (k, v) in gapByStatus.toList.mergeSort (fun a b => a.1 < b.1) do
      IO.println s!"  {k}: {v}"
  if runC then
    IO.println "\n--- Circuit (`checkDeclTrieFinal` + `checkDeclsTrieFinal`) Matrix ---"
    for (k, v) in cCounts.toList.mergeSort (fun a b => a.1 < b.1) do
      IO.println s!"  {k}: {v}"
    IO.println s!"\n--- In-Scope Allowed Named Supersets (Circuit): {allowedCF.size} ---"
    for (f, why) in allowedCF do
      IO.println s!"  NAMED_SUPERSET  {f.name}  [{why}]"
    IO.println s!"\n--- In-Scope UNEXPECTED Over-Accepts (Circuit): {unexpectedCF.size} ---"
    for (f, _) in unexpectedCF do
      IO.println s!"  UNEXPECTED_OVER_ACCEPT  {f.name}  (upstream_exp={f.upstreamExp})"
  if runS then
    IO.println "\n--- NativeSeq (`checkDeclsNativeSeq`) Matrix ---"
    for (k, v) in sCounts.toList.mergeSort (fun a b => a.1 < b.1) do
      IO.println s!"  {k}: {v}"
    IO.println s!"\n--- In-Scope Allowed Named Supersets (NativeSeq): {allowedSeq.size} ---"
    for (f, why) in allowedSeq do
      IO.println s!"  NAMED_SUPERSET  {f.name}  [{why}]"
    IO.println s!"\n--- In-Scope UNEXPECTED Over-Accepts (NativeSeq): {unexpectedSeq.size} ---"
    for (f, _) in unexpectedSeq do
      IO.println s!"  UNEXPECTED_OVER_ACCEPT  {f.name}  (upstream_exp={f.upstreamExp})"
  if runH && runC then
    IO.println s!"\n--- Host vs Circuit Disagreements (non-skipped): {hostVsCfDiff.size} ---"
    for (n, h, c) in hostVsCfDiff do
      IO.println s!"  DIFF  {n}: host={h} circuit={c}"
  if runH && runS then
    IO.println s!"\n--- Host vs NativeSeq Disagreements (non-skipped): {hostVsSeqDiff.size} ---"
    for (n, h, s) in hostVsSeqDiff do
      IO.println s!"  DIFF  {n}: host={h} native={s}"

  let hasUnexpected := !unexpectedHost.isEmpty || !unexpectedCF.isEmpty || !unexpectedSeq.isEmpty
  let hasAnySuperset := !allowedHost.isEmpty || !allowedCF.isEmpty || !allowedSeq.isEmpty
  if enforcing && (missing > 0 || hasUnexpected || (strictNoSupersets && hasAnySuperset)) then
    IO.eprintln s!"ConLecheBattery ENFORCING FAILED: missing={missing}, unexpectedHost={unexpectedHost.size}, unexpectedCircuit={unexpectedCF.size}, unexpectedNative={unexpectedSeq.size}"
    return 1
  return 0

private def usage : String :=
  "usage: ConLecheBattery [--summary] [--corpus-dir <dir>] [--pins <pin.json>] \
   [--checker host|circuit|native|both|all] [--filter <substr>] [--limit <n>] \
   [--include-slow|--include-slow-cf] [--verbose] [--enforcing] [--strict-no-supersets]"

end Tests.Conformance.ConLecheBattery

def main (args : List String) : IO UInt32 := do
  let rec parse (summary : Bool) (corpus? : Option System.FilePath) (pins? : Option System.FilePath)
      (checker : String) (filter? : Option String) (limit? : Option Nat)
      (enforcing : Bool) (strictNoSupersets : Bool) (skipSlow : Bool) (verbose : Bool) : List String →
      Except String (Bool × Option System.FilePath × Option System.FilePath × String ×
        Option String × Option Nat × Bool × Bool × Bool × Bool)
    | [] => .ok (summary, corpus?, pins?, checker, filter?, limit?, enforcing, strictNoSupersets, skipSlow, verbose)
    | "--summary" :: rest => parse true corpus? pins? checker filter? limit? enforcing strictNoSupersets skipSlow verbose rest
    | "--corpus-dir" :: d :: rest => parse summary (some ⟨d⟩) pins? checker filter? limit? enforcing strictNoSupersets skipSlow verbose rest
    | "--pins" :: p :: rest => parse summary corpus? (some ⟨p⟩) checker filter? limit? enforcing strictNoSupersets skipSlow verbose rest
    | "--checker" :: c :: rest => parse summary corpus? pins? c filter? limit? enforcing strictNoSupersets skipSlow verbose rest
    | "--filter" :: f :: rest => parse summary corpus? pins? checker (some f) limit? enforcing strictNoSupersets skipSlow verbose rest
    | "--limit" :: n :: rest =>
      match n.toNat? with
      | some k => parse summary corpus? pins? checker filter? (some k) enforcing strictNoSupersets skipSlow verbose rest
      | none => .error s!"bad --limit: {n}"
    | "--enforcing" :: rest => parse summary corpus? pins? checker filter? limit? true strictNoSupersets skipSlow verbose rest
    | "--strict-no-supersets" :: rest => parse summary corpus? pins? checker filter? limit? enforcing true skipSlow verbose rest
    | "--include-slow" :: rest | "--include-slow-cf" :: rest =>
      parse summary corpus? pins? checker filter? limit? enforcing strictNoSupersets false verbose rest
    | "--verbose" :: rest => parse summary corpus? pins? checker filter? limit? enforcing strictNoSupersets skipSlow true rest
    | "--help" :: _ | "-h" :: _ => .error Tests.Conformance.ConLecheBattery.usage
    | other :: _ => .error s!"unknown argument: {other}\n{Tests.Conformance.ConLecheBattery.usage}"
  match parse false none none "both" none none false false true false args with
  | .error msg =>
    IO.eprintln msg
    return 2
  | .ok (true, _, _, _, _, _, _, _, _, _) =>
    Tests.Conformance.ConLecheBattery.printManifestSummary
    return 0
  | .ok (false, corpusArg?, pinsArg?, checker, filter?, limit?, enforcing, strictNoSupersets, skipSlow, verbose) =>
    let corpus? ← match corpusArg? with
      | some p => pure (some p)
      | none => pure ((← IO.getEnv "CON_LECHE_E2E_DIR").map System.FilePath.mk)
    let pins? ← match pinsArg? with
      | some p => pure (some p)
      | none => pure ((← IO.getEnv "CON_LECHE_PINS_JSON").map System.FilePath.mk)
    match corpus? with
    | none =>
      Tests.Conformance.ConLecheBattery.printManifestSummary
      IO.println "\nPass --corpus-dir <path/to/con-leche/tests/e2e> (or set CON_LECHE_E2E_DIR) to run live checks."
      return 0
    | some dir =>
      Tests.Conformance.ConLecheBattery.runBattery dir pins? checker filter? limit? enforcing strictNoSupersets skipSlow verbose
