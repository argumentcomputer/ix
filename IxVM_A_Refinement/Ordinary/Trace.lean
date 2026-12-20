import IxVM_A.Obs.KernelModeled
import IxCK.Kernel.Audit.Axioms

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue)
open Aiur.Generic Aiur.Generic.SourceSemantics
open IxVM.Refinement.Obs

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 100000

abbrev SV := SourceValue F
abbrev Observed (name : String) (args : List SV) (h : Heap F) (v : SV) (m : Heap F) : Prop :=
  ∃ cs, ObsFn W name args h v m cs

/-- An observed call whose call entry and all child calls lie in `calls`. -/
abbrev ObservedIn (calls : List (Call F)) (name : String) (args : List SV)
    (h : Heap F) (v : SV) (m : Heap F) : Prop :=
  ∃ cs, ObsFn W name args h v m cs ∧
    ({ name := name, args := args, heap := h } : Call F) ∈ calls ∧
    ∀ cl ∈ cs, cl ∈ calls

theorem ObservedIn.toObserved {calls : List (Call F)} {name : String} {args : List SV}
    {h m : Heap F} {v : SV} (hobs : ObservedIn calls name args h v m) :
    Observed name args h v m := by
  obtain ⟨cs, ev, _, _⟩ := hobs
  exact ⟨cs, ev⟩

theorem ObservedIn.heap_extends {calls : List (Call F)} {name : String} {args : List SV}
    {h m : Heap F} {v : SV} (hobs : ObservedIn calls name args h v m) :
    Heap.Extends h m := by
  obtain ⟨_, ev, _, _⟩ := hobs
  exact ev.heap_extends

theorem ObservedIn.mono {calls₁ calls₂ : List (Call F)} {name : String} {args : List SV}
    {h m : Heap F} {v : SV} (hsub : ∀ cl ∈ calls₁, cl ∈ calls₂)
    (hobs : ObservedIn calls₁ name args h v m) :
    ObservedIn calls₂ name args h v m := by
  obtain ⟨cs, ev, hmem, hcs⟩ := hobs
  exact ⟨cs, ev, hsub _ hmem, fun cl hcl => hsub _ (hcs cl hcl)⟩

/-- An ordinary header fixes the owner, carrier block and slot together.
The same physical recursor is required to be safe and have K clear. -/
def Header (rc block locator originals family addr count np bnl off k ci : SV) (h : Heap F) : Prop :=
  ∃ nl ty ni minors rules owner parent h₁ h₂ h₃,
    ci = .construct "KernelTypes::KConstantInfo" "Rec"
      [nl, ty, np, ni, count, minors, rules, .field 0, .field 0, owner, k] ∧
    Aiur.evalBinOp .add bnl off = .ok nl ∧
    Observed "Bytes::address_eq" [locator, owner] h (.field 1) h₁ ∧
    Observed "KernelModeled::rec_family_block" [addr] h₁ parent h₂ ∧
    Observed "Bytes::address_eq" [parent, block] h₂ (.field 1) h₃ ∧
    (∃ pre r m, Observed "KernelModeled::check_carriers" [ty, np, originals] pre r m) ∧
    (∃ pre m, Observed "KernelModeled::expr_mentions_addrs" [ty, family] pre (.field 0) m) ∧
    (∃ pre ctx r m, Observed "KernelInfer::k_ensure_sort" [rc, ty, ctx] pre r m)

theorem header {rc block locator originals family addr count np bnl off k ci result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn W "KernelModeled::check_generated_header"
      [rc, block, locator, originals, family, addr, count, np, bnl, off, k, ci] h result h' cs) :
    Header rc block locator originals family addr count np bnl off k ci h := by
  match «KernelModeled::check_generated_header».obs seen with
  | .run (hv_zoyjsilb := shape) (ev_fwmeaddx := owner) (heq_hbmgenvh := ownerOK)
      (heq_gmgreums := slot) (ev_szazyqwh := fromAddr) (ev_tafvrboq := target)
      (heq_nesbcyjn := targetOK) (heq_fswrkfmv := safe) (heq_zrbpzpgf := noK)
      (op_agbueijd := add) (heq_mhdiobfy := levels) (heq_zznrrnfa := params)
      (heq_japapzov := motives) (ev_fsttmrab := carriers) (ev_nczzuuzf := avoids)
      (heq_pbkckosz := cleared) (ev_owbkwxny := typed) .. =>
    rw [← slot, safe, noK, params, motives] at shape
    rw [ownerOK] at owner
    rw [targetOK] at target
    rw [cleared] at avoids
    rw [← levels] at add
    exact ⟨_, _, _, _, _, _, _, _, _, _, shape, add, ⟨_, owner⟩, ⟨_, fromAddr⟩, ⟨_, target⟩,
      ⟨_, _, _, _, carriers⟩, ⟨_, _, _, avoids⟩, ⟨_, _, _, _, _, typed⟩⟩

/-- Every slot uses the same constructor-derived order and peer addresses.
The major and canonical rule checks consume exactly the class at that slot. -/
inductive Slots (rc block locator originals flat own family count np bnl off : SV) :
    SV → SV → SV → Heap F → Heap F → Prop where
  | done {todo form k h}
      (nil : loadValue h todo = .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Nil" []))
      (complete : k = count) : Slots rc block locator originals flat own family count np bnl off
        todo k form h h
  | next {todo k form h h' addr tail ptr ci nl ty params ni motives minors rules kbit uns owner slot
          h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ r₁ r₂ expected aux args levels target pnl pty pnp pni nc puns
          pblk pidx elim lvls out succ}
      (cons : loadValue h todo =
        .ok (.construct Names.«Lists::Node<&[Field; 32]>» "Cons" [addr, tail]))
      (load : Observed "Ingress::get_ci" [addr] h ptr h₁)
      (held : loadValue h₁ ptr = .ok ci)
      (info : ci = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl, ty, params, ni, motives, minors, rules, kbit, uns, owner, slot])
      (guard : Header rc block locator originals family addr count np bnl off k ci h₁)
      (check : Observed "KernelModeled::check_generated_header"
        [rc, block, locator, originals, family, addr, count, np, bnl, off, k, ci] h₁ r₁ h₂)
      (selected : Observed
        Names.«Lists::lookup<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
        [flat, k] h₂ (.tuple [expected, aux, args, levels]) h₃)
      (major : Observed "KernelModeled::check_generated_major"
        [ty, np, motives, minors, ni, expected, aux, args, levels] h₃ r₂ h₄)
      (parent : Observed "Ingress::get_ci" [expected] h₄ target h₅)
      (ind : loadValue h₅ target = .ok (.construct "KernelTypes::KConstantInfo" "Induct"
        [pnl, pty, pnp, pni, nc, puns, pblk, pidx]))
      (build : Observed "KernelCheck::build_rec_lvls_list" [nl, .field 0] h₆ lvls h₇)
      (canonical : Observed "KernelCheck::canonical_rules_at_pos"
        [rc, flat, k, nc, pblk, pidx, np, motives, minors, lvls, family, own, rules,
          ty, pty, pnl, pni, elim, off, form] h₇ out h₈)
      (increment : Aiur.evalBinOp .add k (.field 1) = .ok succ)
      (later : Slots rc block locator originals flat own family count np bnl off tail succ out h₈ h') :
      Slots rc block locator originals flat own family count np bnl off todo k form h h'

theorem slots {rc block locator originals flat own family todo count np bnl off k form result : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (seen : ObsFn W "KernelModeled::check_generated_recs"
      [rc, block, locator, originals, flat, own, family, todo, count, np, bnl, off, k, form]
      h result h' cs) :
    Slots rc block locator originals flat own family count np bnl off todo k form h h' := by
  match «KernelModeled::check_generated_recs».obs seen with
  | .Nil (ld_bolbylmd := nil) (heq_jgemhqwu := complete) (he_gcukvwpy := final) .. =>
    rw [final]
    exact .done nil complete
  | .Cons (ld_bolbylmd := cons) (ev_gvplgghb := load) (ld_wlteqzwl := held)
      (ev_bkzerpmv := check) (ev_nmmhlzok := selected) (ev_rzeezxjh := major)
      (ev_fcjknpdw := parent) (ld_chfoqvnw := ind) (ev_ioyfqqok := build)
      (ev_gkizwbda := canonical) (op_oytmuboa := increment) (ev_edzjiadz := later)
      (hc_gtnunfxa := children) .. =>
    exact .next cons ⟨_, load⟩ held rfl (header check) ⟨_, check⟩ ⟨_, selected⟩ ⟨_, major⟩
      ⟨_, parent⟩ ind ⟨_, build⟩ ⟨_, canonical⟩ increment (slots later)
termination_by cs.length
decreasing_by rw [children]; simp; omega

private theorem family_loaded {a v : SV} {h h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::family_recs" [a] h v h' cs) :
    ∃ record m, Observed "Ingress::load_verified_constant" [a] h record m := by
  match «KernelModeled::family_recs».obs run with
  | .Muts (ev14 := read) .. | .Recr (ev14 := read) .. => exact ⟨_, _, _, read⟩

private theorem reconstructed {block candidate off generated : SV} {h h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::check_nested_aux" [block, candidate, off] h generated h' cs) :
    ∃ m, Observed "KernelModeled::reconstruct_flat" [block, off] h generated m := by
  match «KernelModeled::check_nested_aux».obs run with
  | .run (ev_qdpidlal := gen) (he_kcelgdaj := result) .. =>
    rw [result]
    exact ⟨_, _, gen⟩

/-- The family is loaded by its ordinary address. Its members are checked
against one list reconstructed from the primary block and elimination
offset. The same peer list is used for every generated rule. -/
def CheckedFamily (rc block locator : SV) (h h' : Heap F) : Prop :=
  ∃ clean ordered members sharing refs univs annotations np originals off bnl first recs candidate
      generated count own recRecord h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅ h₁₆
      h₁₇ h₁₈ h₁₉ h₂₀ params blockLevel classes aux refsOk,
    Observed "KernelRoles::role_ctx_without_axioms" [rc] h clean h₁ ∧
    Observed "KernelRoles::assert_in_order" [clean, locator] h₁ ordered h₂ ∧
    Observed "Ingress::load_verified_constant" [block] h₂
      (.construct "Ixon::Constant" "Mk"
       [.construct "Ixon::ConstantInfo" "Muts" [members], sharing, refs, univs, annotations]) h₃ ∧
    Observed "KernelModeled::block_nparams" [members] h₄ np h₅ ∧
    Observed "Ingress::build_recur_addrs" [members, block] h₅ originals h₆ ∧
    Observed "KernelModeled::block_elim" [clean, originals] h₇ (.tuple [bnl, off]) h₈ ∧
    Observed "KernelModeled::check_originals" [clean, block, originals, np, bnl, .field 0] h₈ first h₉ ∧
    Observed "Ingress::load_verified_constant" [locator] h₉ recRecord h₁₀ ∧
    Observed "KernelModeled::family_recs" [locator] h₉ recs h₁₁ ∧
    Observed "KernelCheck::build_flat_block" [locator, block, off] h₁₁ candidate h₁₂ ∧
    Observed "KernelModeled::reconstruct_flat" [block, off] h₁₂ generated h₁₃ ∧
    Observed "KernelModeled::check_nested_aux" [block, candidate, off] h₁₂ generated h₁₄ ∧
    Observed Names.«Lists::length<(&[Field; 32], Field, &Lists::Node<&KernelTypes::KExprNode>, &Lists::Node<&KernelTypes::KLevelNode>)>»
      [generated] h₁₄ count h₁₅ ∧
    Observed "UInt32::less_than_fields" [.field 1, count] h₁₅ (.field 1) h₁₆ ∧
    (∃ after, Observed Names.«Lists::length<&[Field; 32]>» [recs] h₁₆ count after) ∧
    Observed "KernelModeled::check_auxiliary_classes" [clean, block, params, blockLevel, classes] h₁₇ aux h₁₈ ∧
    Observed "KernelModeled::check_family_refs" [clean, block, locator] h₁₈ refsOk h₁₉ ∧
    Observed "KernelCheck::build_flat_own_params" [generated] h₁₉ own h₂₀ ∧
    Slots clean block locator originals generated own recs count np bnl off recs
      (.field 0) (.field 0) h₂₀ h'

theorem family {rc block locator result : SV} {h h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::check_family" [rc, block, locator] h result h' cs) :
    CheckedFamily rc block locator h h' := by
  match «KernelModeled::check_family».obs run with
  | .run (ev_spdgszmw := clean) (ev_yqjbwijz := order) (ev_tffdhkaf := load)
      (ev664 := np) (ev_fhwfbkbu := originals) (ev_khhwlndz := elim)
      (ev_gewhgzoi := first) (ev_yqufphbw := recs) (ev_sxtmabtd := candidate)
      (ev_pwnldugi := check) (ev_wgrdxpxq := count) (ev_dowjzuoi := nontrivial)
      (heq_rkkyjofg := large) (ev_qpbvzkmv := length) (heq_nogwvvze := same)
      (ev_fjigjolm := aux) (ev_txlftlfq := refs) (ev_mijgdqjt := own) (ev_eyycsyxm := generate) .. =>
    obtain ⟨_, _, record⟩ := family_loaded recs
    obtain ⟨_, generator⟩ := reconstructed check
    rw [large] at nontrivial
    rw [same] at length
    refine ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, _, _, ⟨_, clean⟩, ⟨_, order⟩, ⟨_, load⟩, ⟨_, np⟩, ⟨_, originals⟩, ⟨_, elim⟩,
      ⟨_, first⟩, record, ⟨_, recs⟩, ⟨_, candidate⟩, generator, ⟨_, check⟩, ⟨_, count⟩,
      ⟨_, nontrivial⟩, ⟨_, _, length⟩, ⟨_, aux⟩, ⟨_, refs⟩, ⟨_, own⟩, slots generate⟩

theorem family_from_locator {rc block result : SV} {h h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "KernelModeled::check_modeled_block" [rc, block] h result h' cs) :
    ∃ locator m, Observed "KernelModeled::family_locator" [block] h locator m ∧
      CheckedFamily rc block locator m h' := by
  match «KernelModeled::check_modeled_block».obs run with
  | .run (ev_wnggyske := hint) (ev55 := check) .. =>
    exact ⟨_, _, ⟨_, hint⟩, family check⟩

/-- Includes direct recursor checks, where the record comes from the
projection rather than a reverse lookup. -/
theorem verified_family {digest result : SV} {h' : Heap F} {cs : List (Call F)}
    (run : ObsFn W "IxVM::verify_claim" [digest] [] result h' cs)
    {rc block locator : SV} {h : Heap F}
    (member : (⟨"KernelModeled::check_family", [rc, block, locator], h⟩ : Call F) ∈ cs) :
    ∃ after, CheckedFamily rc block locator h after := by
  obtain ⟨_, _, _, observed, -⟩ := run.call_observed member
  exact ⟨_, family observed⟩

end IxVM_A.Ordinary

#guard_kernel_axioms IxVM_A.Ordinary.verified_family [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.family_from_locator [propext, Classical.choice, Quot.sound]
