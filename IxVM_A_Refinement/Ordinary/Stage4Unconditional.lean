import IxVM_A_Refinement.Ordinary.OrdinaryStage4Final
import IxVM_A_Refinement.Ordinary.OrdinaryStageHooksClosed
import IxVM_A_Refinement.Assembly.NativeBlockFormer

/-! # Unconditional Stage 4 Closures (`Stage4Unconditional`)

Self-contained Stage 4 discharge theorems for ordinary modeled inductive blocks, parameterized over
an arbitrary `Core.ScopedCtx` satisfying the `Core.Ctx.stagedOver` keying contract (without
requiring `[cS₂.TableKeyed]`):

- **Section 0**: `stagedOver`-compatible `Core.Tm` rekeying, `consume_wrapper_one_lean_scoped`,
  `wrap_rel_any_mode_spec_scoped`, `projPerm_of_kexpr_struct_eq_s4u`, `get_ci_rprj_canon_tmExact_raw`,
  `scopedRecSlot_header_closure_scoped`, and `ordinaryStage4_slotHeader_scoped`.
- **Section 1**: Unconditional shared-trace recursor record-reading (`declaredBlock_reads_rec_uncond`)
  via `OrdinaryStage4Final.ordinaryStage4_hauxTargetAgree_shared`. -/

universe u

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 120000

namespace IxVM_A.Ordinary

open Aiur (Heap SourceValue loadValue evalBinOp)
open Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library Aiur.Library.List
open IxVM.Consistency
open IxVM.Refinement
open IxVM.Refinement.Core (W KExpr KKey KLevel addrTy addrListEnum kexprListEnum ixAddr ScopedCtx)
open IxVM.Refinement.KernelLevels (RepKLevel RepKLevelList)
open IxVM.Refinement.Core.Specs
open IxVM.Refinement.Typing
open IxVM.Refinement.Decl.Uniform
open Ix.Kernel Ix.Kernel.Rules Ix.Kernel.Semantics Ix.Kernel.Model
open Ix.Kernel.Inductives.Gate (CtorRecord)
open IxVM_A.Ordinary.Declared (Member Eliminator FieldRow)

/-! ## Section 0: `stagedOver`-Compatible Wrappers (No `[cS₂.TableKeyed]`) -/

/-- Projection structure reference indices occurring in an Ixon expression. -/
def prjIdxsS4U : Ixon.Expr → List Nat
  | .app f a => prjIdxsS4U f ++ prjIdxsS4U a
  | .lam t b | .all t b => prjIdxsS4U t ++ prjIdxsS4U b
  | .letE _ _ t v b => prjIdxsS4U t ++ prjIdxsS4U v ++ prjIdxsS4U b
  | .prj tIdx _ e => tIdx.toNat :: prjIdxsS4U e
  | _ => []

/-- `x` appears at a projection structure index of `e` or one of its shared subexpressions. -/
def PrjUsedS4U (refs : List _root_.Address) (sharing : List Ixon.Expr) (e : Ixon.Expr)
    (x : _root_.Address) : Prop :=
  ∃ i, (i ∈ prjIdxsS4U e ∨ ∃ s ∈ sharing, i ∈ prjIdxsS4U s) ∧ refs[i]? = some x

private theorem prjUsedS4U_lift {refs : List _root_.Address} {sharing : List Ixon.Expr}
    {e e' : Ixon.Expr} {x : _root_.Address}
    (hsub : ∀ i, i ∈ prjIdxsS4U e → i ∈ prjIdxsS4U e')
    (h : PrjUsedS4U refs sharing e x) : PrjUsedS4U refs sharing e' x := by
  obtain ⟨i, hi | hs, hr⟩ := h
  · exact ⟨i, Or.inl (hsub i hi), hr⟩
  · exact ⟨i, Or.inr hs, hr⟩

private theorem cell_args_s4u {h : Heap F} {addr : Nat} {e n n' : String}
    {xs ys : List SV}
    (c₁ : h[addr]? = some (.construct e n xs)) (c₂ : h[addr]? = some (.construct e n' ys)) :
    n = n' ∧ xs = ys := by
  have := Option.some.inj (c₁.symm.trans c₂)
  injection this with _ hn hx
  exact ⟨hn, hx⟩

/-- Every `Core.ProjIn` address of a raw converted Ixon expression is `PrjUsedS4U`. -/
theorem rawConvExpr_projIn_prjUsed {refs recurAddrs : List _root_.Address}
    {univs : List Ixon.Univ} {sharing : List Ixon.Expr}
    {blobs : List (_root_.Address × ByteArray)} {h : Heap F} {bound : Nat}
    {e : Ixon.Expr} {p : SV}
    (raw : Ingress.RawConvExpr refs recurAddrs univs sharing blobs h bound e p) :
    ∀ a : Bytes.Address, Core.ProjIn h p a → PrjUsedS4U refs sharing e (ixAddr a) := by
  induction raw with
  | var _ cell | sort _ _ _ cell | ref _ _ _ _ _ _ cell | recur _ _ _ _ _ _ cell
  | str _ _ _ _ _ cell | nat _ _ _ _ _ _ _ cell =>
    intro a hin
    cases hin with
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | app _ _ cell ihf iha =>
    intro a hin
    cases hin with
    | appFn c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with h1 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_left _ hi) (ihf a (h1 ▸ sub))
    | appArg c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with h2 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_right _ hi) (iha a (h2 ▸ sub))
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | lam _ _ _ cell iht ihb =>
    intro a hin
    cases hin with
    | lamTy c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with h1 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_left _ hi) (iht a (h1 ▸ sub))
    | lamBody c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with h2 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_right _ hi) (ihb a (h2 ▸ sub))
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | all _ _ _ cell iht ihb =>
    intro a hin
    cases hin with
    | forallTy c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with h1 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_left _ hi) (iht a (h1 ▸ sub))
    | forallBody c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with h2 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_right _ hi) (ihb a (h2 ▸ sub))
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | letE _ _ _ cell iht ihv ihb =>
    intro a hin
    cases hin with
    | letTy c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with h1 _
      exact prjUsedS4U_lift (fun i hi =>
        List.mem_append_left _ (List.mem_append_left _ hi)) (iht a (h1 ▸ sub))
    | letVal c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with h2 _
      exact prjUsedS4U_lift (fun i hi =>
        List.mem_append_left _ (List.mem_append_right _ hi)) (ihv a (h2 ▸ sub))
    | letBody c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with _ hrest'; injection hrest' with h3 _
      exact prjUsedS4U_lift (fun i hi => List.mem_append_right _ hi) (ihb a (h3 ▸ sub))
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | @prj _ _ tIdx _ _ _ _ _ _ _ _ href hd ra _ cell ih =>
    intro a hin
    cases hin with
    | head c' ra' =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with h1 _
      rw [← h1] at ra'
      have hda : _ = a := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra ra'
      refine ⟨tIdx.toNat, Or.inl (by simp [prjIdxsS4U]), ?_⟩
      rw [← hda, hd]; exact href
    | projArg c' sub =>
      obtain ⟨-, hargs⟩ := cell_args_s4u cell c'
      injection hargs with _ hrest; injection hrest with _ hrest'; injection hrest' with h3 _
      exact prjUsedS4U_lift (fun i hi => List.mem_cons_of_mem _ hi) (ih a (h3 ▸ sub))
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | share _ hsh _ ih =>
    intro a hin
    obtain ⟨i, hi | hs, hr⟩ := ih a hin
    · exact ⟨i, Or.inr ⟨_, List.mem_of_getElem? hsh, hi⟩, hr⟩
    · exact ⟨i, Or.inr hs, hr⟩

/-- Every `Core.Tm` under any `ScopedCtx` rekeys unconditionally to the table's keying
`Core.keyOf c.t`, since every `Const`/`Proj` cell in `Core.Tm` carries `Core.Resolved (c.κ a)`
(which implies `c.κ a = Core.keyOf c.t a`) and `Core.projPermitted_keyOf` holds everywhere. -/
theorem tm_to_tableKeyed_s4u {c : ScopedCtx} {d : Nat} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SV}
    (rep : Core.Tm c.κ d Γ h k E p) :
    Core.Tm (Core.keyOf c.t) d Γ h k E p := by
  induction rep with
  | bvarLocal cell hs hi => exact .bvarLocal cell hs hi
  | bvarFree cell hs hk hd => exact .bvarFree cell hs hk hd
  | sort cell rl hu => exact .sort cell rl hu
  | @const k addr ap lsp a ls us res cell ra rls hus =>
    have e : c.κ (ixAddr a) = Core.keyOf c.t (ixAddr a) := c.key_eq res.ne
    have : Core.Resolved (Core.keyOf c.t (ixAddr a)) := ⟨by rw [← e]; exact res.ne⟩
    rw [e]
    exact .const cell ra rls hus
  | app cell _ _ ihf iha => exact .app cell ihf iha
  | lam cell _ _ rl iht ihb => exact .lam cell iht ihb rl
  | forallE cell _ _ rl iht ihb => exact .forallE cell iht ihb rl
  | letE cell _ _ _ iht ihv ihb => exact .letE cell iht ihv ihb
  | litNat cell rl hc => exact .litNat cell rl hc
  | litStr cell rb hs => exact .litStr cell rb hs
  | @proj k addr ap ep a i E res _ cell ra _ ih =>
    have e : c.κ (ixAddr a) = Core.keyOf c.t (ixAddr a) := c.key_eq res.ne
    have : Core.Resolved (Core.keyOf c.t (ixAddr a)) := ⟨by rw [← e]; exact res.ne⟩
    have : Core.ProjPermitted (Core.keyOf c.t) (ixAddr a) := Core.projPermitted_keyOf c.t (ixAddr a)
    rw [e]
    exact .proj cell ra ih

/-- Every `ProjIn` address in a `Core.Tm κ` cell satisfies `Core.ProjPermitted κ`. -/
theorem projPermitted_of_tm_s4u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p : SV}
    (rep : Core.Tm κ d Γ h k E p) :
    ∀ a, Core.ProjIn h p a → Core.ProjPermitted κ (ixAddr a) := by
  induction rep with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | litNat cell _ _ | litStr cell _ _ =>
    intro a hin
    cases hin with
    | _ => rename_i c' _; exact absurd (cell_args_s4u cell c').1 (by decide)
  | app cell _ _ ihf iha =>
    intro a hin
    cases hin with
    | appFn c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ihf a (hargs.1 ▸ sub)
    | appArg c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact iha a (hargs.2.1 ▸ sub)
    | _ =>
      rename_i c' _
      exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.1 (by decide)
  | lam cell _ _ _ iht ihb =>
    intro a hin
    cases hin with
    | lamTy c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact iht a (hargs.1 ▸ sub)
    | lamBody c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ihb a (hargs.2.1 ▸ sub)
    | _ =>
      rename_i c' _
      exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.1 (by decide)
  | forallE cell _ _ _ iht ihb =>
    intro a hin
    cases hin with
    | forallTy c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact iht a (hargs.1 ▸ sub)
    | forallBody c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ihb a (hargs.2.1 ▸ sub)
    | _ =>
      rename_i c' _
      exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.1 (by decide)
  | letE cell _ _ _ iht ihv ihb =>
    intro a hin
    cases hin with
    | letTy c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact iht a (hargs.1 ▸ sub)
    | letVal c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ihv a (hargs.2.1 ▸ sub)
    | letBody c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ihb a (hargs.2.2.1 ▸ sub)
    | _ =>
      rename_i c' _
      exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.1 (by decide)
  | @proj k addr ap ep a₀ i E _ pm cell ra _ ih =>
    intro a hin
    cases hin with
    | head c' ra' =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      rw [← hargs.1] at ra'
      have haEq := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra ra'
      subst haEq
      exact pm
    | projArg c' sub =>
      have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.2
      simp only [List.cons.injEq] at hargs
      exact ih a (hargs.2.2.1 ▸ sub)
    | _ =>
      rename_i c' _
      exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell.symm.trans c'))).2.1 (by decide)

private theorem loadValue_ptr_inv_s4u {h : Heap F} {p v : SV}
    (hld : loadValue h p = .ok v) :
    ∃ t loc, p = .ptr t loc ∧ h[loc]? = some v := by
  cases p with
  | ptr t loc =>
    simp only [loadValue] at hld
    cases hg : h[loc]? with
    | none => simp [hg] at hld
    | some w =>
      simp only [hg] at hld
      by_cases hty : Aiur.Value.type w = t
      · simp only [hty, ne_eq, not_true_eq_false, ↓reduceIte, bind, Except.bind, pure,
          Except.pure, Except.ok.injEq] at hld
        subst hld; exact ⟨t, loc, rfl, hg⟩
      · simp [hty] at hld
  | field _ | tuple _ | construct _ _ _ => simp [loadValue] at hld

private theorem projIn_mono_s4u {h₁ h₂ : Heap F} (ext : Heap.Extends h₁ h₂) {p : SV}
    {a : Bytes.Address} (hin : Core.ProjIn h₁ p a) : Core.ProjIn h₂ p a := by
  induction hin with
  | head cell ra => exact .head (ext.getElem?_eq cell) (Bytes.repAddressRef_heapMono₂ addrTy ext ra)
  | appFn cell _ ih => exact .appFn (ext.getElem?_eq cell) ih
  | appArg cell _ ih => exact .appArg (ext.getElem?_eq cell) ih
  | lamTy cell _ ih => exact .lamTy (ext.getElem?_eq cell) ih
  | lamBody cell _ ih => exact .lamBody (ext.getElem?_eq cell) ih
  | forallTy cell _ ih => exact .forallTy (ext.getElem?_eq cell) ih
  | forallBody cell _ ih => exact .forallBody (ext.getElem?_eq cell) ih
  | letTy cell _ ih => exact .letTy (ext.getElem?_eq cell) ih
  | letVal cell _ ih => exact .letVal (ext.getElem?_eq cell) ih
  | letBody cell _ ih => exact .letBody (ext.getElem?_eq cell) ih
  | projArg cell _ ih => exact .projArg (ext.getElem?_eq cell) ih

private theorem tm_const_resolved_s4u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p xw xl : SV} {aw : Bytes.Address}
    (hT : Core.Tm κ d Γ h k E p)
    (hld : loadValue h p = .ok (.construct Core.kexprEnum "Const" [xw, xl]))
    (haw : Bytes.RepAddressRef addrTy h aw xw) :
    κ (ixAddr aw) ≠ Core.unresolvedKey := by
  obtain ⟨_, _, rfl, cell⟩ := loadValue_ptr_inv_s4u hld
  cases hT with
  | @const _ _ _ _ a0 _ _ res cell' ra' _ _ =>
    obtain ⟨-, hargs⟩ := cell_args_s4u cell' cell
    injection hargs with h1 _
    rw [h1] at ra'
    have := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra' haw
    subst this; exact res.ne
  | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ _ | app cell' _ _
  | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _ | litNat cell' _ _
  | litStr cell' _ _ | proj cell' _ _ =>
    exact absurd (cell_args_s4u cell' cell).1 (by decide)

private theorem tm_proj_resolved_s4u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p xs xi xe : SV} {sa : Bytes.Address}
    (hT : Core.Tm κ d Γ h k E p)
    (hld : loadValue h p = .ok (.construct Core.kexprEnum "Proj" [xs, xi, xe]))
    (hsa : Bytes.RepAddressRef addrTy h sa xs) :
    κ (ixAddr sa) ≠ Core.unresolvedKey := by
  obtain ⟨_, _, rfl, cell⟩ := loadValue_ptr_inv_s4u hld
  cases hT with
  | @proj _ _ _ _ a0 _ _ res _ cell' ra' _ =>
    obtain ⟨-, hargs⟩ := cell_args_s4u cell' cell
    injection hargs with h1 _
    rw [h1] at ra'
    have := Bytes.repAddressRef_inj U32.Goldilocks.compatible ra' hsa
    subst this; exact res.ne
  | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ _ | const cell' _ _ _
  | app cell' _ _ | lam cell' _ _ _ | forallE cell' _ _ _ | letE cell' _ _ _
  | litNat cell' _ _ | litStr cell' _ _ =>
    exact absurd (cell_args_s4u cell' cell).1 (by decide)

private theorem evalBinOp_sub_succ_s4u (m : Nat) {v : SV}
    (op : evalBinOp .sub (.field ((m + 1 : Nat) : F)) (.field 1) = .ok v) :
    v = .field (m : F) := by
  simp only [evalBinOp, Except.ok.injEq] at op
  rw [← op]; congr 1; push_cast; ring

private theorem tm_ptr_descent_zero_s4u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p : SV} (hE : Core.Tm κ d Γ h k E p) :
    RomBound.HeapDescent h (.enum Core.kexprEnum) p 0 := by
  cases hE with
  | bvarLocal cell _ _ | bvarFree cell _ _ _ | sort cell _ _ | const cell _ _ _
  | app cell _ _ | lam cell _ _ _ | forallE cell _ _ _ | letE cell _ _ _
  | litNat cell _ _ | litStr cell _ _ | proj cell _ _ =>
    exact .here cell (by simp)

private theorem tm_lam_descent_s4u {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr}
    {h : Heap F} {k : Nat} {E : KExpr} {p xt xb xm : SV} {steps : Nat}
    (hE : Core.Tm κ d Γ h k E p)
    (hld : loadValue h p = .ok (.construct Core.kexprEnum "Lam" [xt, xb, xm]))
    (hdb : RomBound.HeapDescent h (.enum Core.kexprEnum) xb steps) :
    RomBound.HeapDescent h (.enum Core.kexprEnum) p (steps + 1) := by
  obtain ⟨t, loc, rfl, cell⟩ := loadValue_ptr_inv_s4u hld
  cases hE with
  | lam cell' _ _ _ =>
    obtain ⟨_, hxs⟩ := cell_args_s4u cell' cell
    injection hxs with _ hxs; injection hxs with h2 _
    subst h2
    exact .down cell' (by simp) (by simp [RomBound.cellArgs]) hdb
  | bvarLocal cell' _ _ | bvarFree cell' _ _ _ | sort cell' _ _ | const cell' _ _ _
  | app cell' _ _ | forallE cell' _ _ _ | letE cell' _ _ _
  | litNat cell' _ _ | litStr cell' _ _ | proj cell' _ _ =>
    exact absurd (cell_args_s4u cell' cell).1 (by decide)

private theorem lam_first_arity_go_s4u {κ : _root_.Address → KKey} {Γ : Nat → KExpr} :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SV),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps → n + steps < 549755813888) →
        Core.Tm κ 0 Γ h n E xv →
        ∃ k_out steps : Nat,
          xk = .field (k_out : F) ∧
          k_out = n + steps ∧
          RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps ∧
          lamFirstArity E n = some k_out ∧
          h' = h :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => fname = "KernelCheck::lam_first_arity" →
      ∀ (n : Nat) (E : KExpr) (xv xk : SV),
        args = [xv, .field (n : F)] → r = .tuple [.field 1, xk] →
        (∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps → n + steps < 549755813888) →
        Core.Tm κ 0 Γ h n E xv →
        ∃ k_out steps : Nat,
          xk = .field (k_out : F) ∧
          k_out = n + steps ∧
          RomBound.HeapDescent h (.enum Core.kexprEnum) xv steps ∧
          lamFirstArity E n = some k_out ∧
          h' = h)
    (fun fname args h r h' cs ev ih hfn n E xv xk hargs hr hbnd_desc hE => by
      subst hfn hargs hr
      match Obs.«KernelCheck::lam_first_arity».obs ev with
      | .Lam_Succ_other (he118 := he) .. | .Lam_other (he141 := he) ..
      | .BVar_n0 (he186 := he) .. | .BVar_other_other (he264 := he) ..
      | .other (he287 := he) .. =>
        injection he with hxs; injection hxs with h01 _
        exact absurd (Aiur.Value.field.inj h01) one_ne_zero
      | .Lam_Succ_Zero (x_b := xb) (v86 := v86) (ld12 := ld12) (ld47 := ld47) (ld71 := ld71)
          (op107 := op107) (ev84 := ev84) (hc109 := hc109) .. =>
        subst hc109
        obtain ⟨T, B, ℓ, rfl, _, hB, hℓ⟩ := hE.lam_of_load ld12
        obtain ⟨u, rfl, hu⟩ := IxVM.Refinement.Levels.rep_succ_of_load hℓ ld47
        obtain rfl := IxVM.Refinement.Levels.rep_zero_of_load hu ld71
        have hv86 : v86 = .field ((n + 1 : Nat) : F) := Decl.evalBinOp_add_one n op107
        rw [hv86] at ev84
        have hbnd_b : ∀ steps, RomBound.HeapDescent h (.enum Core.kexprEnum) xb steps →
            (n + 1) + steps < 549755813888 := by
          intro steps hdb
          have hlt := hbnd_desc (steps + 1) (tm_lam_descent_s4u hE ld12 hdb)
          omega
        obtain ⟨k_out, steps, hxk, hk_eq, hdb, hlam, hh⟩ :=
          ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev84 rfl (n + 1) B xb xk rfl rfl hbnd_b hB
        refine ⟨k_out, steps + 1, hxk, by omega, tm_lam_descent_s4u hE ld12 hdb, ?_, hh⟩
        simpa [lamFirstArity, Core.bmeta, Level.zeronessOf] using hlam
      | .BVar_other_n0 (y215 := y215) (ld12 := ld12) (hne201 := hne201) (op230 := op230)
          (op221 := op221) (he240 := he240) (he254 := he254) .. =>
        injection he240 with hxs; injection hxs with _ hxs; injection hxs with hxk _
        have hxk' : xk = .field (n : F) := hxk
        cases n with
        | zero => exact absurd rfl hne201
        | succ m =>
          have hy215 : y215 = .field (m : F) := evalBinOp_sub_succ_s4u m op230
          obtain ⟨i_f, rfl, _, hbvar⟩ := hE.bvar_of_load ld12
          rcases hbvar with ⟨hi_lt, rfl⟩ | ⟨_, hbad, _⟩
          · rw [hy215] at op221
            simp only [evalBinOp, Except.ok.injEq, Aiur.Value.field.injEq] at op221
            have hif : i_f = (m : F) := sub_eq_zero.mp op221
            have hn_lt : m + 1 < 549755813888 := by
              have := hbnd_desc 0 (tm_ptr_descent_zero_s4u hE); omega
            have hval_i : ZMod.val i_f = m := by
              rw [hif]
              exact ZMod.val_natCast_of_lt (Nat.lt_trans (by omega : m < 549755813888) (by decide))
            refine ⟨m + 1, 0, hxk', by omega, tm_ptr_descent_zero_s4u hE, ?_, he254⟩
            simp [lamFirstArity, hval_i]
          · omega)

/-- `ScopedLoadFacts`-based `consume_wrapper` soundness (no `[c.TableKeyed]` required):
uses `Core.ScopedLoadFacts c` + `∀ cl, c.allowed cl` + `Core.CoreGood c cs` and identifies the
wrapper's role key via `c.key_eq res.ne` + `Core.keyOf_of_addressOf`. -/
theorem consume_wrapper_one_lean_scoped {wrapRc : SV} {c : ScopedCtx}
    {d : Nat} {Γ : Nat → KExpr} {T : KExpr} {xt xa : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hwf : c.t.wf = true)
    (hallow : ∀ cl, c.allowed cl)
    (hlf : Core.ScopedLoadFacts c) (hgood : Core.CoreGood c cs)
    (hrc : Core.RCRep c.t c.lim h wrapRc)
    (hT : Core.Tm c.κ d Γ h 0 T xt)
    (ev : ObsFn W "KernelCheck::consume_wrapper" [wrapRc, xt] h (.tuple [.field 1, xa]) h' cs) :
    ∃ A : KExpr,
      leanWrapperHead T = true ∧
      consumeLeanOnce c.env.find? T = some A ∧
      Core.Tm c.κ d Γ h' 0 A xa := by
  match Obs.«KernelCheck::consume_wrapper».obsx ev with
  | .Const_Cons_Defn_n1_bind_n0_other (he_vegmjfzi := he) ..
  | .Const_Cons_Defn_n1_bind_other (he276 := he) ..
  | .Const_Cons_Defn_other (he299 := he) ..
  | .Const_Cons_other (he323 := he) ..
  | .Const_other (he347 := he) ..
  | .other (he371 := he) .. =>
    injection he with hxs; injection hxs with h10 _
    exact absurd (Aiur.Value.field.inj h10) one_ne_zero
  | .Const_Cons_Defn_n1_bind_n0_n0 (m2 := m2) (cs12 := cs12) (x_h := xh) (x_args := xargs)
      (x_w := xw) (x_a := xa') (x_rest := xrest) (m96 := m96) (p104 := p104)
      (cs110 := cs110) (x_v := xv) (m157 := m157) (x_k := xk) (y214 := y214) (x222 := x222)
      (m224 := m224) (ev14 := ev14) (ld47 := ld47) (ld77 := ld77) (ev112 := ev112) (ld106 := ld106)
      (ev170 := ev170) (ev235 := ev235) (op229 := op229) (op220 := op220)
      (ev_jzzqwgvx := evRole) (op_bnbbjcpf := dec) (ev_ncovlktk := evArity) (op_kweijudc := eqArity)
      (he_kvhixlpo := he252) (he_eeepqedf := he266) (hc_vonwaytg := hc267) .. =>
    subst hc267 he266
    injection he252 with hxs; injection hxs with _ hxs; injection hxs with hxa_eq _
    subst hxa_eq
    have hbnd_sp : IxVM.Consistency.Bounded cs12 :=
      RomBound.bounded_mono hgood.bounded (fun z hz => by simp [hz])
    obtain ⟨hd, sp, H, As, hpair, hH, hAs, rfl⟩ :=
      Core.SubstAux.gall c.κ .collect_spine _ _ _ _ _ ev14 xt rfl hbnd_sp d Γ 0 T hT
    injection hpair with hlist; injection hlist with hhd hlist; injection hlist with hsp _
    subst hhd hsp
    obtain ⟨aw, us, rfl, haw, _, _, _⟩ := hH.const_of_load ld47
    have hres_ne : c.κ (ixAddr aw) ≠ Core.unresolvedKey := tm_const_resolved_s4u hH ld47 haw
    obtain ⟨A, rest, hconsEq, hA, hrest⟩ := Lib.rep_cons_of_load hAs ld77
    subst hconsEq
    have hg_ci : Core.CoreGood c cs110 := hgood.sub (fun z hz => by simp [hz])
    obtain ⟨ci, hfind, p_v, hp_ld, hci_rep⟩ :=
      hlf.getCI xw p104 m2 m96 cs110 aw ev112 (hallow _) hres_ne hg_ci haw
    rw [hp_ld] at ld106
    injection ld106 with hv_eq
    subst hv_eq
    obtain ⟨cv, V, _, rfl, _, hV⟩ := Core.CIRep.defn_inv hci_rep
    have e_ci := ev112.heap_extends
    have hbnd_call_lfa :
        ∀ steps, RomBound.HeapDescent m96 (.enum Core.kexprEnum) xv steps →
          0 + steps < 549755813888 := by
      intro steps hdesc
      have hlt := RomBound.bounded_descent_lt hgood.bounded
        (c := ⟨"KernelCheck::lam_first_arity", [xv, .field 0], m96⟩)
        (by simp) List.mem_cons_self hdesc
      simpa using hlt
    obtain ⟨k_out, steps_v, hxk, _, hdesc_xv, hlam_pos, hm157⟩ :=
      lam_first_arity_go_s4u _ _ _ _ _ _ ev170 rfl 0 (Core.posOf cv.levelParams V) xv xk
        rfl rfl hbnd_call_lfa (hV 0 (fun _ => default))
    subst m157
    rw [Decl.lamFirstArity_posOf] at hlam_pos
    have hrest_m96 : RepList kexprListEnum (fun h E p => Core.Tm c.κ d Γ h 0 E p) m96 rest xrest :=
      repList_heapMono₂ kexprListEnum (fun _ _ _ _ ext r => r.mono ext) e_ci hrest
    have hlen_rest_lt : rest.length < 549755813888 :=
      RomBound.bounded_length_lt hgood.bounded
        (c := ⟨Obs.Names.«Lists::length<&KernelTypes::KExprNode>», [xrest], m96⟩)
        (by simp) List.mem_cons_self hrest_m96
    obtain ⟨hx222, rfl⟩ :=
      Lib.Lists.length_spec (t := .ptr (.named "KernelTypes::KExprNode" []))
        (R := fun h E p => Core.Tm c.κ d Γ h 0 E p)
        (by rw [Obs.Names.«Lists::length<&KernelTypes::KExprNode>».symbol]; exact ev235)
        (by rw [Obs.Names.«Lists::Node<&KernelTypes::KExprNode>».symbol]; exact hrest_m96)
    rw [hx222] at op229
    have hy214 : y214 = .field ((rest.length + 1 : Nat) : F) :=
      Decl.evalBinOp_add_one rest.length op229
    rw [hxk, hy214] at op220
    simp only [evalBinOp, Except.ok.injEq, Aiur.Value.field.injEq] at op220
    have hk_lt : k_out < 549755813888 := by
      have := hbnd_call_lfa steps_v hdesc_xv; omega
    have hk_eq : k_out = rest.length + 1 := by
      have hf : (k_out : F) = ((rest.length + 1 : Nat) : F) := sub_eq_zero.mp op220
      have hv1 : ((k_out : F)).val = k_out :=
        ZMod.val_natCast_of_lt (Nat.lt_trans hk_lt (by decide))
      have hv2 : (((rest.length + 1 : Nat) : F)).val = rest.length + 1 :=
        ZMod.val_natCast_of_lt (Nat.lt_trans (show rest.length + 1 < 549755813889 by omega) (by decide))
      have hv := congrArg ZMod.val hf
      omega
    subst hk_eq
    have hwrap : wrapperArity c.env.find? (c.κ (ixAddr aw)) = some (rest.length + 1) := by
      simp [wrapperArity, hfind, hlam_pos]
    rw [hxk] at eqArity
    obtain ⟨role, htag, harity⟩ := Decl.wrapper_role_of_match (by omega) hk_lt dec evArity eqArity
    rw [htag] at evRole
    have hrcM : Core.RCRep c.t c.lim m224 wrapRc := hrc.mono (ev14.heap_extends.trans e_ci)
    have hawM : Bytes.RepAddressRef addrTy m224 aw xw :=
      Bytes.repAddressRef_heapMono₂ addrTy e_ci haw
    rcases role_index_of_direct c hrcM hawM evRole with h0 | ⟨ro, hnum, haddrOf⟩
    · exact absurd (Aiur.Value.field.inj h0) (Core.RolesAux.roleNum_add_one_ne_zero role)
    · have hroEq : role = ro := Core.RolesAux.roleNum_add_one_inj (Aiur.Value.field.inj hnum)
      subst hroEq
      have hκ : c.κ (ixAddr aw) = .role role :=
        (c.key_eq hres_ne).trans (Core.keyOf_of_addressOf hwf haddrOf)
      have hfn : (Expr.mkAppN (.const (c.κ (ixAddr aw)) us) (A :: rest)).getAppFn =
          .const (.role role) us := by
        rw [Expr.getAppFn_mkAppN, hκ]; rfl
      have hargs : (Expr.mkAppN (.const (c.κ (ixAddr aw)) us) (A :: rest)).getAppArgs = A :: rest := by
        rw [Expr.getAppArgs_mkAppN]; rfl
      have hhead : leanWrapperHead (Expr.mkAppN (.const (c.κ (ixAddr aw)) us) (A :: rest)) = true := by
        unfold leanWrapperHead; rw [hfn, hargs]; simp [wrapperPinArity, harity]
      have hcons : consumeLeanOnce c.env.find?
          (Expr.mkAppN (.const (c.κ (ixAddr aw)) us) (A :: rest)) = some A := by
        unfold consumeLeanOnce; rw [hfn, hargs]; rw [hκ] at hwrap
        simp [wrapperPinArity, harity, hwrap]
      exact ⟨A, hhead, hcons, hA.mono (e_ci.trans (evRole.heap_extends.trans evArity.heap_extends))⟩

private theorem mkAppN_getAppFn_getAppArgs_s4u :
    ∀ (e : Expr .anon), Expr.mkAppN e.getAppFn e.getAppArgs = e
  | .app f a => by
    simp only [Expr.getAppFn, Expr.getAppArgs]
    rw [mkAppN_append, mkAppN_getAppFn_getAppArgs_s4u f]
    rfl
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .lam _ _ _ | .forallE _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem consumeLeanSteps_abstract1_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    (fv d : Nat) :
    ∀ {k : Nat} {g b : KExpr}, ConsumeLeanSteps find? k g b →
      ConsumeLeanSteps find? k (g.abstract1 fv d) (b.abstract1 fv d)
  | _, _, _, .zero g => .zero _
  | _, g, _, .step hhead h1 hs => by
    have ih := consumeLeanSteps_abstract1_s4u fv d hs
    unfold consumeLeanOnce at h1
    cases hfn : g.getAppFn <;> rw [hfn] at h1
    case const w us =>
      cases hargs : g.getAppArgs <;> rw [hargs] at h1
      case cons a' rest =>
        simp only at h1
        split at h1
        · rename_i hcond
          obtain rfl := Option.some.inj h1
          have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
            rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs_s4u g
          have habs : g.abstract1 fv d =
              Expr.mkAppN (.const w us) (a'.abstract1 fv d :: rest.map (·.abstract1 fv d)) := by
            rw [← hmk]
            have hgo : ∀ (f : KExpr) (xs : List KExpr),
                (Expr.mkAppN f xs).abstract1 fv d =
                  Expr.mkAppN (f.abstract1 fv d) (xs.map (·.abstract1 fv d)) := by
              intro f xs
              induction xs generalizing f with
              | nil => rfl
              | cons x xs ihx => exact ihx (.app f x)
            exact hgo (.const w us) (a' :: rest)
          have hhead' : leanWrapperHead (g.abstract1 fv d) = true := by
            unfold leanWrapperHead
            rw [habs, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1
          have h1' : consumeLeanOnce find? (g.abstract1 fv d) = some (a'.abstract1 fv d) := by
            unfold consumeLeanOnce
            rw [habs, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            rw [ite_eq_left hcond]
          exact .step hhead' h1' ih
        · cases h1
      case nil => cases h1
    all_goals cases h1

private theorem wrapRelLean_abstract1_s4u {find? : Key .anon → Option (ConstantInfo .anon)} :
    ∀ {e₁ e₂ : KExpr}, WrapRelLean find? e₁ e₂ →
      ∀ fv d, WrapRelLean find? (e₁.abstract1 fv d) (e₂.abstract1 fv d) := by
  intro e₁ e₂ he
  induction he with
  | bvar i => intro _ _; exact .bvar i
  | @fvar i t t' ht ih =>
    intro fv d
    simp only [Expr.abstract1]
    split
    · exact .bvar d
    · exact .fvar ht
  | sort hu => intro _ _; exact .sort hu
  | const hus => intro _ _; exact .const hus
  | lit l => intro _ _; exact .lit l
  | app _ _ ihf iha => intro fv d; exact .app (ihf fv d) (iha fv d)
  | lam hpw hsteps _ _ iha ihb =>
    intro fv d; exact .lam hpw (consumeLeanSteps_abstract1_s4u fv d hsteps) (iha fv d) (ihb fv (d + 1))
  | forallE hpw hsteps _ _ iha ihb =>
    intro fv d; exact .forallE hpw (consumeLeanSteps_abstract1_s4u fv d hsteps) (iha fv d) (ihb fv (d + 1))
  | letE _ _ _ iht ihv ihb =>
    intro fv d; exact .letE (iht fv d) (ihv fv d) (ihb fv (d + 1))
  | proj _ ihe => intro fv d; exact .proj (ihe fv d)

private theorem consumeLeanSteps_instantiate1_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    (val : KExpr) (d : Nat) :
    ∀ {k : Nat} {g b : KExpr}, ConsumeLeanSteps find? k g b →
      ConsumeLeanSteps find? k (g.instantiate1 val d) (b.instantiate1 val d)
  | _, _, _, .zero g => .zero _
  | _, g, _, .step hhead h1 hs => by
    have ih := consumeLeanSteps_instantiate1_s4u val d hs
    unfold consumeLeanOnce at h1
    cases hfn : g.getAppFn <;> rw [hfn] at h1
    case const w us =>
      cases hargs : g.getAppArgs <;> rw [hargs] at h1
      case cons a' rest =>
        simp only at h1
        split at h1
        · rename_i hcond
          obtain rfl := Option.some.inj h1
          have hmk : Expr.mkAppN (.const w us) (a' :: rest) = g := by
            rw [← hfn, ← hargs]; exact mkAppN_getAppFn_getAppArgs_s4u g
          have hinst : g.instantiate1 val d =
              Expr.mkAppN (.const w us) (a'.instantiate1 val d :: rest.map (·.instantiate1 val d)) := by
            rw [← hmk]
            have hgo : ∀ (f : KExpr) (xs : List KExpr),
                (Expr.mkAppN f xs).instantiate1 val d =
                  Expr.mkAppN (f.instantiate1 val d) (xs.map (·.instantiate1 val d)) := by
              intro f xs
              induction xs generalizing f with
              | nil => rfl
              | cons x xs ihx => exact ihx (.app f x)
            exact hgo (.const w us) (a' :: rest)
          have hhead' : leanWrapperHead (g.instantiate1 val d) = true := by
            unfold leanWrapperHead
            rw [hinst, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            simp only [Bool.and_eq_true] at hcond
            exact hcond.1
          have h1' : consumeLeanOnce find? (g.instantiate1 val d) = some (a'.instantiate1 val d) := by
            unfold consumeLeanOnce
            rw [hinst, Expr.getAppFn_mkAppN, Expr.getAppArgs_mkAppN]
            simp only [Expr.getAppFn, Expr.getAppArgs, List.nil_append, List.length_map]
            rw [ite_eq_left hcond]
          exact .step hhead' h1' ih
        · cases h1
      case nil => cases h1
    all_goals cases h1

private theorem wrapRelLean_instantiate1_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    {v₁ v₂ : KExpr} (hv : WrapRelLean find? v₁ v₂) :
    ∀ {e₁ e₂ : KExpr}, WrapRelLean find? e₁ e₂ →
      ∀ d, WrapRelLean find? (e₁.instantiate1 v₁ d) (e₂.instantiate1 v₂ d) := by
  intro e₁ e₂ he
  induction he with
  | bvar i =>
    intro d
    simp only [Expr.instantiate1]
    split
    · exact hv
    · split <;> exact .bvar _
  | fvar ht _ => intro d; exact .fvar ht
  | sort hu => intro d; exact .sort hu
  | const hus => intro d; exact .const hus
  | lit l => intro d; exact .lit l
  | app _ _ ihf iha => intro d; exact .app (ihf d) (iha d)
  | lam hpw hsteps _ _ iha ihb =>
    intro d; exact .lam hpw (consumeLeanSteps_instantiate1_s4u v₁ d hsteps) (iha d) (ihb (d + 1))
  | forallE hpw hsteps _ _ iha ihb =>
    intro d; exact .forallE hpw (consumeLeanSteps_instantiate1_s4u v₁ d hsteps) (iha d) (ihb (d + 1))
  | letE _ _ _ iht ihv ihb =>
    intro d; exact .letE (iht d) (ihv d) (ihb (d + 1))
  | proj _ ihe => intro d; exact .proj (ihe d)

private theorem projPerm_of_kexpr_struct_eq_aux {c : ScopedCtx} :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → r = .field 1 →
      ((fname = "KernelCheck::kexpr_struct_eq" →
        ∀ (d : Nat) (Γ : Nat → KExpr) (k : Nat) (G D : KExpr) (xg xd : SV),
          args = [xg, xd] →
          Core.Tm c.κ d Γ h k G xg → Core.Tm (Core.keyOf c.t) d Γ h k D xd →
          ∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a)) ∧
       (fname = "KernelCheck::kexpr_binder_struct_eq" →
        ∀ (d : Nat) (Γ : Nat → KExpr) (k : Nat) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SV),
          args = [xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h k T xt → Core.Tm c.κ d Γ h (k + 1) B xb → RepKLevel h ℓ xm →
          Core.Tm (Core.keyOf c.t) d Γ h k T2 xt2 →
          Core.Tm (Core.keyOf c.t) d Γ h (k + 1) B2 xb2 → RepKLevel h ℓ2 xm2 →
          (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a)) ∧
          (∀ a, Core.ProjIn h xb2 a → Core.ProjPermitted c.κ (ixAddr a)))) :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => r = .field 1 →
      ((fname = "KernelCheck::kexpr_struct_eq" →
        ∀ (d : Nat) (Γ : Nat → KExpr) (k : Nat) (G D : KExpr) (xg xd : SV),
          args = [xg, xd] →
          Core.Tm c.κ d Γ h k G xg → Core.Tm (Core.keyOf c.t) d Γ h k D xd →
          ∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a)) ∧
       (fname = "KernelCheck::kexpr_binder_struct_eq" →
        ∀ (d : Nat) (Γ : Nat → KExpr) (k : Nat) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SV),
          args = [xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h k T xt → Core.Tm c.κ d Γ h (k + 1) B xb → RepKLevel h ℓ xm →
          Core.Tm (Core.keyOf c.t) d Γ h k T2 xt2 →
          Core.Tm (Core.keyOf c.t) d Γ h (k + 1) B2 xb2 → RepKLevel h ℓ2 xm2 →
          (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a)) ∧
          (∀ a, Core.ProjIn h xb2 a → Core.ProjPermitted c.κ (ixAddr a)))))
    (fun fname args h r h' cs ev ih hr => by
      subst hr
      refine ⟨fun hfn d Γ k G D xg xd hargs hG hD => ?_,
        fun hfn d Γ k T B T2 B2 ℓ ℓ2 xt xb xm xt2 xb2 xm2 hargs hT hB hℓ hT2 hB2 hℓ2 => ?_⟩
      · subst hfn hargs
        rcases Obs.«KernelCheck::kexpr_struct_eq».obs ev with
          ⟨_, _, ld12, ld36, _, _, _, _⟩ |
          ⟨_, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, ld12, ld112, _, _⟩ |
          ⟨_, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, _, ld12, ld183, _, _, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, he, _, _⟩ |
          ⟨x_fa, x_aa, x_fb, x_ab, _, _, _, ld12, ld301, ev333, ev359, hc376⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, he, _, _⟩ |
          ⟨x_ta, x_ba, x_la, x_tb, x_bb, x_lb, _, ld12, ld424, ev452, hc501⟩ |
          ⟨_, _, _, _, _, _, _, he, _, _⟩ |
          ⟨x_da, x_xa, x_la, x_db, x_xb, x_lb, _, ld12, ld542, ev570, hc619⟩ |
          ⟨_, _, _, _, _, _, _, he, _, _⟩ |
          ⟨x_ta, x_va, x_ba, x_tb, x_vb, x_bb, _, _, _, _, _, ld12, ld660, ev697, ev732, ev758, hc775⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, ld12, ld820, _, _⟩ |
          ⟨_, _, _, _, _, he, _, _⟩ |
          ⟨x_sa, x_fa2, x_ea, x_sb, x_fb2, x_eb, _, _, _, ld12, ld896, ev933, _, ev982, hc999⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, he, _, _⟩ |
          ⟨_, _, _, _, _, _, _, he, _, _⟩
        · obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld36
          intro a hin; cases hin with | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld112
          intro a hin; cases hin with | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld183
          intro a hin; cases hin with | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · subst hc376
          obtain ⟨Efa, Eaa, rfl, hfa, haa⟩ := hG.app_of_load ld12
          obtain ⟨Efb, Eab, rfl, hfb, hab⟩ := hD.app_of_load ld301
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld301
          have hpf := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev333 rfl).1
            rfl d Γ k Efa Efb x_fa x_fb rfl hfa hfb
          have hpa := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev359 rfl).1
            rfl d Γ k Eaa Eab x_aa x_ab rfl (haa.mono ev333.heap_extends) (hab.mono ev333.heap_extends)
          intro a hin
          cases hin with
          | appFn c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpf a (hargs.1 ▸ sub)
          | appArg c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpa a (projIn_mono_s4u ev333.heap_extends (hargs.2.1 ▸ sub))
          | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · subst hc501
          obtain ⟨Ta, Ba, ℓa, rfl, hta, hba, hla⟩ := hG.lam_of_load ld12
          obtain ⟨Tb, Bb, ℓb, rfl, htb, hbb, hlb⟩ := hD.lam_of_load ld424
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld424
          obtain ⟨hpt, hpb⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev452 rfl).2
            rfl d Γ k Ta Ba Tb Bb ℓa ℓb x_ta x_ba x_la x_tb x_bb x_lb rfl hta hba hla htb hbb hlb
          intro a hin
          cases hin with
          | lamTy c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpt a (hargs.1 ▸ sub)
          | lamBody c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpb a (hargs.2.1 ▸ sub)
          | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · subst hc619
          obtain ⟨Ta, Ba, ℓa, rfl, hta, hba, hla⟩ := hG.forallE_of_load ld12
          obtain ⟨Tb, Bb, ℓb, rfl, htb, hbb, hlb⟩ := hD.forallE_of_load ld542
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld542
          obtain ⟨hpt, hpb⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev570 rfl).2
            rfl d Γ k Ta Ba Tb Bb ℓa ℓb x_da x_xa x_la x_db x_xb x_lb rfl hta hba hla htb hbb hlb
          intro a hin
          cases hin with
          | forallTy c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpt a (hargs.1 ▸ sub)
          | forallBody c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpb a (hargs.2.1 ▸ sub)
          | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · subst hc775
          obtain ⟨Ta, Va, Ba, rfl, hta, hva, hba⟩ := hG.letE_of_load ld12
          obtain ⟨Tb, Vb, Bb, rfl, htb, hvb, hbb⟩ := hD.letE_of_load ld660
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld660
          have e1 := ev697.heap_extends
          have e2 := ev732.heap_extends
          have hpt := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev697 rfl).1
            rfl d Γ k Ta Tb x_ta x_tb rfl hta htb
          have hpv := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev732 rfl).1
            rfl d Γ k Va Vb x_va x_vb rfl (hva.mono e1) (hvb.mono e1)
          have hpb := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev758 rfl).1
            rfl d Γ (k + 1) Ba Bb x_ba x_bb rfl (hba.mono (e1.trans e2)) (hbb.mono (e1.trans e2))
          intro a hin
          cases hin with
          | letTy c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpt a (hargs.1 ▸ sub)
          | letVal c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpv a (projIn_mono_s4u e1 (hargs.2.1 ▸ sub))
          | letBody c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpb a (projIn_mono_s4u (e1.trans e2) (hargs.2.2.1 ▸ sub))
          | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld820
          intro a hin; cases hin with | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · subst hc999
          obtain ⟨aa, fa, Ea₁, rfl, rfl, hra, hEa₁⟩ := hG.proj_of_load ld12
          obtain ⟨ab, fb, Eb₁, rfl, rfl, hrb, hEb₁⟩ := hD.proj_of_load ld896
          obtain ⟨haddr, rfl⟩ := Lib.address_eq_spec ev933 hra hrb
          have haeq : aa = ab := by
            by_cases hab : aa = ab
            · exact hab
            · rw [ite_eq_right hab] at haddr; exact absurd (Aiur.Value.field.inj haddr) one_ne_zero
          subst haeq
          have hpm : Core.ProjPermitted c.κ (ixAddr aa) := hG.proj_permitted ld12 hra
          have hpE := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev982 rfl).1
            rfl d Γ k Ea₁ Eb₁ x_ea x_eb rfl hEa₁ hEb₁
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld896
          intro a hin
          cases hin with
          | head c' ra' =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            rw [← hargs.1] at ra'
            have := Bytes.repAddressRef_inj U32.Goldilocks.compatible hrb ra'
            subst this; exact hpm
          | projArg c' sub =>
            obtain ⟨-, hargs⟩ := cell_args_s4u cell2 c'; simp only [List.cons.injEq] at hargs
            exact hpE a (hargs.2.2.1 ▸ sub)
          | _ => rename_i c' _; exact absurd (cell_args_s4u cell2 c').1 (by decide)
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he) one_ne_zero
      · subst hfn hargs
        rcases Obs.«KernelCheck::kexpr_binder_struct_eq».obs ev with
          ⟨_, _, _, _, _, ev15, ev50, ev76, hc93⟩ |
          ⟨_, _, _, _, _, _, _, _, he98, _, _⟩ |
          ⟨_, _, _, _, _, he105, _, _⟩
        · subst hc93
          have e1 := ev15.heap_extends
          have e2 := ev50.heap_extends
          have hpt := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev50 rfl).1
            rfl d Γ k T T2 xt xt2 rfl (hT.mono e1) (hT2.mono e1)
          have hpb := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev76 rfl).1
            rfl d Γ (k + 1) B B2 xb xb2 rfl (hB.mono (e1.trans e2)) (hB2.mono (e1.trans e2))
          exact ⟨fun a hin => hpt a (projIn_mono_s4u e1 hin),
            fun a hin => hpb a (projIn_mono_s4u (e1.trans e2) hin)⟩
        · exact absurd (Aiur.Value.field.inj he98) one_ne_zero
        · exact absurd (Aiur.Value.field.inj he105) one_ne_zero)

/-- `KernelCheck::kexpr_struct_eq` returning `1` transfers `Core.ProjPermitted` from the first
argument (represented under `c.κ`) to every `ProjIn` cell of the second argument (represented
under `Core.keyOf c.t`). -/
theorem projPerm_of_kexpr_struct_eq_s4u {c : ScopedCtx}
    {d : Nat} {Γ : Nat → KExpr} {G D : KExpr} {xg xd : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hG : Core.Tm c.κ d Γ h 0 G xg)
    (hD : Core.Tm (Core.keyOf c.t) d Γ h 0 D xd)
    (ev : ObsFn W "KernelCheck::kexpr_struct_eq" [xg, xd] h (.field 1) h' cs) :
    ∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a) :=
  (projPerm_of_kexpr_struct_eq_aux _ _ _ _ _ _ ev rfl).1 rfl d Γ 0 G D xg xd rfl hG hD

private theorem wrap_rel_any_mode_family_scoped {wrapRc : SV} {c : ScopedCtx}
    (hwf : c.t.wf = true) (hallow : ∀ cl, c.allowed cl) (hlf : Core.ScopedLoadFacts c) :
    ∀ (fname : String) (args : List SV) (h : Heap F) (r : SV) (h' : Heap F) (cs : List (Call F)),
      ObsFn W fname args h r h' cs → r = .field 1 → Core.CoreGood c cs →
      Core.RCRep c.t c.lim h wrapRc →
      ((fname = "KernelCheck::wrap_rel" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (G D : KExpr) (xg xd : SV),
          args = [wrapRc, xsm, xg, xd] →
          Core.Tm c.κ d Γ h 0 G xg → Core.Tm (Core.keyOf c.t) d Γ h 0 D xd →
          WrapRelLean c.env.find? G D ∧
            (∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a))) ∧
       (fname = "KernelCheck::wrap_dom" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (T T2 : KExpr) (xt xt2 : SV),
          args = [wrapRc, xsm, xt, xt2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm (Core.keyOf c.t) d Γ h 0 T2 xt2 →
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
            (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a))) ∧
       (fname = "KernelCheck::wrap_binder" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SV),
          args = [wrapRc, xsm, xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 1 B xb → RepKLevel h ℓ xm →
          Core.Tm (Core.keyOf c.t) d Γ h 0 T2 xt2 →
          Core.Tm (Core.keyOf c.t) d Γ h 1 B2 xb2 → RepKLevel h ℓ2 xm2 →
          (Core.bmeta ℓ).pw = (Core.bmeta ℓ2).pw ∧
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
          WrapRelLean c.env.find? B B2 ∧
          (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a)) ∧
          (∀ a, Core.ProjIn h xb2 a → Core.ProjPermitted c.κ (ixAddr a)))) :=
  ObsFn.strong_induction (world := W)
    (fun fname args h r h' cs => r = .field 1 → Core.CoreGood c cs →
      Core.RCRep c.t c.lim h wrapRc →
      ((fname = "KernelCheck::wrap_rel" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (G D : KExpr) (xg xd : SV),
          args = [wrapRc, xsm, xg, xd] →
          Core.Tm c.κ d Γ h 0 G xg → Core.Tm (Core.keyOf c.t) d Γ h 0 D xd →
          WrapRelLean c.env.find? G D ∧
            (∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a))) ∧
       (fname = "KernelCheck::wrap_dom" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (T T2 : KExpr) (xt xt2 : SV),
          args = [wrapRc, xsm, xt, xt2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm (Core.keyOf c.t) d Γ h 0 T2 xt2 →
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
            (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a))) ∧
       (fname = "KernelCheck::wrap_binder" →
        ∀ (xsm : SV) (d : Nat) (Γ : Nat → KExpr) (T B T2 B2 : KExpr) (ℓ ℓ2 : KLevel)
          (xt xb xm xt2 xb2 xm2 : SV),
          args = [wrapRc, xsm, xt, xb, xm, xt2, xb2, xm2] →
          Core.Tm c.κ d Γ h 0 T xt → Core.Tm c.κ d Γ h 1 B xb → RepKLevel h ℓ xm →
          Core.Tm (Core.keyOf c.t) d Γ h 0 T2 xt2 →
          Core.Tm (Core.keyOf c.t) d Γ h 1 B2 xb2 → RepKLevel h ℓ2 xm2 →
          (Core.bmeta ℓ).pw = (Core.bmeta ℓ2).pw ∧
          (∃ (k : Nat) (A : KExpr), ConsumeLeanSteps c.env.find? k T A ∧ WrapRelLean c.env.find? A T2) ∧
          WrapRelLean c.env.find? B B2 ∧
          (∀ a, Core.ProjIn h xt2 a → Core.ProjPermitted c.κ (ixAddr a)) ∧
          (∀ a, Core.ProjIn h xb2 a → Core.ProjPermitted c.κ (ixAddr a)))))
    (fun fname args h r h' cs ev ih hr hgood hrc => by
      subst hr
      refine ⟨fun hfn xsm d Γ G D xg xd hargs hG hD => ?_,
        fun hfn xsm d Γ T T2 xt xt2 hargs hT hT2 => ?_,
        fun hfn xsm d Γ T B T2 B2 ℓ ℓ2 xt xb xm xt2 xb2 xm2 hargs hT hB hℓ hT2 hB2 hℓ2 => ?_⟩
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_rel».obs ev with
        | .other_other_App_App_other (he351 := he) ..
        | .other_other_App_other (he358 := he) ..
        | .other_other_Lam_other (he476 := he) ..
        | .other_other_Forall_other (he594 := he) ..
        | .other_other_Proj_Proj_other (he746 := he) ..
        | .other_other_Proj_other (he753 := he) ..
        | .Let_Let_n1_other (he166 := he) ..
        | .Let_Let_other (he173 := he) ..
        | .Let_other (he180 := he) ..
        | .other_Let (he224 := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .Let_Let_n1_n1 (x_t := xt) (x_v := xv) (x_b := xb)
            (x_t2 := xt2) (x_v2 := xv2) (x_b2 := xb2)
            (m70 := m70) (m105 := m105)
            (ld12 := ld12) (ld46 := ld46) (ev83 := ev83) (ev118 := ev118) (ev144 := ev144)
            (hc161 := hc161) .. =>
          subst hc161
          obtain ⟨T, V, B, rfl, hT, hV, hB⟩ := hG.letE_of_load ld12
          obtain ⟨T2, V2, B2, rfl, hT2, hV2, hB2⟩ := hD.letE_of_load ld46
          have e1 := ev83.heap_extends
          have e2 := ev118.heap_extends
          obtain ⟨_, hpT2⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev83 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ T T2 xt xt2 rfl hT hT2
          obtain ⟨hwV, hpV2⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev118 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ V V2 xv xv2 rfl
            (hV.mono e1) (hV2.mono e1)
          let Γ' := Core.Ghost.extend Γ d (.sort .zero)
          have hB_open : Core.Tm c.κ (d + 1) Γ' m105 0 (B.instantiate1 (.fvar d (.sort .zero))) xb :=
            (hB.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hB2_open : Core.Tm (Core.keyOf c.t) (d + 1) Γ' m105 0
              (B2.instantiate1 (.fvar d (.sort .zero))) xb2 :=
            (hB2.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          obtain ⟨hw_open, hpB2⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev144 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).1 rfl xsm (d + 1) Γ'
            (B.instantiate1 (.fvar d (.sort .zero))) (B2.instantiate1 (.fvar d (.sort .zero)))
            xb xb2 rfl hB_open hB2_open
          have hw_abs := wrapRelLean_abstract1_s4u hw_open d 0
          rw [Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB) hB.looseBVarsBounded,
            Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB2) hB2.looseBVarsBounded]
            at hw_abs
          rw [Core.instShift_eq_instantiate1 hV.looseBVarsBounded 0 B,
            Core.instShift_eq_instantiate1 hV2.looseBVarsBounded 0 B2]
          refine ⟨wrapRelLean_instantiate1_s4u hwV hw_abs 0, fun a hin => ?_⟩
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld46
          cases hin with
          | letTy c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpT2 a (hargs.1 ▸ sub)
          | letVal c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpV2 a (projIn_mono_s4u e1 (hargs.2.1 ▸ sub))
          | letBody c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpB2 a (projIn_mono_s4u (e1.trans e2) (hargs.2.2.1 ▸ sub))
          | _ =>
            rename_i c' _
            exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.1 (by decide)
        | .other_other_App_App_n1 (x_f := xf) (x_a := xa) (x_f2 := xf2) (x_a2 := xa2)
            (ld242 := ld192) (ld271 := ld221) (ev303 := ev253) (ev329 := ev279)
            (hc346 := hc296) .. =>
          subst hc296
          obtain ⟨Ef, Ea, rfl, hEf, hEa⟩ := hG.app_of_load ld192
          obtain ⟨Ef2, Ea2, rfl, hEf2, hEa2⟩ := hD.app_of_load ld221
          have e1 := ev253.heap_extends
          obtain ⟨hwf', hpf⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev253 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ Ef Ef2 xf xf2 rfl hEf hEf2
          obtain ⟨hwa', hpa⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev279 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ Ea Ea2 xa xa2 rfl
            (hEa.mono e1) (hEa2.mono e1)
          refine ⟨.app hwf' hwa', fun a hin => ?_⟩
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld221
          cases hin with
          | appFn c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpf a (hargs.1 ▸ sub)
          | appArg c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpa a (projIn_mono_s4u e1 (hargs.2.1 ▸ sub))
          | _ =>
            rename_i c' _
            exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.1 (by decide)
        | .other_other_Lam_Lam (x_t := xt) (x_b := xb) (x_m := xm)
            (x_t2 := xt2) (x_b2 := xb2) (x_m2 := xm2)
            (ld242 := ld192) (ld394 := ld344) (ev422 := ev372) (hc471 := hc421) .. =>
          subst hc421
          obtain ⟨T, B, ℓ, rfl, hT, hB, hℓ⟩ := hG.lam_of_load ld192
          obtain ⟨T2, B2, ℓ2, rfl, hT2, hB2, hℓ2⟩ := hD.lam_of_load ld344
          obtain ⟨hpw, ⟨k, A, hs, hw_dom⟩, hw_body, hpT2, hpB2⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev372 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).2.2 rfl xsm d Γ T B T2 B2 ℓ ℓ2
              xt xb xm xt2 xb2 xm2 rfl hT hB hℓ hT2 hB2 hℓ2
          refine ⟨.lam hpw hs hw_dom hw_body, fun a hin => ?_⟩
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld344
          cases hin with
          | lamTy c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpT2 a (hargs.1 ▸ sub)
          | lamBody c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpB2 a (hargs.2.1 ▸ sub)
          | _ =>
            rename_i c' _
            exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.1 (by decide)
        | .other_other_Forall_Forall (x_t := xt) (x_b := xb) (x_m := xm)
            (x_t2 := xt2) (x_b2 := xb2) (x_m2 := xm2)
            (ld242 := ld192) (ld512 := ld462) (ev540 := ev490) (hc589 := hc539) .. =>
          subst hc539
          obtain ⟨T, B, ℓ, rfl, hT, hB, hℓ⟩ := hG.forallE_of_load ld192
          obtain ⟨T2, B2, ℓ2, rfl, hT2, hB2, hℓ2⟩ := hD.forallE_of_load ld462
          obtain ⟨hpw, ⟨k, A, hs, hw_dom⟩, hw_body, hpT2, hpB2⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev490 rfl
              (hgood.sub fun z hz => by simp [hz]) hrc).2.2 rfl xsm d Γ T B T2 B2 ℓ ℓ2
              xt xb xm xt2 xb2 xm2 rfl hT hB hℓ hT2 hB2 hℓ2
          refine ⟨.forallE hpw hs hw_dom hw_body, fun a hin => ?_⟩
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld462
          cases hin with
          | forallTy c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpT2 a (hargs.1 ▸ sub)
          | forallBody c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpB2 a (hargs.2.1 ▸ sub)
          | _ =>
            rename_i c' _
            exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.1 (by decide)
        | .other_other_Proj_Proj_n1 (x_s := xs) (x_i := xi) (x_e := xe)
            (x_s2 := xs2) (x_i2 := xi2) (x_e2 := xe2) (v698 := v648)
            (ld242 := ld192) (ld630 := ld580) (ev675 := ev625) (op712 := op662)
            (ev697 := ev647) (op669 := op619) (ev724 := ev674) (hc741 := hc691) .. =>
          subst hc691
          obtain ⟨sa, fa, Ea, rfl, rfl, hsa, hEa⟩ := hG.proj_of_load ld192
          obtain ⟨sb, fb, Eb, rfl, rfl, hsb, hEb⟩ := hD.proj_of_load ld580
          obtain ⟨haddr, rfl⟩ := Lib.address_eq_spec ev625 hsa hsb
          obtain ⟨hiz, rfl⟩ := Lib.is_zero_spec ev647
          have hs_eq : sa = sb := by
            by_cases hab : sa = sb
            · exact hab
            · rw [ite_eq_right hab] at haddr; rw [haddr, hiz] at op619; simp [evalBinOp] at op619
          subst hs_eq
          have hv648 : v648 = .field 0 := by
            by_cases h0 : v648 = .field 0
            · exact h0
            · rw [hiz, ite_eq_right h0, haddr] at op619; simp [evalBinOp] at op619
          rw [hv648] at op662
          simp only [evalBinOp, Except.ok.injEq, Aiur.Value.field.injEq] at op662
          have hfeq : fa = fb := sub_eq_zero.mp op662
          subst hfeq
          have hpm : Core.ProjPermitted c.κ (ixAddr sa) := hG.proj_permitted ld192 hsa
          have hκSa : c.κ (ixAddr sa) = Core.keyOf c.t (ixAddr sa) :=
            c.key_eq (tm_proj_resolved_s4u hG ld192 hsa)
          obtain ⟨hwE, hpE⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev674 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ Ea Eb xe xe2 rfl hEa hEb
          refine ⟨by rw [hκSa]; exact .proj hwE, fun a hin => ?_⟩
          obtain ⟨_, _, rfl, cell2⟩ := loadValue_ptr_inv_s4u ld580
          cases hin with
          | head c' ra' =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            rw [← hargs.1] at ra'
            have := Bytes.repAddressRef_inj U32.Goldilocks.compatible hsb ra'
            subst this; exact hpm
          | projArg c' sub =>
            have hargs := (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.2
            simp only [List.cons.injEq] at hargs
            exact hpE a (hargs.2.2.1 ▸ sub)
          | _ =>
            rename_i c' _
            exact absurd (Aiur.Value.construct.inj (Option.some.inj (cell2.symm.trans c'))).2.1 (by decide)
        | .other_other_other (ev765 := ev715) (hc782 := hc732) .. =>
          subst hc732
          exact ⟨WrapRelLean.ofExprSemEq (Decl.kexpr_struct_eq_tm_one (tm_to_tableKeyed_s4u hG) hD ev715),
            projPerm_of_kexpr_struct_eq_s4u hG hD ev715⟩
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_dom».obsx ev with
        | .other_n0_other_other (he_vjzsmrqa := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .Let (ev43 := ev43) (hc60 := hc60) .. =>
          subst hc60
          obtain ⟨hw, hp⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev43 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ T T2 xt xt2 rfl hT hT2
          exact ⟨⟨0, T, .zero T, hw⟩, hp⟩
        | .other_n0_n1 (ev_teknbelh := ev105) (hc_mhrqvtgu := hc128) .. =>
          subst hc128
          obtain ⟨hw, hp⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons]; omega) ev105 rfl
            (hgood.sub fun z hz => by simp [hz]) hrc).1 rfl xsm d Γ T T2 xt xt2 rfl hT hT2
          exact ⟨⟨0, T, .zero T, hw⟩, hp⟩
        | .other_n0_other_n1_bind (x_a := xa)
            (ev_teknbelh := ev105) (ev_tyrbnlfr := ev147) (ev_jqflmfnr := ev179)
            (hc_uuoaavue := hc196) .. =>
          subst hc196
          have e1 := ev105.heap_extends
          have e2 := ev147.heap_extends
          obtain ⟨A₁, hhead₁, hc₁, hA₁⟩ := consume_wrapper_one_lean_scoped hwf hallow hlf
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1) (hT.mono e1) ev147
          obtain ⟨⟨k₂, A₂, hs₂, hw₂⟩, hp₂⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev179 rfl
              (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).2.1 rfl xsm d Γ A₁ T2 xa xt2 rfl
              hA₁ (hT2.mono (e1.trans e2))
          exact ⟨⟨k₂ + 1, A₂, .step hhead₁ hc₁ hs₂, hw₂⟩,
            fun a hin => hp₂ a (projIn_mono_s4u (e1.trans e2) hin)⟩
        | .other_other_n1_bind (x_a := xa) (ev121 := ev1) (ev153 := ev2) (hc170 := hc) .. =>
          subst hc
          have e1 := ev1.heap_extends
          obtain ⟨A₁, hhead₁, hc₁, hA₁⟩ := consume_wrapper_one_lean_scoped hwf hallow hlf
            (hgood.sub fun z hz => by simp [hz]) hrc hT ev1
          obtain ⟨⟨k₂, A₂, hs₂, hw₂⟩, hp₂⟩ :=
            (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev2 rfl
              (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).2.1 rfl xsm d Γ A₁ T2 xa xt2 rfl
              hA₁ (hT2.mono e1)
          exact ⟨⟨k₂ + 1, A₂, .step hhead₁ hc₁ hs₂, hw₂⟩,
            fun a hin => hp₂ a (projIn_mono_s4u e1 hin)⟩
        | .other_other_other (ev121 := ev1) (ev_sarmpwvb := ev2) (hc176 := hc) .. =>
          subst hc
          have e1 := ev1.heap_extends
          obtain ⟨hw, hp⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev2 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).1 rfl xsm d Γ T T2 xt xt2 rfl
            (hT.mono e1) (hT2.mono e1)
          exact ⟨⟨0, T, .zero T, hw⟩, fun a hin => hp a (projIn_mono_s4u e1 hin)⟩
      · subst hfn hargs
        match Obs.«KernelCheck::wrap_binder».obs ev with
        | .n1_other (he98 := he) .. | .other (he105 := he) .. =>
          exact absurd (Aiur.Value.field.inj he) one_ne_zero
        | .n1_n1 (m37 := m37) (ev15 := ev15) (ev50 := ev50) (ev76 := ev76) (hc93 := hc93) .. =>
          subst hc93
          have hpw := Decl.pw_eq_one hℓ hℓ2 ev15
          have e1 := ev15.heap_extends
          have e2 := ev50.heap_extends
          obtain ⟨hdom, hpT2⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev50 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono e1)).2.1 rfl xsm d Γ T T2 xt xt2 rfl
            (hT.mono e1) (hT2.mono e1)
          let Γ' := Core.Ghost.extend Γ d (.sort .zero)
          have hB_open : Core.Tm c.κ (d + 1) Γ' m37 0 (B.instantiate1 (.fvar d (.sort .zero))) xb :=
            (hB.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          have hB2_open : Core.Tm (Core.keyOf c.t) (d + 1) Γ' m37 0
              (B2.instantiate1 (.fvar d (.sort .zero))) xb2 :=
            (hB2.mono (e1.trans e2)).open_body (Core.Ghost.extend_at _ _ _) (Core.Ghost.extend_below _ _ _)
          obtain ⟨hw_open, hpB2⟩ := (ih _ _ _ _ _ _ (by simp only [List.length_cons, List.length_append]; omega) ev76 rfl
            (hgood.sub fun z hz => by simp [hz]) (hrc.mono (e1.trans e2))).1 rfl xsm (d + 1) Γ'
            (B.instantiate1 (.fvar d (.sort .zero))) (B2.instantiate1 (.fvar d (.sort .zero)))
            xb xb2 rfl hB_open hB2_open
          have hw_abs := wrapRelLean_abstract1_s4u hw_open d 0
          rw [Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB) hB.looseBVarsBounded,
            Decl.abstract1_instantiate1_cancel (.sort .zero) 0 (Decl.tm_fvarIdxLt hB2) hB2.looseBVarsBounded]
            at hw_abs
          exact ⟨hpw, hdom, hw_abs,
            fun a hin => hpT2 a (projIn_mono_s4u e1 hin),
            fun a hin => hpB2 a (projIn_mono_s4u (e1.trans e2) hin)⟩)

/-- `stagedOver`-compatible `KernelCheck::wrap_rel` soundness at ANY strictness mode `xsm` (no
`[c.TableKeyed]` required), simultaneously certifying `WrapRelLean c.env.find? G D` and
transferring `Core.ProjPermitted c.κ` from `xg` to every `ProjIn` cell of `xd`. -/
theorem wrap_rel_any_mode_spec_scoped {wrapRc xsm : SV} {c : ScopedCtx}
    {Γ : Nat → KExpr} {G D : KExpr} {xg xd : SV}
    {h h' : Heap F} {cs : List (Call F)}
    (hwf : c.t.wf = true) (hallow : ∀ cl, c.allowed cl)
    (hlf : Core.ScopedLoadFacts c) (hgood : Core.CoreGood c cs)
    (hrc : Core.RCRep c.t c.lim h wrapRc)
    (hG : Core.Tm c.κ 0 Γ h 0 G xg) (hD : Core.Tm (Core.keyOf c.t) 0 Γ h 0 D xd)
    (ev : ObsFn W "KernelCheck::wrap_rel" [wrapRc, xsm, xg, xd] h (.field 1) h' cs) :
    WrapRelLean c.env.find? G D ∧
      (∀ a, Core.ProjIn h xd a → Core.ProjPermitted c.κ (ixAddr a)) :=
  (wrap_rel_any_mode_family_scoped (wrapRc := wrapRc) hwf hallow hlf _ _ _ _ _ _ ev rfl hgood hrc).1
    rfl xsm 0 Γ G D xg xd rfl hG hD

/-- Extended `get_ci_rprj_canon_tmExact` that also exposes the `Ingress.RawConvExpr` witness for
`tyV`, enabling `Typing.TmCExact.rekey` from `Core.keyOf t` to any `cS₂.κ` agreeing on used
references and projection heads. -/
theorem get_ci_rprj_canon_tmExact_raw {t : RoleTable} (ht : t.check = .ok ())
    {E : Ixon.Env} {cs : List (Call F)}
    (hnc : ¬ View.HashedCollision { env := E } [] cs) (hbound : Bounded cs)
    {a : Bytes.Address} {addr ptr : SV} {h h' : Heap F}
    (ha : Bytes.RepAddressRef addrTy h a addr)
    (ev : ObsFn Core.W "Ingress::get_ci" [addr] h ptr h' cs)
    {c cb : Ixon.Constant} {p : Ixon.RecursorProj}
    {ms : Array Ixon.MutConst} {rc : Ixon.Recursor}
    (hrec : recordOf E (ixAddr a) = some c) (hinfo : c.info = .rPrj p)
    (hblock : recordOf E p.block = some cb) (hmuts : cb.info = .muts ms)
    (hmem : ms[p.idx.toNat]? = some (.recr rc))
    {ps : List LevelParam} (hlen : ps.length = rc.lvls.toNat)
    (hperm : ps.Perm (List.range ps.length)) {ty₀ : Expr .anon}
    (hty : (exprReader t (fun x => E.blobs.get? x) cb (Ix.Kernel.Reader.recParam ps)
      (blockSelf t p.block ms)).read rc.typ = .ok ty₀)
    (hty_lbb : ty₀.looseBVarsBounded 0 = true) (hty_def : ty₀.allLevelParamsDefined ps = true) :
    ixAddr a = memberAddr p.block p.idx.toNat (.recr rc) ∧
    ps.length < 4294967296 ∧
    ∃ (ty' : Expr .anon) (tyV rulesV blkV : SV) (blobs : List (_root_.Address × ByteArray)),
      loadValue h' ptr = .ok (.construct "KernelTypes::KConstantInfo" "Rec"
        [.field (ps.length : F), tyV, .field (rc.params.toNat : F), .field (rc.indices.toNat : F),
          .field (rc.motives.toNat : F), .field (rc.minors.toNat : F), rulesV,
          Ingress.repBoolField rc.k, Ingress.repBoolField rc.isUnsafe, blkV,
          .field (p.idx.toNat : F)]) ∧
      LoadedReads.canonAnn cb ps ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F)
        rc.typ ty₀ = some ty' ∧
      Annotates ty' ty₀ ∧
      Decl.TmCExact (Core.keyOf t) h' (Core.posOf ps ty') tyV ∧
      Ingress.RawConvExpr cb.refs.toList [] cb.univs.toList cb.sharing.toList blobs h'
        4294967295 rc.typ tyV := by
  obtain ⟨rawBytes, c', hh, haddr, hex, htv, hres⟩ := Ingress.get_ci_block_trace_spec hbound ha ev
  obtain ⟨lc, hget, hdec⟩ := LoadedReads.recordOf_inv hrec
  have hb : rawBytes = lc.rawBytes := Core.load_escape hget hnc rawBytes hh haddr
  have hc : c = c' := by rw [hb, hdec] at hex; exact Except.ok.inj hex
  subst hc
  have haddr' : ixAddr a = memberAddr p.block p.idx.toNat (.recr rc) :=
    haddr.symm.trans (LoadedReads.rprj_canonical rc hex htv hinfo).2
  unfold Ingress.GetCIBlockTraceResult at hres
  rw [hinfo] at hres
  obtain ⟨_, blkBytes, cb', ms', rc', blobs, _, v, hhB, haB, hexB, hcb, hms, hhp, built,
    hld, htr⟩ := hres
  obtain ⟨lcB, hgetB, hdecB⟩ := LoadedReads.recordOf_inv hblock
  have hbB : blkBytes = lcB.rawBytes := Core.load_escape hgetB hnc blkBytes hhB haB
  have hcB : cb = cb' := by rw [hbB, hdecB] at hexB; exact Except.ok.inj hexB
  subst hcB
  have hmsEq : ms = ms' := Ixon.ConstantInfo.muts.inj (hmuts.symm.trans hcb)
  subst hmsEq
  have hms' : ms[p.idx.toNat]? = some (.recr rc') := by rw [← Array.getElem?_toList]; exact hms
  have hrEq : rc = rc' := Ixon.MutConst.recr.inj (Option.some.inj (hmem.symm.trans hms'))
  subst hrEq
  obtain ⟨hlvls, _, _, _, _, _, tyPtr, rulesPtr, blkPtr, _, planT, _, _, hv, rty, hpT, hlT, _⟩ := htr
  subst hv
  have hps : ps.length < 4294967296 := by rw [hlen]; exact hlvls
  have hagree := LoadedReads.blobReadAgreement_of_noCollision hnc hhp t
  have hself_nil : ∀ i x m k, ([] : List _root_.Address)[i]? = some x →
      (blockSelf t p.block ms) i = some m → m = .ok k → k = Core.keyOf t x :=
    fun _ _ _ _ hx => by simp at hx
  have hread' : (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E.blobs.get? x))
      cb (Ix.Kernel.Reader.recParam ps) (blockSelf t p.block ms)).read rc.typ = .ok ty₀ := hty
  obtain ⟨ty', hannT, htmEx, htrace⟩ :=
    rty.toTmCExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := ps) hperm hps
      (LoadedReads.readCtx_keyAt_inv ht (fun x => E.blobs.get? x)) hself_nil hagree
      hread' hty_lbb hty_def
  have htr0 := htrace planT hlT []
  rw [List.append_nil] at htr0
  have hcan : LoadedReads.canonAnn cb ps ((Ingress.mutsRootOffset ms.toList p.idx.toNat : Nat) : F)
      rc.typ ty₀ = some ty' := by
    unfold LoadedReads.canonAnn; rw [LoadedReads.canonTree_eq built, hpT]
    simp only [Option.bind_some, htr0, Option.map_some]
  refine ⟨haddr', hps, ty', tyPtr, rulesPtr, blkPtr, blobs, ?_, hcan, hannT, htmEx, rty⟩
  rw [hlen]; exact hld

private theorem hasFvar_false_of_fvarsBelow0_s4u : ∀ (e : Expr .anon), e.fvarsBelow 0 → e.hasFvar = false
  | .bvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .fvar _ _, h => by simp [Expr.fvarsBelow] at h
  | .app a b, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0_s4u a h.1, hasFvar_false_of_fvarsBelow0_s4u b h.2]
  | .lam t b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0_s4u t h.1, hasFvar_false_of_fvarsBelow0_s4u b h.2]
  | .forallE t b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0_s4u t h.1, hasFvar_false_of_fvarsBelow0_s4u b h.2]
  | .letE t v b _, h => by
    simp [Expr.hasFvar, hasFvar_false_of_fvarsBelow0_s4u t h.1, hasFvar_false_of_fvarsBelow0_s4u v h.2.1,
      hasFvar_false_of_fvarsBelow0_s4u b h.2.2]
  | .proj _ _ e, h => hasFvar_false_of_fvarsBelow0_s4u e h

private theorem annotates_forallE_inv_s4u {e' t b : Expr .anon} {m : BinderMeta}
    (h : Annotates e' (.forallE t b m)) : ∃ t' b' m', e' = .forallE t' b' m' := by
  cases h with
  | forallE => exact ⟨_, _, _, rfl⟩

/-- `stagedOver`-compatible `scopedRecSlot_header_closure` (no `[cS₂.TableKeyed]` required):
rekeys `Decl.TmCExact (Core.keyOf cS₂.t)` to `Decl.TmCExact cS₂.κ` using `hκ_find` on used
references of `crb` and `hprjPerm` on projection-head references of `r.typ`. -/
theorem scopedRecSlot_header_closure_scoped
    {cS₂ : ScopedCtx}
    {calls : List (Call F)} {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {es : List Eliminator}
    {rc block recBlock originals flat own family count np bnl off : SV}
    {hStart hEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {r : Ixon.Recursor} {el : Eliminator} {rcS : RecShape .anon}
    (ht : cS₂.t.check = .ok ())
    (hκ_find : ∀ a ci, cS₂.env.find? (Core.keyOf cS₂.t a) = some ci → cS₂.κ a = Core.keyOf cS₂.t a)
    (husedRec : ∀ x, Ingress.RefUsed crb.refs.toList crb.sharing.toList r.typ x →
      ∃ ci, cS₂.env.find? (Core.keyOf cS₂.t x) = some ci)
    (hprjPerm : ∀ x, PrjUsedS4U crb.refs.toList crb.sharing.toList r.typ x →
      Core.ProjPermitted cS₂.κ x)
    (hrecRb : recordOf cS₂.E rb = some crb)
    (hrecAtRb : Ix.Cert.recordAt cS₂.E rb = some crb)
    (hmuts : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hprojRec : recordOf cS₂.E (memberAddr rb j (.recr r)) = some (memberProjection rb j (.recr r)))
    (hesJ : es[j]? = some el)
    (hrcS_ty : rcS.cvR.type = el.type)
    (hrcS_lps : rcS.cvR.levelParams = el.params)
    (hlen : el.params.length = r.lvls.toNat)
    (hperm : el.params.Perm (List.range el.params.length))
    (hj64 : j < UInt64.size)
    (hreadTy : (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
      (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type)
    (hbd : el.type.looseBVarsBounded 0 = true)
    (hdef : el.type.allLevelParamsDefined el.params = true)
    (hnfv : el.type.hasFvar = false)
    (hisPi : ∃ dom body bm, el.type = .forallE dom body bm)
    (huniq : ∀ j' el', es[j']? = some el' → el'.type = el.type → j' = j)
    (hslotAddr : ixAddr slotAddr = memberAddr rb j (.recr r))
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    (hrcStart : Core.RCRep cS₂.t cS₂.lim hStart rc)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hslot : ScopedRecSlotFacts calls rc block recBlock originals flat own family count np bnl off
      j slotAddr hStart hEnd) :
    ∃ tyA : Expr .anon,
      LoadedReads.canonAnn crb el.params ((Ingress.mutsRootOffset rs.toList j : Nat) : F)
        r.typ el.type = some tyA ∧
      Annotates tyA el.type ∧
      rcS.cvR.levelParams.length < 4294967296 ∧
      rcS.cvR.type.looseBVarsBounded 0 = true ∧
      rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
      canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
      tyA.constsResolve cS₂.env = true ∧
      (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
      ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
        Bytes.RepAddressRef addrTy h slotAddr ptr →
        (∀ cl ∈ csCi, cl ∈ calls) →
        ObsFn Obs.W "Ingress::get_ci" [ptr] h x m₁ csCi →
        loadValue m₁ x = .ok ci →
        ci = .construct "KernelTypes::KConstantInfo" "Rec"
          [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
        nl' = .field (rcS.cvR.levelParams.length : F) ∧
        ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
  have hj64_eq : j.toUInt64.toNat = j := by
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hj64
  have hrekeyRaw : ∀ {blobs h' tyV E},
      Ingress.RawConvExpr crb.refs.toList [] crb.univs.toList crb.sharing.toList blobs h'
        4294967295 r.typ tyV →
      Decl.TmCExact (Core.keyOf cS₂.t) h' E tyV →
      Decl.TmCExact cS₂.κ h' E tyV := fun rty htm =>
    Typing.TmCExact.rekey htm
      (fun a hin => by
        rcases rty.addrIn_used a hin with href | hrec
        · obtain ⟨ci, hci⟩ := husedRec (ixAddr a) href
          exact hκ_find (ixAddr a) ci hci
        · cases hrec)
      (fun a hpin _ => hprjPerm (ixAddr a) (rawConvExpr_projIn_prjUsed rty a hpin))
  obtain ⟨ptr0, x0, h0, m₁0, m₂0, _, _, _, _, _, _, ci0, nl0, ty0, ni0, nmin0, rules0, owner0,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, csCi0,
    ext0, ha0, hsub0, evCi0, hld0, hci0, hhdr0, _⟩ := hslot
  have hgood0 : Core.CoreGood cS₂ csCi0 := hgood.sub hsub0
  have hrec0 : recordOf cS₂.E (ixAddr slotAddr) = some (memberProjection rb j (.recr r)) := by
    rw [hslotAddr]; exact hprojRec
  obtain ⟨_, hnlLt, tyA, tyV0, rulesV0, blkV0, blobs0, hld0', hcan, hann, htmEx0, rty0⟩ :=
    get_ci_rprj_canon_tmExact_raw ht hgood0.noCollision hgood0.bounded ha0 evCi0
      hrec0 rfl hrecRb hmuts (by rw [hj64_eq]; exact hrsJ) hlen hperm hreadTy hbd hdef
  rw [hj64_eq] at hcan
  have hciEq0 := Except.ok.inj (hld0.symm.trans hld0')
  rw [hci0] at hciEq0
  have hf0 := (Aiur.Value.construct.inj hciEq0).2.2
  simp only [List.cons.injEq] at hf0
  obtain ⟨hnl0Eq, hty0Eq, _⟩ := hf0
  subst hnl0Eq hty0Eq
  have hannR : rulesJ.annot cS₂.env 0 el.type tyA := Decl.annot_of_annotates hann hnfv hbd 0
  have hpinEq : canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA := by
    rw [hrcS_ty]
    exact canonRecAnnPin_eq_at hrecAtRb hmuts hrsJ hesJ hannR hcan huniq
  have hnfvA : tyA.hasFvar = false :=
    hasFvar_false_of_fvarsBelow0_s4u tyA
      (Ix.Kernel.Model.annot_wscoped hannR (Expr.WScoped.of_not_hasFvar hnfv)).fvarsBelow
  have htyShape0 : ∀ nl'' ty'' ni'' nmin'' rules'' owner'',
      ci0 = .construct "KernelTypes::KConstantInfo" "Rec"
        [nl'', ty'', np, ni'', count, nmin'', rules'', .field 0, .field 0, owner'', .field (j : F)] →
      nl'' = .field (el.params.length : F) ∧ ty'' = ty0 := by
    intro nl'' ty'' ni'' nmin'' rules'' owner'' heq
    have hf := (Aiur.Value.construct.inj (hci0.symm.trans heq)).2.2
    simp only [List.cons.injEq] at hf
    exact ⟨hf.1.symm, hf.2.1.symm⟩
  have htmEx0' : Decl.TmExact cS₂.κ 0 (fun _ => .sort .zero) m₁0 0 (Core.posOf el.params tyA) ty0 :=
    (hrekeyRaw rty0 htmEx0) 0 (fun _ => .sort .zero)
  obtain ⟨_, stype0, _, hinf0, _⟩ :=
    scopedHeader_sort_rulesJ_perm hnlLt hperm hnfvA hstore hthm har
      (hrcStart.mono (ext0.trans evCi0.heap_extends)) hef hlf hgood hhdr0 htyShape0 htmEx0'
  have hresA : tyA.constsResolve cS₂.env = true := Decl.infer_constsResolve hinf0 hstore hnfvA
  have hisSortOrPi : isSortOrPi tyA = true := by
    obtain ⟨dom, body, bm, hpi⟩ := hisPi
    rw [hpi] at hann
    obtain ⟨_, _, _, rfl⟩ := annotates_forallE_inv_s4u hann
    rfl
  have hsortAll : ∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u := by
    intro s hs
    obtain ⟨u, rfl⟩ := Infer.sort_of_sortOrPi hs hisSortOrPi
    exact ⟨u, Red.refl⟩
  refine ⟨tyA, hcan, hann, by rw [hrcS_lps]; exact hnlLt, by rw [hrcS_ty]; exact hbd,
    by rw [hrcS_ty, hrcS_lps]; exact hdef, hpinEq, hresA, hsortAll, ?_⟩
  intro ptr x h m₁ ci nl' ty ni nmin rules owner csCi haH hsubH evCi hldH hciH
  have hgoodH : Core.CoreGood cS₂ csCi := hgood.sub hsubH
  obtain ⟨_, _, tyA', tyV', _, _, blobs', hld', hcan', _, htmEx', rty'⟩ :=
    get_ci_rprj_canon_tmExact_raw ht hgoodH.noCollision hgoodH.bounded haH evCi
      hrec0 rfl hrecRb hmuts (by rw [hj64_eq]; exact hrsJ) hlen hperm hreadTy hbd hdef
  rw [hj64_eq] at hcan'
  have htyAEq : tyA' = tyA := Option.some.inj (hcan'.symm.trans hcan)
  subst htyAEq
  have hciEq' := Except.ok.inj (hldH.symm.trans hld')
  rw [hciH] at hciEq'
  have hf' := (Aiur.Value.construct.inj hciEq').2.2
  simp only [List.cons.injEq] at hf'
  refine ⟨by rw [hrcS_lps]; exact hf'.1, fun _ => .sort .zero, ?_⟩
  rw [hrcS_lps, hf'.2.1]
  exact (hrekeyRaw rty' htmEx') 0 (fun _ => .sort .zero)

private theorem evalBinOp_add_nat_s4u {a b : Nat} {v : SV}
    (hop : evalBinOp .add (.field (a : F)) (.field (b : F)) = .ok v) :
    v = .field ((a + b : Nat) : F) := by
  simp only [evalBinOp, Except.ok.injEq] at hop
  rw [← hop]; push_cast; rfl

private theorem stripPis_eq_of_eraseMeta_s4u :
    ∀ (n : Nat) {a b : Expr .anon} {bsa : List (Expr .anon × BinderMeta)} {ra : Expr .anon},
      a.eraseMeta = b.eraseMeta →
      a.stripPis n = some (bsa, ra) →
      ∃ bsb rb, b.stripPis n = some (bsb, rb) ∧ ra.eraseMeta = rb.eraseMeta
  | 0, a, b, bsa, ra, hem, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨[], b, rfl, hem⟩
  | n + 1, .forallE ta ba ma, b, bsa, ra, hem, h => by
    cases b with
    | forallE tb bb mb =>
      simp only [Expr.eraseMeta, Expr.forallE.injEq] at hem
      simp only [Expr.stripPis, Option.map_eq_some_iff] at h
      obtain ⟨⟨bsa', ra'⟩, hst, hmk⟩ := h
      simp only [Prod.mk.injEq] at hmk; obtain ⟨rfl, rfl⟩ := hmk
      obtain ⟨bsb', rb', hstB, hemB⟩ := stripPis_eq_of_eraseMeta_s4u n hem.2.1 hst
      exact ⟨(tb, mb) :: bsb', rb', by simp [Expr.stripPis, hstB], hemB⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.eraseMeta] at hem
  | _ + 1, .bvar _, _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, _, h | _ + 1, .sort _, _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, _, h | _ + 1, .app _ _, _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, _, h | _ + 1, .lit _, _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, _, h => by
    simp [Expr.stripPis] at h

private theorem getAppFn_bvar_of_eraseMeta_s4u {a b : Expr .anon} {k : Nat}
    (hem : a.eraseMeta = b.eraseMeta) (hfn : a.getAppFn = .bvar k) :
    b.getAppFn = .bvar k := by
  induction a generalizing b with
  | app f x ihf _ =>
    cases b with
    | app f' x' => simp only [Expr.eraseMeta, Expr.app.injEq] at hem; exact ihf (b := f') hem.1 hfn
    | _ => simp [Expr.eraseMeta] at hem
  | bvar i =>
    cases b with
    | bvar j => simp only [Expr.eraseMeta, Expr.bvar.injEq] at hem; subst hem; exact hfn
    | _ => simp [Expr.eraseMeta] at hem
  | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Expr.getAppFn] at hfn

private theorem stripPis_posOf_inv_s4u {ps : List LevelParam} :
    ∀ (n : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {r : Expr .anon},
      (Core.posOf ps e).stripPis n = some (bs, r) →
      ∃ bs' r', e.stripPis n = some (bs', r') ∧ r = Core.posOf ps r'
  | 0, e, bs, r, h => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h; exact ⟨[], e, rfl, rfl⟩
  | n + 1, .forallE t b bm, bs, r, h => by
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs1, r1⟩, hst, hmk⟩ := h
    simp only [Prod.mk.injEq] at hmk; obtain ⟨rfl, rfl⟩ := hmk
    obtain ⟨bs', r', hst', hr'⟩ := stripPis_posOf_inv_s4u n (e := b) hst
    exact ⟨(t, bm) :: bs', r', by simp [Expr.stripPis, hst'], hr'⟩
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Core.posOf, Expr.instantiateLevelParams, Expr.stripPis] at h

private theorem getAppFn_bvar_of_posOf_s4u {ps : List LevelParam} {e : Expr .anon} {k : Nat}
    (hfn : (Core.posOf ps e).getAppFn = .bvar k) : e.getAppFn = .bvar k := by
  induction e with
  | app f a ihf _ =>
    simp only [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] at hfn ⊢; exact ihf hfn
  | bvar i => simpa [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] using hfn
  | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
    simp [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] at hfn

private theorem stripPis_nonForall_add_none_s4u :
    ∀ (n k : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {r : Expr .anon},
      0 < k → e.stripPis n = some (bs, r) → (∀ t b m, r ≠ .forallE t b m) →
      e.stripPis (n + k) = none
  | 0, k, e, bs, r, hk, h, hnf => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    cases k with
    | zero => omega
    | succ _ =>
      cases e with
      | forallE t b m => exact absurd rfl (hnf t b m)
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ => rfl
  | n + 1, k, .forallE t b m, bs, r, hk, h, hnf => by
    simp only [Expr.stripPis, Option.map_eq_some_iff] at h
    obtain ⟨⟨bs', r'⟩, hst, hmk⟩ := h
    simp only [Prod.mk.injEq] at hmk; obtain ⟨_, rfl⟩ := hmk
    have hnone := stripPis_nonForall_add_none_s4u n k hk hst hnf
    rw [show n + 1 + k = (n + k) + 1 by omega]; simp [Expr.stripPis, hnone]
  | _ + 1, _, .bvar _, _, _, _, h, _ | _ + 1, _, .fvar _ _, _, _, _, h, _
  | _ + 1, _, .sort _, _, _, _, h, _ | _ + 1, _, .const _ _, _, _, _, h, _
  | _ + 1, _, .app _ _, _, _, _, h, _ | _ + 1, _, .lam _ _ _, _, _, _, h, _
  | _ + 1, _, .letE _ _ _ _, _, _, _, h, _ | _ + 1, _, .lit _, _, _, _, h, _
  | _ + 1, _, .proj _ _ _, _, _, _, h, _ => by simp [Expr.stripPis] at h

private theorem getAppFn_bvar_ne_forallE_s4u {e : Expr .anon} {k : Nat}
    (h : e.getAppFn = .bvar k) : ∀ t b m, e ≠ .forallE t b m := by
  intro t b m heq; subst heq; simp [Expr.getAppFn] at h

private theorem slot_motive_bounds_s4u
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {rb : _root_.Address} {crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {clean ptrBlk locator originals flat own family count np bnl off : SV}
    {hStart hFamEnd : Heap F} {j : Nat} {slotAddr : ByteAddr}
    {r : Ixon.Recursor} {ps : List LevelParam} {tyId tyPs : Expr .anon}
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ())
    (hrecRb : recordOf E₀ rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hrsJ : rs[j]? = some (.recr r))
    (hrsSmall : rs.size < 2 ^ 39)
    (hcount : count = .field (rs.size : F))
    (hmemRb : recordOf E₀ (memberAddr rb j (.recr r)) = some (memberProjection rb j (.recr r)))
    (haddrJ : ixAddr slotAddr = memberAddr rb j (.recr r))
    (hlenPs : ps.length = r.lvls.toNat)
    (hpermPs : ps.Perm (List.range ps.length))
    (hreadId : (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyId)
    (hreadPs : (exprReader t (fun x => E₀.blobs.get? x) crb (Ix.Kernel.Reader.recParam ps)
      (blockSelf t rb rs)).read r.typ = .ok tyPs)
    (hslot : ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
      j slotAddr hStart hFamEnd) :
    r.params.toNat < 72057594037927936 ∧
    r.motives.toNat = rs.size ∧
    np = .field (r.params.toNat : F) ∧
    tyPs.looseBVarsBounded 0 = true ∧
    tyPs.allLevelParamsDefined ps = true ∧
    (∃ bs concl,
      tyPs.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1) =
        some (bs, concl) ∧
      concl.getAppFn = .bvar (r.motives.toNat + r.minors.toNat + r.indices.toNat - j)) := by
  have hjLt : j < rs.size := (Array.getElem?_eq_some_iff.mp hrsJ).1
  have hjU64 : j.toUInt64.toNat = j := by rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨ptr, x, h, m₁, m₂, _, _, _, _, _, _, ci, nlV, tyV, niV, nminV, rulesV, ownerV,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    csCi, csHdr, _, _, _, haddr, hsubCi, evCi, hldCi, hciEq, hsubHdr, ⟨rHdr, evHdr⟩, _⟩ := hslot
  have hrecJ : recordOf E₀ (ixAddr slotAddr) = some (memberProjection rb j (.recr r)) := by
    rw [haddrJ]; exact hmemRb
  have hbdCi := RomBound.bounded_mono hbound hsubCi
  have hncCi : ¬ View.HashedCollision { env := E₀ } [] csCi := fun hc =>
    hnc (Claim.hashedCollision_mono hsubCi hc)
  obtain ⟨_, dataCi, cCi, _, hhCi, hkeyCi, hdeCi, _, _, hhpCi, hrawCi⟩ :=
    Ingress.get_ci_spec hbdCi haddr evCi
  have hcCiEq : cCi = memberProjection rb j (.recr r) :=
    hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecJ)
      (Core.hashed_mono hsubCi hhCi) hkeyCi hdeCi
  subst cCi
  simp only [Ingress.GetCIRawResult, memberProjection] at hrawCi
  obtain ⟨_, payB, cB, msB, rB, vB, inB, keyB, deB, _, infB, memB, actB, repB⟩ := hrawCi
  have hcBEq := hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrecRb)
    (Core.hashed_mono hsubCi inB) keyB deB
  subst cB
  have hmsBEq := Ixon.ConstantInfo.muts.inj (infB.symm.trans hmutsRb)
  subst msB
  rw [hjU64, Array.getElem?_toList, hrsJ] at memB
  have hrBEq := Ixon.MutConst.recr.inj (Option.some.inj memB)
  subst rB
  have hvBEq := Except.ok.inj (actB.symm.trans hldCi)
  subst vB
  obtain ⟨hrLvls, hrParams, hrIndices, hrMotives, hrMinors, _, tyPtrB, _, _, _, _, _, hshB, hrawTyB, _⟩ := repB
  rw [hciEq] at hshB
  have hfB := (Aiur.Value.construct.inj hshB).2.2
  simp only [List.cons.injEq] at hfB
  obtain ⟨rfl, rfl, hnpEq, rfl, hcntEq, rfl, _⟩ := hfB
  have hmotEqSize : r.motives.toNat = rs.size := by
    have hfeq : (r.motives.toNat : F) = (rs.size : F) := Aiur.Value.field.inj (hcntEq.symm.trans hcount)
    have hv := congrArg ZMod.val hfeq
    rw [ZMod.val_natCast_of_lt (by omega : r.motives.toNat < 18446744069414584321),
        ZMod.val_natCast_of_lt (by omega : rs.size < 18446744069414584321)] at hv
    exact hv
  match Obs.«KernelModeled::check_generated_header».obs evHdr with
  | .run (m_szntdslr := hPreScope) (hv_zoyjsilb := shapeH) (ev_fwmeaddx := ownerEqH) (ev_szazyqwh := fromAddrH)
      (ev_tafvrboq := targetEqH) (heq_zznrrnfa := rpEqH) (heq_japapzov := nmotEqH)
      (op_kuqwcmna := opM1) (op_uhdhqpup := opM2) (op_tgmrqnuk := opM3) (op_hhjvfdnb := opM4)
      (op_loulnedk := opM5) (ev_iiwjbhsh := evMotive) (ev_fsttmrab := evCarriers)
      (ev_wpzdvuuy := evScope) (hc_sgljalbe := hcsHdr) .. =>
    have hfH := (Aiur.Value.construct.inj (hciEq.symm.trans shapeH)).2.2
    simp only [List.cons.injEq] at hfH
    obtain ⟨hnlH, htyH, hrpH, hniH, hnmotH, hnminH, _⟩ := hfH
    rw [← hnlH, ← htyH] at evScope
    have hcallScope : (⟨"KernelCheck::validate_expr_well_scoped",
        [tyV, .field 0, .field (r.lvls.toNat : F)], hPreScope⟩ : Call F) ∈ calls :=
      hsubHdr _ (by rw [hcsHdr, ← hnlH, ← htyH]; simp)
    have extScope : Heap.Extends m₁ _ :=
      ownerEqH.heap_extends.trans <| fromAddrH.heap_extends.trans <| targetEqH.heap_extends.trans <|
        evMotive.heap_extends.trans evCarriers.heap_extends
    obtain ⟨_, hbdId, hdefId⟩ :=
      Assembly.validate_expr_well_scoped_spec hbound hrLvls hrawTyB extScope hreadId evScope hcallScope
    obtain ⟨hbdPs, hdefPs⟩ := read_recParam_bounds hreadPs hreadId hbdId (hlenPs ▸ hdefId)
    have hagree := LoadedReads.blobReadAgreement_of_noCollision hncCi hhpCi t
    have hself_nil : ∀ i x m k, ([] : List _root_.Address)[i]? = some x →
        (blockSelf t rb rs) i = some m → m = .ok k → k = Core.keyOf t x :=
      fun _ _ _ _ hx => by simp at hx
    obtain ⟨hctxEq, htblEq⟩ := Ingress.memberReader_mk'_eq (readCtx t (fun x => E₀.blobs.get? x))
      crb (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)
    have hreadPs' : Ix.Kernel.Reader.convExpr
        (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) crb
          (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)).ecx
        (Ingress.buildShareTbl
          (Ix.Kernel.Reader.MemberReader.mk' (readCtx t (fun x => E₀.blobs.get? x)) crb
            (Ix.Kernel.Reader.recParam ps) (blockSelf t rb rs)).ecx
          (crb.sharing.toList.take crb.sharing.toList.length)) r.typ = .ok tyPs := by
      unfold exprReader Ix.Kernel.Reader.MemberReader.read at hreadPs
      rw [hctxEq, htblEq, ← List.take_length (l := crb.sharing.toList)] at hreadPs
      simpa only [hctxEq] using hreadPs
    obtain ⟨R', E', _, hrepAll, _, htraceR⟩ :=
      hrawTyB.toRawTmExactTrace_of_blobAgreement (κ := Core.keyOf t) (ps := ps)
        hpermPs (hlenPs ▸ hrLvls) (by rw [hctxEq]) (by rw [hctxEq])
        (by rw [hctxEq]; exact LoadedReads.readCtx_keyAt_inv ht (fun x => E₀.blobs.get? x))
        hself_nil (by rw [hctxEq]; exact hagree)
        (Nat.le_refl _) (Nat.min_le_right _ _) hreadPs' hbdPs hdefPs
    have hRawM1 : Decl.RawTmExact (Core.keyOf t) 0 (fun _ => .sort .zero) m₁ 0
        (Core.posOf ps R') (Core.posOf ps E') tyV := hrepAll 0 (fun _ => .sort .zero)
    obtain ⟨plan, hplan⟩ := binderPlan hRawM1
    have htr0 := htraceR plan hplan []
    rw [List.append_nil] at htr0
    have hRem : R'.eraseMeta = tyPs.eraseMeta := Ingress.applyRawBinderTrace_eraseMeta tyPs htr0
    have extMot : Heap.Extends m₁ _ :=
      ownerEqH.heap_extends.trans (fromAddrH.heap_extends.trans targetEqH.heap_extends)
    rw [← htyH] at evMotive
    rw [hnpEq] at opM1 opM5
    rw [← hnmotH, hcntEq] at opM1
    rw [← hnminH] at opM2
    rw [← hniH] at opM3
    have hm1 := evalBinOp_add_nat_s4u opM1; rw [hm1] at opM2
    have hm2 := evalBinOp_add_nat_s4u opM2; rw [hm2] at opM3
    have hm3 := evalBinOp_add_nat_s4u opM3; rw [hm3] at opM4
    have hm4 := evalBinOp_add_nat_s4u (b := 1) opM4; rw [hm4] at evMotive
    have hm5 := evalBinOp_add_nat_s4u opM5; rw [hm5] at evMotive
    obtain ⟨rbsP, rconclP, hstRP, hfnRP⟩ := check_rec_motive_rawTm_spec
      (by omega) (by omega) (by omega) (hRawM1.toRawTm.mono extMot) evMotive
    obtain ⟨rbs, rconcl, hstR, hrP_eq⟩ := stripPis_posOf_inv_s4u _ hstRP
    rw [hrP_eq] at hfnRP
    have hfnR := getAppFn_bvar_of_posOf_s4u hfnRP
    obtain ⟨bs, concl, hstTy, hemConcl⟩ := stripPis_eq_of_eraseMeta_s4u _ hRem hstR
    have hfnTy := getAppFn_bvar_of_eraseMeta_s4u hemConcl hfnR
    have hsubEq :
        r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1 - 1 -
          (r.params.toNat + j) =
        r.motives.toNat + r.minors.toNat + r.indices.toNat - j := by omega
    rw [hsubEq] at hfnTy
    exact ⟨hrParams, hmotEqSize, hnpEq, hbdPs, hdefPs, bs, concl, hstTy, hfnTy⟩

/-- `stagedOver`-compatible `ordinaryStage4_slotHeader_final` (no `[cS₂.TableKeyed]` required):
constructs `tyAs` and discharges every slot's `ScopedHeaderFacts`, `canonRecAnnPin = some tyA`,
`constsResolve`, `infer → sort`, and `Decl.TmExact cS₂.κ` using `hκ_find`, `husedRec`, and
`hprjPerm`. -/
theorem ordinaryStage4_slotHeader_scoped
    {calls csFam : List (Call F)} {cS₂ : ScopedCtx}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    {p : BlockShape .anon} {es : List Eliminator}
    (hS : LoadedReads.RunStore calls cS₂.E)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := cS₂.E } [] calls)
    (ht : cS₂.t.check = .ok ())
    (hκ_find : ∀ a ci, cS₂.env.find? (Core.keyOf cS₂.t a) = some ci → cS₂.κ a = Core.keyOf cS₂.t a)
    (husedRec : ∀ (j : Nat) (r : Ixon.Recursor), rs[j]? = some (Ixon.MutConst.recr r) →
      ∀ x, Ingress.RefUsed crb.refs.toList crb.sharing.toList r.typ x →
        ∃ ci, cS₂.env.find? (Core.keyOf cS₂.t x) = some ci)
    (hprjPerm : ∀ (j : Nat) (r : Ixon.Recursor), rs[j]? = some (Ixon.MutConst.recr r) →
      ∀ x, PrjUsedS4U crb.refs.toList crb.sharing.toList r.typ x →
        Core.ProjPermitted cS₂.κ x)
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep cS₂.t cS₂.lim hMid rcBlk)
    (hrecA : recordOf cS₂.E A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf cS₂.E rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hmemRb : ∀ i m, rs[i]? = some m → recordOf cS₂.E (memberAddr rb i m) = some (memberProjection rb i m))
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam)
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hpRecsLen : p.recs.length = rs.size)
    (hesLen : es.length = rs.size)
    (hslotData : ∀ (j : Nat) (rcS : RecShape .anon) (el : Eliminator),
      p.recs[j]? = some rcS → es[j]? = some el →
      ∃ r tyId,
        rs[j]? = some (.recr r) ∧
        rcS.cvR.type = el.type ∧
        rcS.cvR.levelParams = el.params ∧
        el.params.length = r.lvls.toNat ∧
        el.params.Perm (List.range el.params.length) ∧
        el.type.hasFvar = false ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb id (blockSelf cS₂.t rb rs)).read r.typ = .ok tyId ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
          (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type) :
    ∃ (clean originals flat own family count np bnl off : SV) (hStart : Heap F)
      (xsRec : List ByteAddr) (tyAs : List (Expr .anon)),
      Core.RCRep cS₂.t cS₂.lim hStart clean ∧
      xsRec.length = rs.size ∧
      p.recs.length = tyAs.length ∧
      (∀ (j : Nat) (slotAddr : ByteAddr),
        xsRec[j]? = some slotAddr →
        ScopedRecSlotGenFacts calls clean ptrBlk locator originals flat own family count np bnl off
          j slotAddr hStart hFamEnd) ∧
      (∀ (j : Nat) (slotAddr : ByteAddr) (rcS : RecShape .anon) (tyA : Expr .anon),
        xsRec[j]? = some slotAddr →
        p.recs[j]? = some rcS →
        tyAs[j]? = some tyA →
        rcS.cvR.levelParams.length < 4294967296 ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve cS₂.env = true ∧
        (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
        ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
          Bytes.RepAddressRef addrTy h slotAddr ptr →
          (∀ cl ∈ csCi, cl ∈ calls) →
          ObsFn W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j : F)] →
          nl' = .field (rcS.cvR.levelParams.length : F) ∧
          ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty) := by
  obtain ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, origs, auxs,
    hrcClean, hxsLen, hrsSmall, hcount, hxsNames, _, _, _, _, _, hslots⟩ :=
    check_family_slots_and_entries hS hbound hsubFam hownerRef hrecRef hownerEq hrecEq hrcRep
      hrecA hmutsA honlyI hrecRb hmutsRb obsFam
  have hrecAtRb : Ix.Cert.recordAt cS₂.E rb = some crb :=
    (hS.recordOf_eq_recordAt rb).symm.trans hrecRb
  have hallMotive : ∀ (j : Nat) (hj : j < rs.size),
      let rcS := p.recs[j]'(hpRecsLen.symm ▸ hj)
      let el := es[j]'(hesLen.symm ▸ hj)
      ∃ r,
        rs[j]? = some (.recr r) ∧
        rcS.cvR.type = el.type ∧
        rcS.cvR.levelParams = el.params ∧
        el.params.length = r.lvls.toNat ∧
        el.params.Perm (List.range el.params.length) ∧
        el.type.hasFvar = false ∧
        (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
          (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type ∧
        r.params.toNat < 72057594037927936 ∧
        r.motives.toNat = rs.size ∧
        np = .field (r.params.toNat : F) ∧
        el.type.looseBVarsBounded 0 = true ∧
        el.type.allLevelParamsDefined el.params = true ∧
        (∃ bs concl,
          el.type.stripPis (r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat + 1) =
            some (bs, concl) ∧
          concl.getAppFn = .bvar (r.motives.toNat + r.minors.toNat + r.indices.toNat - j)) := by
    intro j hj; dsimp only
    obtain ⟨r, tyId, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadId, hreadPs⟩ :=
      hslotData j _ _ (List.getElem?_eq_getElem (hpRecsLen.symm ▸ hj))
        (List.getElem?_eq_getElem (hesLen.symm ▸ hj))
    have hjXs : j < xsRec.length := hxsLen.symm ▸ hj
    have haddrJ : ixAddr (xsRec[j]'hjXs) = memberAddr rb j (.recr r) := by
      have h1 := congrArg (fun l => l[j]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨hrParams, hmotEq, hnpEq, hbdPs, hdefPs, hmotPins⟩ :=
      slot_motive_bounds_s4u hS hbound hnc ht hrecRb hmutsRb hrsJ hrsSmall hcount
        (hmemRb j (.recr r) hrsJ) haddrJ hlenPs hpermPs hreadId hreadPs
        (hslots j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs))
    exact ⟨r, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadPs, hrParams, hmotEq, hnpEq,
      hbdPs, hdefPs, hmotPins⟩
  have huniqueAll : ∀ (j₁ j₂ : Nat) (el₁ el₂ : Eliminator),
      es[j₁]? = some el₁ → es[j₂]? = some el₂ → el₁.type = el₂.type → j₁ = j₂ := by
    intro j₁ j₂ el₁ el₂ he1 he2 htyEq
    have hj1 : j₁ < rs.size := hesLen ▸ (List.getElem?_eq_some_iff.mp he1).1
    have hj2 : j₂ < rs.size := hesLen ▸ (List.getElem?_eq_some_iff.mp he2).1
    have hel1 : el₁ = es[j₁]'(hesLen.symm ▸ hj1) :=
      Option.some.inj (he1.symm.trans (List.getElem?_eq_getElem (hesLen.symm ▸ hj1)))
    have hel2 : el₂ = es[j₂]'(hesLen.symm ▸ hj2) :=
      Option.some.inj (he2.symm.trans (List.getElem?_eq_getElem (hesLen.symm ▸ hj2)))
    subst hel1 hel2
    obtain ⟨r₁, _, _, _, _, _, _, _, hp1, hm1, hnp1, _, _, ⟨bs1, c1, hst1, hfn1⟩⟩ := hallMotive j₁ hj1
    obtain ⟨r₂, _, _, _, _, _, _, _, hp2, hm2, hnp2, _, _, ⟨bs2, c2, hst2, hfn2⟩⟩ := hallMotive j₂ hj2
    rw [← htyEq] at hst2
    set d1 := r₁.params.toNat + r₁.motives.toNat + r₁.minors.toNat + r₁.indices.toNat + 1
    set d2 := r₂.params.toNat + r₂.motives.toNat + r₂.minors.toNat + r₂.indices.toNat + 1
    have hdEq : d1 = d2 := by
      rcases Nat.lt_trichotomy d1 d2 with hlt | heq | hgt
      · have hnone := stripPis_nonForall_add_none_s4u d1 (d2 - d1) (by omega) hst1
          (getAppFn_bvar_ne_forallE_s4u hfn1)
        rw [show d1 + (d2 - d1) = d2 by omega] at hnone; rw [hnone] at hst2; cases hst2
      · exact heq
      · have hnone := stripPis_nonForall_add_none_s4u d2 (d1 - d2) (by omega) hst2
          (getAppFn_bvar_ne_forallE_s4u hfn2)
        rw [show d2 + (d1 - d2) = d1 by omega] at hnone; rw [hnone] at hst1; cases hst1
    rw [hdEq] at hst1
    have hcEq : c1 = c2 := (Prod.mk.inj (Option.some.inj (hst1.symm.trans hst2))).2
    subst hcEq
    have hbvarEq :
        r₁.motives.toNat + r₁.minors.toNat + r₁.indices.toNat - j₁ =
        r₂.motives.toNat + r₂.minors.toNat + r₂.indices.toNat - j₂ :=
      Expr.bvar.inj (hfn1.symm.trans hfn2)
    have hrpEq : r₁.params.toNat = r₂.params.toNat := by
      have hfeq : (r₁.params.toNat : F) = (r₂.params.toNat : F) := Aiur.Value.field.inj (hnp1.symm.trans hnp2)
      have hv := congrArg ZMod.val hfeq
      rw [ZMod.val_natCast_of_lt (by omega : r₁.params.toNat < 18446744069414584321),
          ZMod.val_natCast_of_lt (by omega : r₂.params.toNat < 18446744069414584321)] at hv
      exact hv
    omega
  have hperSlot : ∀ j : Fin p.recs.length,
      let rcS := p.recs[j.1]'j.2
      let slotAddr := xsRec[j.1]'(by omega)
      ∃ tyA : Expr .anon,
        rcS.cvR.levelParams.length < 4294967296 ∧
        rcS.cvR.type.looseBVarsBounded 0 = true ∧
        rcS.cvR.type.allLevelParamsDefined rcS.cvR.levelParams = true ∧
        canonRecAnnPin cS₂.E rb rs es cS₂.env 0 rcS.cvR.type = some tyA ∧
        tyA.constsResolve cS₂.env = true ∧
        (∀ s, rulesJ.infer cS₂.env 0 tyA s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
        ∀ ptr x h m₁ ci nl' ty ni nmin rules owner csCi,
          Bytes.RepAddressRef addrTy h slotAddr ptr →
          (∀ cl ∈ csCi, cl ∈ calls) →
          ObsFn W "Ingress::get_ci" [ptr] h x m₁ csCi →
          loadValue m₁ x = .ok ci →
          ci = .construct "KernelTypes::KConstantInfo" "Rec"
            [nl', ty, np, ni, count, nmin, rules, .field 0, .field 0, owner, .field (j.1 : F)] →
          nl' = .field (rcS.cvR.levelParams.length : F) ∧
          ∃ Γ, Decl.TmExact cS₂.κ 0 Γ m₁ 0 (Core.posOf rcS.cvR.levelParams tyA) ty := by
    intro j
    have hjRs : j.1 < rs.size := hpRecsLen ▸ j.2
    have hjXs : j.1 < xsRec.length := hxsLen.symm ▸ hjRs
    obtain ⟨r, hrsJ, hrcTy, hrcLps, hlenPs, hpermPs, hnfv, hreadPs, _, _, _, hbdPs, hdefPs,
      ⟨bs, concl, hstPi, _⟩⟩ := hallMotive j.1 hjRs
    have hisPi : ∃ dom body bm, (es[j.1]'(hesLen.symm ▸ hjRs)).type = .forallE dom body bm := by
      cases hty : (es[j.1]'(hesLen.symm ▸ hjRs)).type with
      | forallE dom body bm => exact ⟨dom, body, bm, rfl⟩
      | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
        rw [hty] at hstPi; simp [Expr.stripPis] at hstPi
    have haddrJ : ixAddr (xsRec[j.1]'hjXs) = memberAddr rb j.1 (.recr r) := by
      have h1 := congrArg (fun l => l[j.1]?) hxsNames
      rw [List.getElem?_map, List.getElem?_eq_getElem hjXs, List.getElem?_mapIdx,
        Array.getElem?_toList, hrsJ] at h1
      exact Option.some.inj h1
    obtain ⟨tyA, _, _, h1, h2, h3, hpin, h4, h5, h6⟩ :=
      scopedRecSlot_header_closure_scoped ht hκ_find (husedRec j.1 r hrsJ) (hprjPerm j.1 r hrsJ)
        hrecRb hrecAtRb hmutsRb hrsJ (hmemRb j.1 (.recr r) hrsJ)
        (List.getElem?_eq_getElem (hesLen.symm ▸ hjRs)) hrcTy hrcLps hlenPs hpermPs
        (by show j.1 < 2 ^ 64; omega) hreadPs hbdPs hdefPs hnfv hisPi
        (fun j' el' he' hty' => huniqueAll j' j.1 el' _ he' (List.getElem?_eq_getElem (hesLen.symm ▸ hjRs)) hty')
        haddrJ hstore hthm har hrcClean hef hlf hgood
        (hslots j.1 (xsRec[j.1]'hjXs) (List.getElem?_eq_getElem hjXs)).toScopedRecSlotFacts
    exact ⟨tyA, h1, h2, h3, hpin, h4, h5, h6⟩
  let tyAs : List (Expr .anon) := List.ofFn fun j : Fin p.recs.length => Classical.choose (hperSlot j)
  refine ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, tyAs,
    hrcClean, hxsLen, List.length_ofFn.symm, hslots, ?_⟩
  intro j slotAddr rcS tyA hslotAt hrcSAt htyAAt
  have hjLt : j < p.recs.length := (List.getElem?_eq_some_iff.mp hrcSAt).1
  have hrcEq : rcS = p.recs[j]'hjLt :=
    Option.some.inj (hrcSAt.symm.trans (List.getElem?_eq_getElem hjLt))
  have hslEq : slotAddr = xsRec[j]'(by omega) :=
    Option.some.inj (hslotAt.symm.trans (List.getElem?_eq_getElem (by omega)))
  have htyAEq : tyA = Classical.choose (hperSlot ⟨j, hjLt⟩) := by
    have h1 : tyAs[j]? = some (Classical.choose (hperSlot ⟨j, hjLt⟩)) := by simp [tyAs, hjLt]
    exact Option.some.inj (htyAAt.symm.trans h1)
  subst hrcEq hslEq htyAEq
  exact Classical.choose_spec (hperSlot ⟨j, hjLt⟩)

/-! ## Section 1: Unconditional Shared-Trace `recReads` (`declaredBlock_reads_rec_uncond`) -/

/-- Shared-trace unconditional `declaredBlock_reads_rec`:
when auxiliary targets from `Generated` match `htrace.obsFam`'s shared flattened class list
`entriesFam` (returned by `OrdinaryStage4Final.ordinaryStage4_hauxTargetAgree_shared`), EVERY
recursor address of `rb` is read as a declaration in `Declared.block (m0 :: dataRest) es` with
ZERO `hauxTargetAgree` residual hypothesis. -/
theorem declaredBlock_reads_rec_uncond
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c crb : Ixon.Constant} {rs : Array Ixon.MutConst}
    {lim : Option Nat}
    {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hFamRec : OrdinaryFamRecRecord E₀ rb crb rs)
    (hS : LoadedReads.RunStore calls E₀)
    (hcov : LoadedReads.HashedRecordsStored calls E₀)
    (hbound : Bounded calls)
    (hnc : ¬ View.HashedCollision { env := E₀ } [] calls)
    (ht : t.check = .ok ()) (htwf : t.wf = true)
    (hlogA : InLogic c)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hmemRb : ∀ i m, rs[i]? = some m →
      recordOf E₀ (memberAddr rb i m) = some (memberProjection rb i m))
    (husedRecLogic : ∀ x, UsedRef E₀ rb x → ¬ OutsideLogicAt E₀ x)
    (hb₀ : ixAddr b₀ = A) (hbRec : ixAddr bRec = rb)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hshared : ∀ (members : Array Ixon.MutConst),
      c.info = .muts members →
      (∀ m ∈ members.toList, ∃ ind, m = .indc ind) →
      ∀ (entriesFam : List SV),
        entriesFam.length = rs.size →
        (∀ (j : Nat) (r : Ixon.Recursor) (ip ipM : Ixon.InductiveProj)
          (item : SV) (tyP : Expr .anon) (aM : _root_.Address) (cM : Ixon.Constant),
          rs[j]? = some (.recr r) →
          entriesFam[j]? = some item →
          Declared.Target calls htrace.hFamEnd item r ip →
          (exprReader t (fun x => E₀.blobs.get? x) crb id (blockSelf t rb rs)).read r.typ = .ok tyP →
          majorKey r tyP = some (keyOf t aM) →
          recordOf E₀ aM = some cM → cM.info = .iPrj ipM →
          ip = ipM) →
        ∀ (j : Nat) (r : Ixon.Recursor) (ip : Ixon.InductiveProj)
          (entries : List SV) (last : Heap F) (flat : SV) (delta : Nat) (item : SV),
          (m0 :: dataRest).length ≤ j →
          rs[j]? = some (.recr r) →
          Generated calls b₀ ptrBlk flat (.field (delta : F)) entries last →
          entries[j]? = some item →
          Declared.Target calls last item r ip →
          ∃ itemF, entriesFam[j]? = some itemF ∧ Declared.Target calls htrace.hFamEnd itemF r ip) :
    ∀ x, ConstAddrOf rb crb x →
      ∃ ci₀ ∈ Declared.block (m0 :: dataRest) es, ci₀.name = keyOf t x ∧ Reads t E₀ x ci₀ := by
  have hreadCopy := hread
  obtain ⟨source, members, _, inds, _, _, _, _, _, _, _, hsrc, hmuts, _, horder, _⟩ := hreadCopy
  have hsrcEq : source = c := Option.some.inj (hsrc.symm.trans (hb₀ ▸ hrecA))
  subst source
  have honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind := by
    intro m hm; rw [horder] at hm; obtain ⟨ind, _, rfl⟩ := List.mem_map.mp hm; exact ⟨ind, rfl⟩
  have hownerRefMid : AddressRef htrace.hMid htrace.b₀ htrace.ptrBlk :=
    Bytes.repAddressRef_heapMono₂ addrTy htrace.locExt htrace.ownerRef
  obtain ⟨entriesFam, hlenFam, hagreeFam⟩ :=
    ordinaryStage4_hauxTargetAgree_shared hS hbound hnc ht htwf htrace.subFam
      hownerRefMid htrace.recRef htrace.ownerEq htrace.recEq (htrace.rcRep.mono htrace.locExt)
      hrecA hmuts honlyI hFamRec.record hFamRec.muts hmemRb htrace.obsFam
  exact declaredBlock_reads_rec htrace hrecA hFamRec hS hcov hbound ht htwf hlogA hmembersA
    husedRecLogic (fun j r ip ipM entries last flat delta item tyP aM cM hjGe hrsJ hgen hentJ htgt hreadTy hmajM hrecM hinfoM => by
      obtain ⟨itemF, hentF, htgtF⟩ :=
        hshared members hmuts honlyI entriesFam hlenFam hagreeFam j r ip entries last flat delta item
          hjGe hrsJ hgen hentJ htgt
      exact hagreeFam j r ip ipM itemF tyP aM cM hrsJ hentF htgtF hreadTy hmajM hrecM hinfoM)
    hb₀ hbRec hread

/-! ## Section 2: Unconditional `hnfs` & `classesNfs` -/

/-- Origin invariant for recorded constructor normal forms in `NestState.ctorNfs`: every entry
came either from `nestRootAt` (carrying `ds = ctx.params`, `lvls = ctx.lps.map .param`, and a
fresh constructor name in `env₁`) or from a container frame `nestFrame` (whose constructor is
stored in `env₁` with enough leading Pis for `e.ds.length + nF` binders, and `e.ty` has at least
`nF` leading Pis). -/
def CtorNfOrigin (env₁ : Env .anon) (ctx : NestCtx .anon) (st : NestState .anon) : Prop :=
  ∀ e ∈ st.ctorNfs.toList,
    (e.ds = ctx.params ∧ e.lvls = ctx.lps.map .param ∧ env₁.find? e.ctor = none) ∨
    (∃ cv nPx nF, env₁.find? e.ctor = some (.ctorInfo cv nPx nF) ∧
      (cv.type.stripPis (e.ds.length + nF)).isSome = true ∧
      (e.ty.stripPis nF).isSome = true)

private theorem stripPis_le_piBinders_s4u :
    ∀ (k : Nat) {e : Expr .anon}, (e.stripPis k).isSome = true → k ≤ e.piBinders.1.length
  | 0, _, _ => Nat.zero_le _
  | k + 1, .forallE _ b _, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.piBinders, List.length_cons]
    exact Nat.succ_le_succ (stripPis_le_piBinders_s4u k h)
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [Expr.stripPis] at h

private theorem piBinders_stripPis_le_s4u :
    ∀ (k : Nat) {e : Expr .anon}, k ≤ e.piBinders.1.length → (e.stripPis k).isSome = true
  | 0, _, _ => rfl
  | k + 1, .forallE _ b _, h => by
    simp only [Expr.piBinders, List.length_cons] at h
    simp only [Expr.stripPis, Option.isSome_map]
    exact piBinders_stripPis_le_s4u k (Nat.le_of_succ_le_succ h)
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [Expr.piBinders] at h

private theorem stripPis_eq_some_piBinders_s4u :
    ∀ (m : Nat) {e : Expr .anon} {bs : List (Expr .anon × BinderMeta)} {body : Expr .anon},
      e.stripPis m = some (bs, body) →
      (∀ t b bm, body ≠ .forallE t b bm) →
      e.piBinders.1.length = m ∧ e.piBinders.2 = body
  | 0, .forallE t b bm, _, _, h, hnb => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact absurd h.2.symm (hnb t b bm)
  | 0, .bvar _, _, _, h, _ | 0, .fvar _ _, _, _, h, _ | 0, .sort _, _, _, h, _
  | 0, .const _ _, _, _, h, _ | 0, .app _ _, _, _, h, _ | 0, .lam _ _ _, _, _, h, _
  | 0, .letE _ _ _ _, _, _, h, _ | 0, .lit _, _, _, h, _ | 0, .proj _ _ _, _, _, h, _ => by
    simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨rfl, h.2⟩
  | m + 1, .forallE _ b _, bs, body, h, hnb => by
    simp only [Expr.stripPis] at h
    cases hb : b.stripPis m with
    | none => rw [hb] at h; cases h
    | some p =>
      rcases p with ⟨pbs, pbody⟩
      rw [hb] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      obtain ⟨h1, h2⟩ := stripPis_eq_some_piBinders_s4u m hb hnb
      exact ⟨by simp [Expr.piBinders, h1], by simp [Expr.piBinders, h2]⟩
  | _ + 1, .bvar _, _, _, h, _ | _ + 1, .fvar _ _, _, _, h, _ | _ + 1, .sort _, _, _, h, _
  | _ + 1, .const _ _, _, _, h, _ | _ + 1, .app _ _, _, _, h, _ | _ + 1, .lam _ _ _, _, _, h, _
  | _ + 1, .letE _ _ _ _, _, _, h, _ | _ + 1, .lit _, _, _, h, _ | _ + 1, .proj _ _ _, _, _, h, _ => by
    simp [Expr.stripPis] at h

private def IsConstOrApp : Expr .anon → Prop
  | .const _ _ | .app _ _ => True
  | _ => False

private def IsConstAppOrFvarGe (k : Nat) : Expr .anon → Prop
  | .const _ _ | .app _ _ => True
  | .fvar j _ => k ≤ j
  | _ => False

private theorem isConstOrApp_of_getAppFn_const :
    ∀ {e : Expr .anon} {C : Key .anon} {us : List Level},
      e.getAppFn = .const C us → IsConstOrApp e
  | .const _ _, _, _, _ => trivial
  | .app _ _, _, _, _ => trivial
  | .bvar _, _, _, h | .fvar _ _, _, _, h | .sort _, _, _, h | .lam _ _ _, _, _, h
  | .forallE _ _ _, _, _, h | .letE _ _ _ _, _, _, h | .lit _, _, _, h | .proj _ _ _, _, _, h => by
    simp [Expr.getAppFn] at h

private theorem piBinders_instantiateLevelParams_s4u (ps : List LevelParam) (ls : List Level) :
    ∀ (e : Expr .anon),
      (e.instantiateLevelParams ps ls).piBinders.1.length = e.piBinders.1.length ∧
      (IsConstOrApp e.piBinders.2 → IsConstOrApp (e.instantiateLevelParams ps ls).piBinders.2)
  | .forallE _ b _ => by
    obtain ⟨h1, h2⟩ := piBinders_instantiateLevelParams_s4u ps ls b
    exact ⟨by simp [Expr.instantiateLevelParams, Expr.piBinders, h1],
      by simpa [Expr.instantiateLevelParams, Expr.piBinders] using h2⟩
  | .const _ _ => ⟨rfl, fun _ => trivial⟩
  | .app _ _ => ⟨rfl, fun _ => trivial⟩
  | .bvar _ | .fvar _ _ | .sort _ | .lam _ _ _ | .letE _ _ _ _ | .lit _ | .proj _ _ _ =>
    ⟨rfl, fun h => h⟩

private theorem piBinders_instantiate1_constOrApp_s4u (v : Expr .anon) :
    ∀ (e : Expr .anon) (k : Nat),
      IsConstOrApp e.piBinders.2 →
      (e.instantiate1 v k).piBinders.1.length = e.piBinders.1.length ∧
      IsConstOrApp (e.instantiate1 v k).piBinders.2
  | .forallE _ b _, k, h => by
    simp only [Expr.piBinders] at h
    obtain ⟨h1, h2⟩ := piBinders_instantiate1_constOrApp_s4u v b (k + 1) h
    exact ⟨by simp [Expr.instantiate1, Expr.piBinders, h1],
      by simpa [Expr.instantiate1, Expr.piBinders] using h2⟩
  | .const _ _, _, _ => ⟨rfl, trivial⟩
  | .app _ _, _, _ => ⟨rfl, trivial⟩
  | .bvar _, _, h | .fvar _ _, _, h | .sort _, _, h | .lam _ _ _, _, h
  | .letE _ _ _ _, _, h | .lit _, _, h | .proj _ _ _, _, h => False.elim h

private theorem instPisWith_piBinders_constOrApp_s4u :
    ∀ (as : List (Expr .anon)) {e t : Expr .anon},
      IsConstOrApp e.piBinders.2 →
      instPisWith as e = some t →
      as.length ≤ e.piBinders.1.length ∧
      t.piBinders.1.length = e.piBinders.1.length - as.length ∧
      IsConstOrApp t.piBinders.2
  | [], e, t, hca, h => by
    simp only [instPisWith, Option.some.injEq] at h; subst h
    exact ⟨Nat.zero_le _, rfl, hca⟩
  | a :: as, .forallE _ b _, t, hca, h => by
    simp only [instPisWith] at h
    simp only [Expr.piBinders] at hca
    obtain ⟨hbLen, hbCa⟩ := piBinders_instantiate1_constOrApp_s4u a b 0 hca
    obtain ⟨h1, h2, h3⟩ := instPisWith_piBinders_constOrApp_s4u as hbCa h
    refine ⟨?_, ?_, h3⟩
    · simp only [List.length_cons, Expr.piBinders]; omega
    · simp only [List.length_cons, Expr.piBinders]; omega
  | _ :: _, .bvar _, _, _, h | _ :: _, .fvar _ _, _, _, h | _ :: _, .sort _, _, _, h
  | _ :: _, .const _ _, _, _, h | _ :: _, .app _ _, _, _, h | _ :: _, .lam _ _ _, _, _, h
  | _ :: _, .letE _ _ _ _, _, _, h | _ :: _, .lit _, _, _, h | _ :: _, .proj _ _ _, _, _, h => by
    simp [instPisWith] at h

private theorem replaceApps_piBinders_s4u (names : List (Key .anon)) (us : List Level) (k : Nat) :
    ∀ (e : Expr .anon),
      IsConstOrApp e.piBinders.2 →
      (e.replaceApps (nestCanonSub names us k) 0 k).piBinders.1.length = e.piBinders.1.length ∧
      IsConstAppOrFvarGe k (e.replaceApps (nestCanonSub names us k) 0 k).piBinders.2
  | .forallE _ b _, h => by
    simp only [Expr.piBinders] at h
    obtain ⟨h1, h2⟩ := replaceApps_piBinders_s4u names us k b h
    exact ⟨by simp [Expr.replaceApps, Expr.piBinders, h1],
      by simpa [Expr.replaceApps, Expr.piBinders] using h2⟩
  | .const c ls, _ => by
    unfold Expr.replaceApps Expr.appHole?
    cases hp : (Expr.const c ls).phApp? 0 k with
    | none => simp [Expr.piBinders, IsConstAppOrFvarGe]
    | some p =>
      simp only [Option.bind_some]
      unfold nestCanonSub
      split
      · cases hfi : names.findIdx? (· == p.1) with
        | none => simp [Expr.piBinders, IsConstAppOrFvarGe]
        | some m => simp [Expr.piBinders, IsConstAppOrFvarGe]
      · simp [Expr.piBinders, IsConstAppOrFvarGe]
  | .app f a, _ => by
    unfold Expr.replaceApps Expr.appHole?
    cases hp : (Expr.app f a).phApp? 0 k with
    | none => simp [Expr.piBinders, IsConstAppOrFvarGe]
    | some p =>
      simp only [Option.bind_some]
      unfold nestCanonSub
      split
      · cases hfi : names.findIdx? (· == p.1) with
        | none => simp [Expr.piBinders, IsConstAppOrFvarGe]
        | some m => simp [Expr.piBinders, IsConstAppOrFvarGe]
      · simp [Expr.piBinders, IsConstAppOrFvarGe]
  | .bvar _, h | .fvar _ _, h | .sort _, h | .lam _ _ _, h
  | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h => False.elim h

private theorem replaceFVars_piBinders_s4u (ds holes : List (Expr .anon))
    (hholes : ∀ h ∈ holes, ∃ i ty, h = .fvar i ty) :
    ∀ (e : Expr .anon),
      IsConstAppOrFvarGe ds.length e.piBinders.2 →
      (e.replaceFVars (nestKeyMap ds holes)).piBinders.1.length = e.piBinders.1.length
  | .forallE _ b _, h => by
    simp only [Expr.piBinders] at h
    simp [Expr.replaceFVars, Expr.piBinders, replaceFVars_piBinders_s4u ds holes hholes b h]
  | .const _ _, _ => rfl
  | .app _ _, _ => rfl
  | .fvar j ty, h => by
    simp only [Expr.piBinders, IsConstAppOrFvarGe] at h
    simp only [Expr.replaceFVars, nestKeyMap, show ¬ (j < ds.length) by omega, ↓reduceIte]
    cases hget : holes[j - ds.length]? with
    | none => rfl
    | some hval =>
      obtain ⟨i, ty', rfl⟩ := hholes hval (List.mem_of_getElem? hget)
      rfl
  | .bvar _, h | .sort _, h | .lam _ _ _, h | .letE _ _ _ _, h | .lit _, h | .proj _ _ _, h =>
    False.elim h

private theorem nestCrest_nestFields_stripPis_s4u
    {cv : ConstantVal .anon} {nPx nF : Nat} {names : List (Key .anon)}
    {us : List Level} {ds holes : List (Expr .anon)} {crest : Expr .anon}
    (hholes : ∀ h ∈ holes, ∃ i t, h = .fvar i t)
    (hstrip : ∃ bs body C us0, cv.type.stripPis (nPx + nF) = some (bs, body) ∧
      body.getAppFn = .const C us0)
    (hcrest : nestCrest names us ds holes (cv.type.instantiateLevelParams cv.levelParams us) = some crest)
    (hfields : (crest.stripPis nF).isSome = true) :
    (cv.type.stripPis (ds.length + nF)).isSome = true := by
  obtain ⟨bs, body, C, us0, hst, hfn⟩ := hstrip
  have hcaBody : IsConstOrApp body := isConstOrApp_of_getAppFn_const hfn
  have hnbBody : ∀ t b bm, body ≠ .forallE t b bm := by
    intro t b bm heq; subst heq; exact hcaBody
  obtain ⟨hpiLen, hpiBody⟩ := stripPis_eq_some_piBinders_s4u (nPx + nF) hst hnbBody
  have hcaCv : IsConstOrApp cv.type.piBinders.2 := hpiBody.symm ▸ hcaBody
  obtain ⟨hinstLen, hinstCa⟩ := piBinders_instantiateLevelParams_s4u cv.levelParams us cv.type
  have hcaInst : IsConstOrApp (cv.type.instantiateLevelParams cv.levelParams us).piBinders.2 :=
    hinstCa hcaCv
  unfold nestCrest nestCanonCrest at hcrest
  cases hinst : instPisWith (nestPhs ds.length) (cv.type.instantiateLevelParams cv.levelParams us) with
  | none => simp [hinst] at hcrest
  | some t =>
    simp only [hinst, Option.map_some, Option.some.injEq] at hcrest
    obtain ⟨hle1, htLen, htCa⟩ := instPisWith_piBinders_constOrApp_s4u (nestPhs ds.length) hcaInst hinst
    have hphsLen : (nestPhs (md := .anon) ds.length).length = ds.length := by simp [nestPhs]
    obtain ⟨hraLen, hraCa⟩ := replaceApps_piBinders_s4u names us ds.length t htCa
    have hrfLen := replaceFVars_piBinders_s4u ds holes hholes _ hraCa
    rw [hcrest] at hrfLen
    have hnfLe : nF ≤ crest.piBinders.1.length := stripPis_le_piBinders_s4u nF hfields
    have hsumLe : ds.length + nF ≤ cv.type.piBinders.1.length := by omega
    exact piBinders_stripPis_le_s4u (ds.length + nF) hsumLe

private theorem nestFields_stripPis_and_len_s4u
    {rec : List (NestHole .anon) → Nat → Nat → Expr .anon → NestState .anon →
      CheckM .anon (NestFieldKind × Expr .anon × NestState .anon)}
    {prog : List (NestHole .anon)} {base : Nat} {err : CheckError .anon}
    {P : NestState .anon → Prop}
    (hrec : ∀ p d k a st fk nd st', rec p d k a st = .ok (fk, nd, st') → P st → P st') :
    ∀ (nF j : Nat) (cur : Expr .anon) (st : NestState .anon)
      (ks : List NestFieldKind) (nds : List (Expr .anon × BinderMeta))
      (res : Expr .anon) (st' : NestState .anon),
      nestFields (m := CheckM .anon) rec prog base err nF j cur st = .ok (ks, nds, res, st') →
      P st →
      P st' ∧ nds.length = nF ∧ (cur.stripPis nF).isSome = true := by
  intro nF
  induction nF with
  | zero =>
    intro j cur st ks nds res st' h hP
    simp only [nestFields, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl, _, rfl⟩ := h
    exact ⟨hP, rfl, rfl⟩
  | succ nF ih =>
    intro j cur st ks nds res st' h hP
    cases cur with
    | forallE a b bm =>
      unfold nestFields at h
      obtain ⟨⟨fk, nd, st1⟩, hr, h⟩ := Ix.Kernel.exceptBind_ok h
      obtain ⟨⟨ks', nds', res', st2⟩, hf, h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl, _, rfl⟩ := h
      have hP1 := hrec prog (base + j) 0 a st fk nd st1 hr hP
      obtain ⟨hP2, hlen, hst⟩ := ih (j + 1) _ st1 ks' nds' res' st2 hf hP1
      have hstB : (b.stripPis nF).isSome = true := by
        have hgo : ∀ (k : Nat) (x v : Expr .anon) (idx : Nat),
            ((x.instantiate1 v idx).stripPis k).isSome = true →
            (∀ t' b' m', v ≠ .forallE t' b' m') → (x.stripPis k).isSome = true := by
          intro k; induction k with
          | zero => intro _ _ _ _ _; rfl
          | succ k ihk =>
            intro x v idx hx hnv
            cases x with
            | forallE t' b' m' =>
              simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at hx ⊢
              exact ihk b' v (idx + 1) hx hnv
            | bvar i =>
              simp only [Expr.instantiate1] at hx
              split at hx
              · cases hv : v with
                | forallE t' b' m' => exact absurd hv (hnv t' b' m')
                | _ => rw [hv] at hx; simp [Expr.stripPis] at hx
              · split at hx <;> simp [Expr.stripPis] at hx
            | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.instantiate1, Expr.stripPis] at hx
        exact hgo nF b (.fvar (base + j) a) 0 hst (fun _ _ _ h => nomatch h)
      exact ⟨hP2, by simp [hlen], by simp [Expr.stripPis, hstB]⟩
    | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
    | letE _ _ _ _ | lit _ | proj _ _ _ =>
      simp [nestFields, throw] at h

private theorem closeTelescope_stripPis_isSome_s4u :
    ∀ (bs : List (Expr .anon × BinderMeta)) (d : Nat) (body : Expr .anon),
      ((closeTelescope bs d body).stripPis bs.length).isSome = true
  | [], _, _ => rfl
  | (t, bm) :: bs, d, body => by
    simp only [closeTelescope, List.length_cons, Expr.stripPis, Option.isSome_map]
    have h := closeTelescope_stripPis_isSome_s4u bs (d + 1) body
    have habs : ∀ (k : Nat) (x : Expr .anon) (id dep : Nat),
        (x.stripPis k).isSome = true → ((x.abstract1 id dep).stripPis k).isSome = true := by
      intro k; induction k with
      | zero => intro _ _ _ _; rfl
      | succ k ihk =>
        intro x id dep hx
        cases x with
        | forallE t' b' m' =>
          simp only [Expr.stripPis, Option.isSome_map] at hx
          simp only [Expr.abstract1, Expr.stripPis, Option.isSome_map]
          exact ihk b' id (dep + 1) hx
        | _ => simp [Expr.stripPis] at hx
    exact habs bs.length _ d 0 h

private theorem replaceFVars_stripPis_isSome_s4u (f : Nat → Option (Expr .anon)) :
    ∀ (k : Nat) {e : Expr .anon},
      (e.stripPis k).isSome = true → ((e.replaceFVars f).stripPis k).isSome = true
  | 0, _, _ => rfl
  | k + 1, .forallE _ b _, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.replaceFVars, Expr.stripPis, Option.isSome_map]
    exact replaceFVars_stripPis_isSome_s4u f k h
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [Expr.stripPis] at h

private theorem env_find?_name_s4u {env : Env .anon} {nm : Key .anon} {ci : ConstantInfo .anon}
    (h : env.find? nm = some ci) : ci.name = nm := by
  unfold Env.find? at h
  have h1 := List.find?_some h
  exact beq_iff_eq.mp h1

private theorem nestGroupCtors_stored_s4u {env₁ : Env .anon} {ctx : NestCtx .anon}
    (hctxFind : ctx.find? = env₁.find?) (nPc : Nat) :
    ∀ {cs : List (Key .anon)} {ctors : List (ConstantVal .anon × Nat)},
      nestGroupCtors (m := CheckM .anon) ctx nPc cs = .ok ctors →
      ∀ cA ∈ ctors, ∃ nPx bs body C us0,
        env₁.find? cA.1.name = some (.ctorInfo cA.1 nPx cA.2) ∧
        cA.1.type.stripPis (nPx + cA.2) = some (bs, body) ∧
        body.getAppFn = .const C us0
  | [], ctors, h => by
    simp only [nestGroupCtors, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ hc; nomatch hc
  | c :: cs, ctors, h => by
    unfold nestGroupCtors at h
    obtain ⟨q, hqU, h⟩ := Ix.Kernel.exceptBind_ok h
    have hq := Ix.Kernel.unwrapOr_ok hqU
    rcases q with ⟨nPc', ctors0⟩
    cases hres : nestCtorsResolved ctx.find? c with
    | false => simp [hres, throw, bind, Except.bind] at h
    | true =>
      simp only [hres, ↓reduceIte] at h
      cases hchk : (nPc' == nPc || ctors0.isEmpty) with
      | false => simp [hchk, throw, bind, Except.bind] at h
      | true =>
        simp only [hchk, ↓reduceIte] at h
        obtain ⟨rest, hrest, h⟩ := Ix.Kernel.exceptBind_ok h
        simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro cA hcA
        rcases List.mem_append.mp hcA with h1 | h2
        · obtain ⟨_, hall⟩ := Ix.Kernel.Semantics.nestContainer_entries hq
          obtain ⟨nm, ci, nPx, hfn, hent⟩ := hall cA h1
          rw [hctxFind] at hfn
          obtain ⟨rfl, bs, body, us0, hst, hfnBody⟩ := Ix.Kernel.Semantics.nestCtorEntry_some hent
          have hname : cA.1.name = nm := env_find?_name_s4u hfn
          rw [hname]
          exact ⟨nPx, bs, body, c, us0, hfn, hst, hfnBody⟩
        · exact nestGroupCtors_stored_s4u hctxFind nPc hrest cA h2

private theorem nestCtors_origin_s4u {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {rec : Expr .anon → List (NestHole .anon) → Nat → Nat → Expr .anon → NestState .anon →
      CheckM .anon (NestFieldKind × Expr .anon × NestState .anon)}
    {prog : List (NestHole .anon)} {hi : Nat} {us : List Level} {ds : List (Expr .anon)}
    {names : List (Key .anon)} {holes : List (Expr .anon)}
    (hrec : ∀ crest p d k a st fk nd st', rec crest p d k a st = .ok (fk, nd, st') →
      CtorNfOrigin env₁ ctx st → CtorNfOrigin env₁ ctx st')
    (hholes : ∀ h ∈ holes, ∃ i t, h = .fvar i t) :
    ∀ {cs : List (ConstantVal .anon × Nat)} {st st' : NestState .anon} {out},
      (∀ cA ∈ cs,
        (prog = [] ∧ ds = ctx.params ∧ (∀ x ∈ ctx.params, ∃ i ty, x = .fvar i ty ∧ i < ctx.nP) ∧
          us = ctx.lps.map .param ∧ env₁.find? cA.1.name = none) ∨
        (∃ nPx bs body C us0, env₁.find? cA.1.name = some (.ctorInfo cA.1 nPx cA.2) ∧
          cA.1.type.stripPis (nPx + cA.2) = some (bs, body) ∧ body.getAppFn = .const C us0)) →
      nestCtors ctx ops env rec prog hi us ds names holes cs st = .ok (out, st') →
      CtorNfOrigin env₁ ctx st →
      CtorNfOrigin env₁ ctx st'
  | [], st, st', out, _, h, horig => by
    simp only [nestCtors, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ horig
  | (cv, nF) :: rest, st, st', out, hcs, h, horig => by
    unfold nestCtors at h
    dsimp only at h
    split at h
    · obtain ⟨crest, hcrU, h⟩ := Ix.Kernel.exceptBind_ok h
      have hcr := Ix.Kernel.unwrapOr_ok hcrU
      obtain ⟨ty, _, h⟩ := Ix.Kernel.exceptBind_ok h
      obtain ⟨_, _, h⟩ := Ix.Kernel.exceptBind_ok h
      obtain ⟨⟨ks, nds, cur, st1⟩, hf, h⟩ := Ix.Kernel.exceptBind_ok h
      split at h
      · simp [throw, bind, Except.bind] at h
      · split at h
        · obtain ⟨⟨os, st2⟩, hrest, h⟩ := Ix.Kernel.exceptBind_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, rfl⟩ := h
          obtain ⟨horig1, hndsLen, hcrestStrip⟩ :=
            nestFields_stripPis_and_len_s4u (P := CtorNfOrigin env₁ ctx)
              (fun p d k a s fk nd s' hr => hrec crest p d k a s fk nd s' hr)
              nF 0 crest st ks nds cur st1 hf horig
          have horigPush : CtorNfOrigin env₁ ctx
              { st1 with ctorNfs := st1.ctorNfs.push (nestCtorNf ctx prog hi us ds cv nds cur) } := by
            intro e he
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at he
            rcases he with heOld | rfl
            · exact horig1 e heOld
            · rcases hcs (cv, nF) List.mem_cons_self with ⟨hprog, hds, hpfv, hus, hfr⟩ | ⟨nPx, bs, body, C, us0, hfind, hst, hfn⟩
              · left
                have hdsMap : ds.map (·.replaceFVars (nestHoleImg ctx prog)) = ctx.params := by
                  subst hprog; subst hds
                  apply List.ext_getElem (by simp)
                  intro k hk1 hk2
                  rw [List.getElem_map]
                  obtain ⟨i, ty, heq, hiLt⟩ := hpfv (ctx.params[k]'hk2) (List.getElem_mem hk2)
                  rw [heq]
                  simp [Expr.replaceFVars, nestHoleImg, show ¬ (ctx.nP ≤ i) by omega]
                exact ⟨hdsMap, by simp [nestCtorNf, hus], by simpa [nestCtorNf] using hfr⟩
              · right
                have hdsLen : (nestCtorNf ctx prog hi us ds cv nds cur).ds.length = ds.length := by
                  simp [nestCtorNf]
                have htyStrip : ((nestCtorNf ctx prog hi us ds cv nds cur).ty.stripPis nF).isSome = true := by
                  unfold nestCtorNf; dsimp only
                  rw [← hndsLen]
                  exact replaceFVars_stripPis_isSome_s4u (nestHoleImg ctx prog) nds.length
                    (closeTelescope_stripPis_isSome_s4u nds hi cur)
                refine ⟨cv, nPx, nF, hfind, ?_, htyStrip⟩
                rw [hdsLen]
                exact nestCrest_nestFields_stripPis_s4u hholes ⟨bs, body, C, us0, hst, hfn⟩ hcr hcrestStrip
          exact nestCtors_origin_s4u hrec hholes
            (fun c' hc' => hcs c' (List.mem_cons_of_mem _ hc')) hrest horigPush
        · simp [throw, bind, Except.bind] at h
    · simp [throw, bind, Except.bind] at h

private theorem nestFrame_origin_s4u {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {rec : List (NestHole .anon) → Nat → Nat → Expr .anon → NestState .anon →
      CheckM .anon (NestFieldKind × Expr .anon × NestState .anon)}
    (hctxFind : ctx.find? = env₁.find?)
    (hrec : ∀ p d k a st fk nd st', rec p d k a st = .ok (fk, nd, st') →
      CtorNfOrigin env₁ ctx st → CtorNfOrigin env₁ ctx st')
    {prog : List (NestHole .anon)} {hi : Nat} {us : List Level} {ds : List (Expr .anon)}
    {nPc : Nat} {grp : List (Key .anon × Expr .anon)} {st st' : NestState .anon}
    (h : nestFrame ctx ops env rec prog hi us ds nPc grp st = .ok st')
    (horig : CtorNfOrigin env₁ ctx st) :
    CtorNfOrigin env₁ ctx st' := by
  unfold nestFrame at h
  obtain ⟨_, _, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨ctors, hgc, h⟩ := Ix.Kernel.exceptBind_ok h
  obtain ⟨⟨_, st1⟩, hnc, h⟩ := Ix.Kernel.exceptBind_ok h
  simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
  have hholes : ∀ h ∈ grp.mapIdx (fun i (_, ty) => Expr.fvar (hi + i) ty), ∃ j t, h = .fvar j t := by
    intro h hh
    obtain ⟨i, hiLt, rfl⟩ := List.mem_iff_getElem.mp hh
    simp only [List.getElem_mapIdx]
    exact ⟨hi + i, _, rfl⟩
  exact nestCtors_origin_s4u (fun _ => hrec) hholes
    (fun cA hcA => Or.inr (nestGroupCtors_stored_s4u hctxFind nPc hgc cA hcA)) hnc horig

private theorem nestContKeyAt_origin_s4u {eqLvl : Level → Level → CheckM .anon Bool}
    {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {rec : List (NestHole .anon) → Nat → Nat → Expr .anon → NestState .anon →
      CheckM .anon (NestFieldKind × Expr .anon × NestState .anon)}
    (hctxFind : ctx.find? = env₁.find?)
    (hrec : ∀ p d k a st fk nd st', rec p d k a st = .ok (fk, nd, st') →
      CtorNfOrigin env₁ ctx st → CtorNfOrigin env₁ ctx st')
    {prog : List (NestHole .anon)} {kb : Nat} {n : Key .anon} {us : List Level}
    {ds : List (Expr .anon)} {nPc : Nat} {cty : Expr .anon}
    {st st' : NestState .anon} {fk : NestFieldKind}
    (h : nestContKeyAt eqLvl ctx ops env rec prog kb n us ds nPc cty st = .ok (fk, st'))
    (horig : CtorNfOrigin env₁ ctx st) :
    CtorNfOrigin env₁ ctx st' := by
  unfold nestContKeyAt at h
  split at h
  · cases h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2 ▸ horig
    · unfold nestContNewAt at h
      obtain ⟨grp, _, h⟩ := Ix.Kernel.exceptBind_ok h
      obtain ⟨st1, hfr, h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨_, rfl⟩ := h
      have horig1 : CtorNfOrigin env₁ ctx st1 :=
        nestFrame_origin_s4u hctxFind hrec hfr (show CtorNfOrigin env₁ ctx _ from horig)
      exact horig1

private theorem nestPosAt_origin_s4u {eqLvl : Level → Level → CheckM .anon Bool}
    {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    (hctxFind : ctx.find? = env₁.find?) :
    ∀ (fuel : Nat) (prog : List (NestHole .anon)) (dep kb : Nat) (e : Expr .anon)
      (st st' : NestState .anon) (fk : NestFieldKind) (nd : Expr .anon),
      nestPosAt eqLvl ops env ctx fuel prog dep kb e st = .ok (fk, nd, st') →
      CtorNfOrigin env₁ ctx st →
      CtorNfOrigin env₁ ctx st'
  | 0, _, _, _, _, _, _, _, _, h, _ => by simp [nestPosAt, throw] at h
  | fuel + 1, prog, dep, kb, e, st, st', fk, nd, h, horig => by
    unfold nestPosAt at h
    obtain ⟨w, _, h⟩ := Ix.Kernel.exceptBind_ok h
    split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      exact h.2.2 ▸ horig
    · cases w with
      | forallE a b bm =>
        dsimp only at h
        split at h
        · cases h
        · obtain ⟨⟨fk', nb', st1⟩, hr, h⟩ := Ix.Kernel.exceptBind_ok h
          simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨_, _, rfl⟩ := h
          exact nestPosAt_origin_s4u hctxFind fuel _ _ _ _ st st1 fk' nb' hr horig
      | _ =>
        dsimp only at h
        cases hfn : (Expr.getAppFn _) with
        | fvar i ty =>
          rw [hfn] at h; dsimp only at h
          cases hh : nestHoleAt ctx prog i with
          | none => rw [hh] at h; cases h
          | some hole =>
            rw [hh] at h; dsimp only at h
            split at h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              exact h.2.2 ▸ horig
            · cases h
        | const n us =>
          rw [hfn] at h; dsimp only at h
          split at h
          · cases h
          · obtain ⟨⟨fk', st1⟩, hca, h⟩ := Ix.Kernel.exceptBind_ok h
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨_, _, rfl⟩ := h
            unfold nestContAt at hca
            obtain ⟨q, _, hca⟩ := Ix.Kernel.exceptBind_ok hca
            cases h1 : nestCtorsResolved ctx.find? n with
            | false => simp [h1, throw, bind, Except.bind] at hca
            | true =>
              simp only [h1, ↓reduceIte] at hca
              split at hca
              · simp [throw, bind, Except.bind] at hca
              · split at hca
                · simp [throw, bind, Except.bind] at hca
                · split at hca
                  · obtain ⟨ni, _, hca⟩ := Ix.Kernel.exceptBind_ok hca
                    split at hca
                    · exact nestContKeyAt_origin_s4u hctxFind
                        (fun p d k a s fk' nd' s' => nestPosAt_origin_s4u hctxFind fuel p d k a s s' fk' nd')
                        hca horig
                    · simp [throw, bind, Except.bind] at hca
                  · simp [throw, bind, Except.bind] at hca
        | bvar _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          rw [hfn] at h; cases h

private theorem nestHoles_are_fvars_s4u {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    (h : nestHoles ctx = some holes) : ∀ x ∈ holes, ∃ i t, x = .fvar i t := by
  unfold nestHoles at h
  let f : Nat → Option (Expr .anon) := fun mm =>
    match ctx.find? (ctx.names.getD mm default) with
    | some (.indInfo cv _) => (instPisWith ctx.params cv.type).map (.fvar (ctx.nP + mm) ·)
    | _ => none
  have hgo : ∀ (ms : List Nat) (out : List (Expr .anon)),
      ms.mapM f = some out → ∀ x ∈ out, ∃ i t, x = .fvar i t := by
    intro ms
    induction ms with
    | nil =>
      intro out h0; simp only [List.mapM_nil, pure, Option.some.injEq] at h0
      subst h0; intro _ hx; nomatch hx
    | cons m rest ih =>
      intro out h0
      rw [List.mapM_cons] at h0
      cases hfm : f m with
      | none => rw [hfm] at h0; cases h0
      | some xm =>
        rw [hfm] at h0; simp only [bind, Option.bind] at h0
        cases hrest : rest.mapM f with
        | none => rw [hrest] at h0; cases h0
        | some ys =>
          rw [hrest] at h0; simp only [pure, Option.some.injEq] at h0; subst h0
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · unfold f at hfm
            cases hf : ctx.find? (ctx.names.getD m default) with
            | none => rw [hf] at hfm; cases hfm
            | some ci =>
              rw [hf] at hfm
              cases ci with
              | indInfo cv _ =>
                dsimp only at hfm
                cases hi : instPisWith ctx.params cv.type with
                | none => rw [hi] at hfm; cases hfm
                | some ty =>
                  rw [hi] at hfm; simp only [Option.map_some, Option.some.injEq] at hfm
                  exact ⟨ctx.nP + m, ty, hfm.symm⟩
              | _ => cases hfm
          · exact ih ys hrest x hx'
  have h' : (List.range ctx.names.length).mapM f = some holes := by
    convert h using 2
    funext mm
    dsimp only [f]
    cases ctx.find? (ctx.names.getD mm default) with
    | none => rfl
    | some ci => cases ci <;> rfl
  exact hgo (List.range ctx.names.length) holes h'

private theorem openPisAtFvars_fvar_bounds_s4u :
    ∀ (n d : Nat) {e rest : Expr .anon} {ps : List (Expr .anon)},
      openPisAtFvars n e d = some (ps, rest) →
      ps.length = n ∧ ∀ x ∈ ps, ∃ i ty, x = .fvar i ty ∧ d ≤ i ∧ i < d + n
  | 0, _, _, _, ps, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨rfl, fun _ hx => nomatch hx⟩
  | n + 1, d, .forallE dom b _, rest, ps, h => by
    simp only [openPisAtFvars] at h
    cases h' : openPisAtFvars n (b.instantiate1 (.fvar d dom)) (d + 1) with
    | none => rw [h'] at h; cases h
    | some q =>
      rw [h'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hlen, hmem⟩ := openPisAtFvars_fvar_bounds_s4u n (d + 1) h'
      rw [← h.1]
      refine ⟨by simp [hlen], fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨d, dom, rfl, le_refl d, by omega⟩
      · obtain ⟨i, ty, rfl, h1, h2⟩ := hmem x hx'
        exact ⟨i, ty, rfl, by omega, by omega⟩
  | _ + 1, _, .bvar _, _, _, h | _ + 1, _, .fvar _ _, _, _, h | _ + 1, _, .sort _, _, _, h
  | _ + 1, _, .const _ _, _, _, h | _ + 1, _, .app _ _, _, _, h | _ + 1, _, .lam _ _ _, _, _, h
  | _ + 1, _, .letE _ _ _ _, _, _, h | _ + 1, _, .lit _, _, _, h | _ + 1, _, .proj _ _ _, _, _, h => by
    simp [openPisAtFvars] at h

private theorem nestRootAt_origin_s4u {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {holes : List (Expr .anon)}
    (hctxFind : ctx.find? = env₁.find?)
    (hpfv : ∀ x ∈ ctx.params, ∃ i ty, x = .fvar i ty ∧ i < ctx.nP)
    (hholes : ∀ h ∈ holes, ∃ i t, h = .fvar i t) :
    ∀ {css : List (List (ConstantVal .anon × Nat))} {st st' : NestState .anon} {outs},
      (∀ cs ∈ css, ∀ cA ∈ cs, env₁.find? cA.1.name = none) →
      nestRootAt eqLvl rootFuel ops env ctx holes css st = .ok (outs, st') →
      CtorNfOrigin env₁ ctx st →
      CtorNfOrigin env₁ ctx st'
  | [], st, st', outs, _, h, horig => by
    simp only [nestRootAt, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    exact h.2 ▸ horig
  | cs :: css, st, st', outs, hfresh, h, horig => by
    unfold nestRootAt at h
    obtain ⟨⟨o, st1⟩, hnc, h⟩ := Ix.Kernel.exceptBind_ok h
    obtain ⟨⟨os, st2⟩, hnr, h⟩ := Ix.Kernel.exceptBind_ok h
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    have horig1 := nestCtors_origin_s4u
      (fun crest p d k a s fk nd s' => nestPosAt_origin_s4u hctxFind (rootFuel crest) p d k a s s' fk nd)
      hholes
      (fun cA hcA => Or.inl ⟨rfl, rfl, hpfv, rfl, hfresh cs List.mem_cons_self cA hcA⟩)
      hnc horig
    exact nestRootAt_origin_s4u hctxFind hpfv hholes
      (fun cs' hcs' => hfresh cs' (List.mem_cons_of_mem _ hcs')) hnr horig1

/-- `nestSeedsAt` unconditionally preserves `CtorNfOrigin`. -/
theorem nestSeedsAt_origin_s4u {eqLvl : Level → Level → CheckM .anon Bool}
    {seedFuel : NestKey .anon → Nat} {env₁ : Env .anon} {ctx : NestCtx .anon}
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    (hctxFind : ctx.find? = env₁.find?) :
    ∀ {ks : List (NestKey .anon × Nat)} {st st' : NestState .anon},
      nestSeedsAt eqLvl seedFuel ops env ctx ks st = .ok st' →
      CtorNfOrigin env₁ ctx st →
      CtorNfOrigin env₁ ctx st'
  | [], st, st', h, horig => by
    simp only [nestSeedsAt, pure, Except.pure, Except.ok.injEq] at h
    exact h ▸ horig
  | (key, nPc) :: ks, st, st', h, horig => by
    unfold nestSeedsAt at h
    cases hni : nestInstTypeAt eqLvl ctx (ctx.hiAt 0) key with
    | error _ => rw [hni] at h; cases h
    | ok ni =>
      rw [hni] at h; simp only [bind, Except.bind] at h
      cases hck : nestContKeyAt eqLvl ctx ops env (nestPosAt eqLvl ops env ctx (seedFuel key))
          [] 0 key.cname key.lvls key.ds nPc ni.2 st with
      | error _ => rw [hck] at h; cases h
      | ok r =>
        rcases r with ⟨fk, st1⟩
        rw [hck] at h; dsimp only at h
        have horig1 := nestContKeyAt_origin_s4u hctxFind
          (fun p d k a s fk' nd' s' => nestPosAt_origin_s4u hctxFind (seedFuel key) p d k a s s' fk' nd')
          hck horig
        exact nestSeedsAt_origin_s4u hctxFind h horig1

/-- Unconditional `CtorNfOrigin` from `checkBlockPositivityAt` (and optionally `nestSeedsAt`). -/
theorem checkBlockPositivityAt_origin_s4u {eqLvl : Level → Level → CheckM .anon Bool}
    {rootFuel : Expr .anon → Nat} {ops : CheckerOps .anon (CheckM .anon)}
    {env₁ : Env .anon} {p : BlockParts .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {ks : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))} {st : NestState .anon}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none)
    (hpos : checkBlockPositivityAt eqLvl rootFuel ops env₁ env₁.find? p cvTas ctorsAs = .ok (ks, nfs, st)) :
    CtorNfOrigin env₁ ctx st ∧ ctx.find? = env₁.find? ∧ ctx.params.length = p.nP := by
  have hctxFind_and_holes : ctx.find? = env₁.find? ∧ ctx.params.length = p.nP ∧
      (∀ x ∈ ctx.params, ∃ i ty, x = .fvar i ty ∧ i < ctx.nP) ∧
      ∀ h ∈ holes, ∃ i t, h = .fvar i t := by
    unfold blockNestCtx at hctx
    obtain ⟨cv0, _, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    obtain ⟨⟨pvs, rest⟩, hopU, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    have hop := Ix.Kernel.unwrapOr_ok hopU
    obtain ⟨hs, hnhU, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    have hnh := Ix.Kernel.unwrapOr_ok hnhU
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hctx
    obtain ⟨rfl, rfl⟩ := hctx
    obtain ⟨hplen, hpfv⟩ := openPisAtFvars_fvar_bounds_s4u p.toBlockShape.nP 0 hop
    refine ⟨rfl, hplen, fun x hx => ?_, nestHoles_are_fvars_s4u hnh⟩
    obtain ⟨i, ty, rfl, _, hiLt⟩ := hpfv x hx
    exact ⟨i, ty, rfl, by simpa [BlockShape.nestCtx] using hiLt⟩
  unfold checkBlockPositivityAt at hpos
  rw [hctx] at hpos; simp only [bind, Except.bind] at hpos
  obtain ⟨_, _, hpos⟩ := Ix.Kernel.exceptBind_ok hpos
  obtain ⟨⟨outs, st1⟩, hnr, hpos⟩ := Ix.Kernel.exceptBind_ok hpos
  obtain ⟨_, _, hpos⟩ := Ix.Kernel.exceptBind_ok hpos
  simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hpos
  obtain ⟨_, _, rfl⟩ := hpos
  have horig0 : CtorNfOrigin env₁ ctx {} := fun _ he => by simp at he
  exact ⟨nestRootAt_origin_s4u hctxFind_and_holes.1 hctxFind_and_holes.2.2.1 hctxFind_and_holes.2.2.2
    hfresh hnr horig0, hctxFind_and_holes.1, hctxFind_and_holes.2.1⟩

/-- Every `NestCtorNf` in `st.ctorNfs` whose constructor name is fresh in `env₁` (`env₁.find? c = none`)
must have come from `nestRootAt` with `ds = ctx.params` and `lvls = ctx.lps.map .param`, provided
`CtorNfOrigin` holds. -/
theorem primary_ctorNf_ds_eq_of_origin {env₁ : Env .anon} {ctx : NestCtx .anon} {st : NestState .anon}
    (horig : CtorNfOrigin env₁ ctx st)
    {e : NestCtorNf .anon} (he : e ∈ st.ctorNfs.toList)
    (hfresh : env₁.find? e.ctor = none) :
    e.ds = ctx.params ∧ e.lvls = ctx.lps.map .param := by
  rcases horig e he with ⟨hds, hlvls, _⟩ | ⟨cv, nP, nF, hfind, _, _⟩
  · exact ⟨hds, hlvls⟩
  · rw [hfresh] at hfind; cases hfind

/-- Unpacks `targetMajorOfAt` for a primary member `M.member = some m` (and outside `M.member = none`):
gives `M.pfvs`, `M.ds`, `M.lvls`, `M.nPc`, `M.nIdx`, `M.ctors`, and `targetOutsideInst` witness. -/
theorem checkBlockClassesAt_major_shapes
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ : Env .anon}
    {p : BlockShape .anon} {params : List (Expr .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p params ctorsAs = .ok (rd, Ms)) :
    ∀ M ∈ Ms,
      M.pfvs = params ∧
      (∀ m, M.member = some m →
        ∃ ms, p.members[m]? = some ms ∧ ctorsAs[m]? = some M.ctors ∧
          M.lvls = p.lps.map .param ∧ M.ds = params.take p.nP ∧ M.nPc = p.nP ∧ M.nIdx = ms.nIdx) ∧
      (M.member = none →
        M.ds.length = M.nPc ∧
        (∀ x ∈ M.ds, x.bvarB = 0 ∧ x.fvarB ≤ p.nP) ∧
        targetCtorsOf (mkFEnv env₁) M.ind = some (M.nPc, M.ctors) ∧
        nestCtorsResolved env₁.find? M.ind = true ∧
        ∃ cvI capsI ty sI,
          env₁.find? M.ind = some (.indInfo cvI capsI) ∧
          instPisWith M.ds (cvI.type.instantiateLevelParams cvI.levelParams M.lvls) = some ty ∧
          ty.piBinders.1.length = M.nIdx ∧ ty.piBinders.2 = .sort sI) := by
  unfold checkBlockClassesAt at hcls
  cases hcr : classRead p.nP (classNPcOf p (mkFEnv env₁)) p.recs with
  | none => simp [hcr, unwrapOr, bind, Except.bind] at hcls
  | some rd0 =>
    rw [hcr] at hcls
    simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at hcls
    cases hks : rd0.classes.mapM (classKeyOf ops env₁ p.nP params) with
    | error _ => rw [hks] at hcls; cases hcls
    | ok keys =>
      rw [hks] at hcls; dsimp only at hcls
      cases hms : classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params keys with
      | error _ => rw [hms] at hcls; cases hcls
      | ok Ms0 =>
        rw [hms] at hcls; dsimp only at hcls
        split at hcls
        · simp only [Except.ok.injEq, Prod.mk.injEq] at hcls
          obtain ⟨_, rfl⟩ := hcls
          have hgo : ∀ (ks : List (ClassKey .anon)) (xs : List (TargetMajor .anon)),
              classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params ks = .ok xs →
              ∀ M ∈ xs,
                M.pfvs = params ∧
                (∀ m, M.member = some m →
                  ∃ ms, p.members[m]? = some ms ∧ ctorsAs[m]? = some M.ctors ∧
                    M.lvls = p.lps.map .param ∧ M.ds = params.take p.nP ∧ M.nPc = p.nP ∧ M.nIdx = ms.nIdx) ∧
                (M.member = none →
                  M.ds.length = M.nPc ∧
                  (∀ x ∈ M.ds, x.bvarB = 0 ∧ x.fvarB ≤ p.nP) ∧
                  targetCtorsOf (mkFEnv env₁) M.ind = some (M.nPc, M.ctors) ∧
                  nestCtorsResolved env₁.find? M.ind = true ∧
                  ∃ cvI capsI ty sI,
                    env₁.find? M.ind = some (.indInfo cvI capsI) ∧
                    instPisWith M.ds (cvI.type.instantiateLevelParams cvI.levelParams M.lvls) = some ty ∧
                    ty.piBinders.1.length = M.nIdx ∧ ty.piBinders.2 = .sort sI) := by
            intro ks
            induction ks with
            | nil =>
              intro xs h; unfold classMajorsAt at h
              simp only [pure, Except.pure, Except.ok.injEq] at h; subst h; intro _ hm; nomatch hm
            | cons k rest ih =>
              intro xs h
              unfold classMajorsAt at h
              cases htm : targetMajorOfAt semanticEqLvl (mkFEnv env₁) p ctorsAs params params
                  (Expr.mkAppN (.const k.ind k.lvls) k.ds) with
              | error _ => rw [htm] at h; cases h
              | ok M0 =>
                rw [htm] at h; simp only [bind, Except.bind] at h
                cases hp0 : targetMajorPins ops (mkFEnv env₁).env p.nP M0 with
                | error _ => rw [hp0] at h; cases h
                | ok _ =>
                  rw [hp0] at h; dsimp only at h
                  cases hrest : classMajorsAt semanticEqLvl ops (mkFEnv env₁) p ctorsAs params rest with
                  | error _ => rw [hrest] at h; cases h
                  | ok xs' =>
                    rw [hrest] at h; simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
                    intro M hM
                    rcases List.mem_cons.mp hM with rfl | hM'
                    · unfold targetMajorOfAt at htm
                      cases hfn : (Expr.mkAppN (.const k.ind k.lvls) k.ds).getAppFn with
                      | const I us =>
                        rw [hfn] at htm; dsimp only at htm
                        cases hfi : p.memberNames.findIdx? (· == I) with
                        | some t =>
                          rw [hfi] at htm; dsimp only at htm
                          cases hm0 : p.members[t]? with
                          | none => simp [hm0, unwrapOr, bind, Except.bind] at htm
                          | some ms0 =>
                            rw [hm0] at htm; simp only [unwrapOr, bind, Except.bind, pure, Except.pure] at htm
                            cases hc0 : ctorsAs[t]? with
                            | none => simp [hc0] at htm
                            | some c0 =>
                              rw [hc0] at htm; dsimp only at htm
                              split at htm
                              · rename_i hcond
                                simp only [Bool.and_eq_true, beq_iff_eq] at hcond
                                simp only [Except.ok.injEq] at htm; subst htm
                                exact ⟨rfl, fun m hm => by
                                  injection hm with h; subst h
                                  exact ⟨ms0, hm0, hc0, hcond.1, rfl, rfl, rfl⟩,
                                  fun hnone => nomatch hnone⟩
                              · cases htm
                        | none =>
                          rw [hfi] at htm; dsimp only at htm
                          split at htm
                          · cases htm
                          · cases htc : targetCtorsOf (mkFEnv env₁) I with
                            | none => rw [htc] at htm; cases htm
                            | some pair =>
                              rw [htc] at htm; dsimp only at htm
                              split at htm
                              · rename_i hres
                                split at htm
                                · rename_i hdsOk
                                  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at hdsOk
                                  split at htm
                                  · cases hoi : targetOutsideInst (m := CheckM .anon) (mkFEnv env₁) I us _ with
                                    | error _ =>
                                      rw [hoi] at htm; simp only [bind, Except.bind] at htm; cases htm
                                    | ok pair2 =>
                                      rw [hoi] at htm; simp only [bind, Except.bind] at htm
                                      cases heqL : semanticEqLvl pair2.2 p.resSort with
                                      | error _ => rw [heqL] at htm; cases htm
                                      | ok b =>
                                        rw [heqL] at htm; dsimp only at htm
                                        split at htm
                                        · simp only [pure, Except.pure, Except.ok.injEq] at htm; subst htm
                                          refine ⟨rfl, (fun m hm => nomatch hm), fun _ => ?_⟩
                                          refine ⟨hdsOk.1, fun x hx => ?_, htc, ?_, ?_⟩
                                          · have := hdsOk.2 x hx
                                            simp only [decide_eq_true_eq] at this
                                            exact this
                                          · unfold nestCtorsResolved at hres ⊢
                                            simpa [mkFEnv_find?] using hres
                                          · unfold targetOutsideInst at hoi
                                            cases hfind : (mkFEnv env₁).find? I with
                                            | none => rw [hfind] at hoi; cases hoi
                                            | some ci =>
                                              rw [hfind] at hoi
                                              cases ci with
                                              | indInfo cvI capsI =>
                                                rw [mkFEnv_find?] at hfind
                                                dsimp only at hoi
                                                cases hty : instPisWith (List.take pair.1 ((Expr.const k.ind k.lvls).mkAppN k.ds).getAppArgs)
                                                    (cvI.type.instantiateLevelParams cvI.levelParams us) with
                                                | none => rw [hty] at hoi; cases hoi
                                                | some ty =>
                                                  rw [hty] at hoi; dsimp only at hoi
                                                  cases hsI : ty.piBinders.2 with
                                                  | sort sI =>
                                                    rw [hsI] at hoi
                                                    simp only [pure, Except.pure, Except.ok.injEq] at hoi
                                                    rw [← hoi]
                                                    exact ⟨cvI, capsI, ty, sI, hfind, hty, rfl, hsI⟩
                                                  | _ => rw [hsI] at hoi; cases hoi
                                              | _ => cases hoi
                                        · cases htm
                                  · cases htm
                                · cases htm
                              · cases htm
                      | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
                      | letE _ _ _ _ | lit _ | proj _ _ _ => rw [hfn] at htm; cases htm
                    · exact ih xs' hrest M hM'
          exact hgo keys Ms0 hms
        · cases hcls

/-- Primary-member vacuity for `hnfs`: for EVERY primary member `M ∈ Ms` (`M.member = some m`)
whose constructors are fresh in `env₁`, if `CtorNfOrigin env₁ ctx st` holds then every matching
`e ∈ st.ctorNfs` has `e.ds = ctx.params = M.ds`, so `a = b`. -/
theorem ordinaryStage4_hnfs_primary_vacuous
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ : Env .anon}
    {p : BlockShape .anon} {ctx : NestCtx .anon}
    {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {st : NestState .anon} {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    (hplen : ctx.params.length = p.nP)
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (horig : CtorNfOrigin env₁ ctx st)
    {M : TargetMajor .anon} (hM : M ∈ Ms) {m : Nat} (hmem : M.member = some m)
    {e : NestCtorNf .anon} (he : e ∈ st.ctorNfs.toList)
    (hct : M.ctors.any (·.1.name == e.ctor) = true)
    {j : Nat} {a b : Expr .anon} (ha : M.ds[j]? = some a) (hb : e.ds[j]? = some b) :
    a = b := by
  obtain ⟨_, hprim, _⟩ := checkBlockClassesAt_major_shapes hcls M hM
  obtain ⟨ms, _, hctAt, _, hMds, _, _⟩ := hprim m hmem
  obtain ⟨cA, hcAMem, hbeq⟩ := List.any_eq_true.mp hct
  have hctorEq : cA.1.name = e.ctor := beq_iff_eq.mp hbeq
  have hfreshE : env₁.find? e.ctor = none := by
    rw [← hctorEq]
    exact hfresh M.ctors (List.mem_of_getElem? hctAt) cA hcAMem
  have heds : e.ds = ctx.params := (primary_ctorNf_ds_eq_of_origin horig he hfreshE).1
  have hMds' : M.ds = ctx.params := by rw [hMds, List.take_of_length_le (le_of_eq hplen)]
  rw [hMds'] at ha; rw [heds] at hb
  exact Option.some.inj (ha.symm.trans hb)

/-- Unconditional `hnfs` + `classesNfs` for non-nested blocks (`∀ M ∈ Ms, M.member.isSome = true`),
directly from `checkBlockPositivityAt` + `nestSeedsAt` + `checkBlockClassesAt` with ZERO `hinert`! -/
theorem ordinaryStage4_hnfs_and_classesNfs_nonNested_uncond
    {T : OracleTables} (hT : OracleSound T)
    {rootFuel : Expr .anon → Nat} {seedFuel : NestKey .anon → Nat}
    {env₁ : Env .anon} {p : BlockParts .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ks : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {st₀ st : NestState .anon} {seeds : List (NestKey .anon × Nat)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false)
    (hnd : p.toBlockShape.memberNames.Nodup)
    (hft : ∀ ty ∈ cvTas.map (·.type), noMemberConst p.toBlockShape.memberNames ty)
    (hpos : checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
      .ok (ks, nfs, st₀))
    (hseeds : nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx seeds st₀ = .ok st)
    (hcls : checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape
      ctx.params ctorsAs = .ok (rd, Ms))
    (hnonNested : ∀ M ∈ Ms, M.member.isSome = true) :
    let env_ctors := consBlockCtors p.toBlockShape.nP ctorsAs env₁
    (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let a' := absM (targetCanonParams M.pfvs a)
        let b' := absM (targetCanonParams M.pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
          (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
    ∃ Ms',
      classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' ∧
      Ms'.length = Ms.length ∧
      ∀ (j : Nat) (M M' : TargetMajor .anon), Ms[j]? = some M → Ms'[j]? = some M' →
        (∃ es, M' = { M with nfs := es }) ∧
        ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
          targetClassMatch (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type))
            M.pfvs M.lvls M.ds e.lvls e.ds = .ok true →
          e ∈ M'.nfs := by
  obtain ⟨horig₀, hctxFind, hplen⟩ := checkBlockPositivityAt_origin_s4u hctx
    (fun cs hcs c hc => (hfresh cs hcs c hc).1) hpos
  have horig := nestSeedsAt_origin_s4u hctxFind hseeds horig₀
  refine ordinaryStage4_hnfs_and_classesNfs_final hT hfresh hnd hft ?_
  intro M hM e he hct _ j a b ha hb _ _ _ _ absM ca cb hne
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.mp (hnonNested M hM)
  have hab := ordinaryStage4_hnfs_primary_vacuous (p := p.toBlockShape) hplen
    (fun cs hcs c hc => (hfresh cs hcs c hc).1) hcls horig hM hm he hct ha hb
  exact absurd (congrArg (fun z => absM (targetCanonParams M.pfvs z)) hab) hne

/-- General `hnfs` + `classesNfs` discharge directly from `checkBlockPositivityAt` + `nestSeedsAt`:
unconditionally closes ALL primary members (`M.member = some m`), and narrows `InertInfer` strictly
to auxiliary classes (`M.member = none`) with genuinely distinct normalized parameter components. -/
theorem ordinaryStage4_hnfs_and_classesNfs_uncond
    {T : OracleTables} (hT : OracleSound T)
    {rootFuel : Expr .anon → Nat} {seedFuel : NestKey .anon → Nat}
    {env₁ : Env .anon} {p : BlockParts .anon} {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {ks : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {st₀ st : NestState .anon} {seeds : List (NestKey .anon × Nat)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    (hctx : blockNestCtx (m := CheckM .anon) p.toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hfresh : ∀ cs ∈ ctorsAs, ∀ c ∈ cs, env₁.find? c.1.name = none ∧ c.1.name.isProjFnShape = false)
    (hnd : p.toBlockShape.memberNames.Nodup)
    (hft : ∀ ty ∈ cvTas.map (·.type), noMemberConst p.toBlockShape.memberNames ty)
    (hpos : checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find? p cvTas ctorsAs =
      .ok (ks, nfs, st₀))
    (hseeds : nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx seeds st₀ = .ok st)
    (hcls : checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p.toBlockShape
      ctx.params ctorsAs = .ok (rd, Ms))
    (hinertAux : ∀ M ∈ Ms, M.member = none →
      ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let ca := targetCanonParams M.pfvs a
        let cb := targetCanonParams M.pfvs b
        absM ca ≠ absM cb →
          fvarTysMemberFree p.toBlockShape.memberNames ca ∧
          fvarTysMemberFree p.toBlockShape.memberNames cb ∧
          (∃ ta, InertInfer env₁ p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
            (cvTas.map (·.type)) .full (M.pfvs.length + (cvTas.map (·.type)).length) ca ta) ∧
          (∃ tb, InertInfer env₁ p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
            (cvTas.map (·.type)) .full (M.pfvs.length + (cvTas.map (·.type)).length) cb tb)) :
    let env_ctors := consBlockCtors p.toBlockShape.nP ctorsAs env₁
    (∀ M ∈ Ms, ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
      Level.isEquivList M.lvls e.lvls = some true →
      ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
        a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
        let absM := targetAbs p.toBlockShape.memberNames (p.toBlockShape.lps.map .param)
          (targetHoles (cvTas.map (·.type)) M.pfvs.length)
        let a' := absM (targetCanonParams M.pfvs a)
        let b' := absM (targetCanonParams M.pfvs b)
        a' ≠ b' →
          (∃ ta, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) a' ta) ∧
          (∃ tb, rulesJ.infer env_ctors (M.pfvs.length + (cvTas.map (·.type)).length) b' tb)) ∧
    ∃ Ms',
      classesNfs (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' ∧
      Ms'.length = Ms.length ∧
      ∀ (j : Nat) (M M' : TargetMajor .anon), Ms[j]? = some M → Ms'[j]? = some M' →
        (∃ es, M' = { M with nfs := es }) ∧
        ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
          targetClassMatch (oracleOps T) env_ctors p.toBlockShape (cvTas.map (·.type))
            M.pfvs M.lvls M.ds e.lvls e.ds = .ok true →
          e ∈ M'.nfs := by
  obtain ⟨horig₀, hctxFind, hplen⟩ := checkBlockPositivityAt_origin_s4u hctx
    (fun cs hcs c hc => (hfresh cs hcs c hc).1) hpos
  have horig := nestSeedsAt_origin_s4u hctxFind hseeds horig₀
  refine ordinaryStage4_hnfs_and_classesNfs_final hT hfresh hnd hft ?_
  intro M hM e he hct hlv j a b ha hb hba hbb hfa hfb absM ca cb hne
  cases hm : M.member with
  | some m =>
    have hab := ordinaryStage4_hnfs_primary_vacuous (p := p.toBlockShape) hplen
      (fun cs hcs c hc => (hfresh cs hcs c hc).1) hcls horig hM hm he hct ha hb
    exact absurd (congrArg (fun z => absM (targetCanonParams M.pfvs z)) hab) hne
  | none =>
    exact hinertAux M hM hm e he hct hlv j a b ha hb hba hbb hfa hfb hne

/-! ## Section 3 & Section 4: Telescope Helpers, `classesCtors` & Unconditional `prefixBinders` (Items 3 & 4) -/

private theorem stripPis_instantiate1_isSome_s4u :
    ∀ (n : Nat) {e v : Expr .anon} (k : Nat),
      (e.stripPis n).isSome = true → ((e.instantiate1 v k).stripPis n).isSome = true
  | 0, _, _, _, _ => rfl
  | n + 1, .forallE t b m, v, k, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map]
    exact stripPis_instantiate1_isSome_s4u n (k + 1) h
  | _ + 1, .bvar _, _, _, h | _ + 1, .fvar _ _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _ _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, h | _ + 1, .lit _, _, _, h | _ + 1, .proj _ _ _, _, _, h => by
    simp [Expr.stripPis] at h

theorem openPisAtFvars_isSome_of_stripPis_s4u :
    ∀ (n : Nat) {e : Expr .anon} (d : Nat),
      (e.stripPis n).isSome = true → (openPisAtFvars n e d).isSome = true
  | 0, _, _, _ => rfl
  | n + 1, .forallE t b _, d, h => by
    simp only [Expr.stripPis, Option.isSome_map] at h
    have h' := openPisAtFvars_isSome_of_stripPis_s4u n (d + 1)
      (stripPis_instantiate1_isSome_s4u n (v := .fvar d t) 0 h)
    obtain ⟨⟨fvs, rest⟩, hop⟩ := Option.isSome_iff_exists.mp h'
    simp [openPisAtFvars, hop]
  | _ + 1, .bvar _, _, h | _ + 1, .fvar _ _, _, h | _ + 1, .sort _, _, h
  | _ + 1, .const _ _, _, h | _ + 1, .app _ _, _, h | _ + 1, .lam _ _ _, _, h
  | _ + 1, .letE _ _ _ _, _, h | _ + 1, .lit _, _, h | _ + 1, .proj _ _ _, _, h => by
    simp [Expr.stripPis] at h

theorem instPisWith_stripPis_s4u :
    ∀ (as : List (Expr .anon)) (n : Nat) {e : Expr .anon},
      (e.stripPis (as.length + n)).isSome = true →
      ∃ ty, instPisWith as e = some ty ∧ (ty.stripPis n).isSome = true
  | [], n, e, h => ⟨e, rfl, by simpa using h⟩
  | a :: as, n, .forallE t b _, h => by
    simp only [List.length_cons] at h
    rw [show as.length + 1 + n = (as.length + n) + 1 by omega] at h
    simp only [Expr.stripPis, Option.isSome_map] at h
    obtain ⟨ty, hinst, hst⟩ := instPisWith_stripPis_s4u as n (stripPis_instantiate1_isSome_s4u _ (v := a) 0 h)
    exact ⟨ty, by simpa [instPisWith] using hinst, hst⟩
  | _ :: as, n, .bvar _, h | _ :: as, n, .fvar _ _, h | _ :: as, n, .sort _, h
  | _ :: as, n, .const _ _, h | _ :: as, n, .app _ _, h | _ :: as, n, .lam _ _ _, h
  | _ :: as, n, .letE _ _ _ _, h | _ :: as, n, .lit _, h | _ :: as, n, .proj _ _ _, h => by
    simp only [List.length_cons] at h
    rw [show as.length + 1 + n = (as.length + n) + 1 by omega] at h
    simp [Expr.stripPis] at h

private theorem piBinders_stripPis_isSome_s4u :
    ∀ (e : Expr .anon), (e.stripPis e.piBinders.1.length).isSome = true
  | .forallE t b bm => by
    simp only [Expr.piBinders, List.length_cons, Expr.stripPis, Option.isSome_map]
    exact piBinders_stripPis_isSome_s4u b
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ => rfl

private theorem openPisAtFvars_stripPis_and_fvars_s4u :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      fvs.length = n ∧ (e.stripPis n).isSome = true ∧
      ∀ v ∈ fvs, ∃ j ty, v = .fvar j ty
  | 0, _, _, fvs, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by rw [← h.1]; rfl, rfl, fun v hv => by rw [← h.1] at hv; cases hv⟩
  | n + 1, .forallE t b _, d, fvs, rest, h => by
    simp only [openPisAtFvars] at h
    cases h' : openPisAtFvars n (b.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [h'] at h; cases h
    | some p =>
      rw [h'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨hlen, hst, hfvs⟩ := openPisAtFvars_stripPis_and_fvars_s4u n h'
      have hstB : (b.stripPis n).isSome = true := by
        have hgo : ∀ (k : Nat) (x v : Expr .anon) (j : Nat),
            ((x.instantiate1 v j).stripPis k).isSome = true →
            (∀ a b m, v ≠ .forallE a b m) → (x.stripPis k).isSome = true := by
          intro k; induction k with
          | zero => intro _ _ _ _ _; rfl
          | succ k ihk =>
            intro x v j hx hnv
            cases x with
            | forallE t' b' m' =>
              simp only [Expr.instantiate1, Expr.stripPis, Option.isSome_map] at hx ⊢
              exact ihk b' v (j + 1) hx hnv
            | bvar i =>
              simp only [Expr.instantiate1] at hx
              split at hx
              · cases hv : v with
                | forallE a b m => exact absurd hv (hnv a b m)
                | _ => rw [hv] at hx; simp [Expr.stripPis] at hx
              · split at hx <;> simp [Expr.stripPis] at hx
            | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
            | letE _ _ _ _ | lit _ | proj _ _ _ => simp [Expr.instantiate1, Expr.stripPis] at hx
        exact hgo n b (.fvar d t) 0 hst (fun _ _ _ h => nomatch h)
      refine ⟨by rw [← h.1]; simp [hlen], by simp [Expr.stripPis, hstB], fun v hv => ?_⟩
      rw [← h.1] at hv
      rcases List.mem_cons.mp hv with rfl | hv'
      · exact ⟨d, t, rfl⟩
      · exact hfvs v hv'
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

/-- `targetPiDomsWith` evaluated on the `fvs` produced by `openPisAtFvars` returns literally
`fvs.map Expr.fvarTypeD`. -/
theorem targetPiDomsWith_of_openPisAtFvars_s4u :
    ∀ (n : Nat) {e : Expr .anon} {d : Nat} {fvs : List (Expr .anon)} {rest : Expr .anon},
      openPisAtFvars n e d = some (fvs, rest) →
      targetPiDomsWith fvs e = some (fvs.map Expr.fvarTypeD)
  | 0, _, _, fvs, _, h => by
    simp only [openPisAtFvars, Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.1]; rfl
  | n + 1, .forallE t b _, d, fvs, rest, h => by
    simp only [openPisAtFvars] at h
    cases h' : openPisAtFvars n (b.instantiate1 (.fvar d t)) (d + 1) with
    | none => rw [h'] at h; cases h
    | some p =>
      rw [h'] at h; simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      simp [targetPiDomsWith, targetPiDomsWith_of_openPisAtFvars_s4u n h', Expr.fvarTypeD]
  | _ + 1, .bvar _, _, _, _, h | _ + 1, .fvar _ _, _, _, _, h | _ + 1, .sort _, _, _, _, h
  | _ + 1, .const _ _, _, _, _, h | _ + 1, .app _ _, _, _, _, h | _ + 1, .lam _ _ _, _, _, _, h
  | _ + 1, .letE _ _ _ _, _, _, _, h | _ + 1, .lit _, _, _, _, h | _ + 1, .proj _ _ _, _, _, _, h => by
    simp [openPisAtFvars] at h

private inductive SamePiSkeleton : Expr .anon → Expr .anon → Prop where
  | forallE {t₁ t₂ b₁ b₂ : Expr .anon} {m₁ m₂ : BinderMeta} :
      SamePiSkeleton t₁ t₂ → SamePiSkeleton b₁ b₂ →
      SamePiSkeleton (.forallE t₁ b₁ m₁) (.forallE t₂ b₂ m₂)
  | nonForall {e₁ e₂ : Expr .anon} :
      (∀ t b m, e₁ ≠ .forallE t b m) → (∀ t b m, e₂ ≠ .forallE t b m) →
      SamePiSkeleton e₁ e₂

private theorem samePiSkeleton_refl : ∀ (e : Expr .anon), SamePiSkeleton e e
  | .forallE t b _ => .forallE (samePiSkeleton_refl t) (samePiSkeleton_refl b)
  | .bvar _ | .fvar _ _ | .sort _ | .const _ _ | .app _ _ | .lam _ _ _
  | .letE _ _ _ _ | .lit _ | .proj _ _ _ =>
    .nonForall (fun _ _ _ h => nomatch h) (fun _ _ _ h => nomatch h)

private theorem samePiSkeleton_instantiate1 {v₁ v₂ : Expr .anon}
    (hv₁ : ∀ a b m, v₁ ≠ .forallE a b m) (hv₂ : ∀ a b m, v₂ ≠ .forallE a b m) :
    ∀ {e₁ e₂ : Expr .anon} (k : Nat),
      SamePiSkeleton e₁ e₂ →
      SamePiSkeleton (e₁.instantiate1 v₁ k) (e₂.instantiate1 v₂ k)
  | .forallE t₁ b₁ m₁, .forallE t₂ b₂ m₂, k, .forallE ht hb =>
    .forallE (samePiSkeleton_instantiate1 hv₁ hv₂ k ht) (samePiSkeleton_instantiate1 hv₁ hv₂ (k + 1) hb)
  | e₁, e₂, k, .nonForall h₁ h₂ => by
    refine .nonForall ?_ ?_
    · cases e₁ with
      | forallE t b m => exact absurd rfl (h₁ t b m)
      | bvar i =>
        simp only [Expr.instantiate1]
        split
        · exact hv₁
        · split <;> exact fun _ _ _ h => nomatch h
      | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => exact fun _ _ _ h => nomatch h
    · cases e₂ with
      | forallE t b m => exact absurd rfl (h₂ t b m)
      | bvar i =>
        simp only [Expr.instantiate1]
        split
        · exact hv₂
        · split <;> exact fun _ _ _ h => nomatch h
      | fvar _ _ | sort _ | const _ _ | app _ _ | lam _ _ _
      | letE _ _ _ _ | lit _ | proj _ _ _ => exact fun _ _ _ h => nomatch h

private theorem samePiSkeleton_stripPis_eq :
    ∀ (k : Nat) {e₁ e₂ : Expr .anon},
      SamePiSkeleton e₁ e₂ → (e₁.stripPis k).isSome = (e₂.stripPis k).isSome
  | 0, _, _, _ => rfl
  | k + 1, .forallE _ _ _, .forallE _ _ _, .forallE _ hb => by
    simp only [Expr.stripPis, Option.isSome_map]
    exact samePiSkeleton_stripPis_eq k hb
  | k + 1, e₁, e₂, .nonForall h₁ h₂ => by
    cases e₁ with
    | forallE t b m => exact absurd rfl (h₁ t b m)
    | _ =>
      cases e₂ with
      | forallE t b m => exact absurd rfl (h₂ t b m)
      | _ => rfl

private theorem targetPiDomsWith_skeleton_s4u :
    ∀ (fvs fvs0 : List (Expr .anon)) {e₁ e₂ : Expr .anon},
      fvs.length = fvs0.length →
      (∀ v ∈ fvs, ∀ a b m, v ≠ .forallE a b m) →
      (∀ v ∈ fvs0, ∀ a b m, v ≠ .forallE a b m) →
      SamePiSkeleton e₁ e₂ →
      (e₁.stripPis fvs.length).isSome = true →
      ∃ ws ws0,
        targetPiDomsWith fvs e₁ = some ws ∧
        targetPiDomsWith fvs0 e₂ = some ws0 ∧
        ws.length = fvs.length ∧
        ws0.length = fvs0.length ∧
        ∀ i, SamePiSkeleton (ws.getD i default) (ws0.getD i default) := by
  intro fvs
  induction fvs with
  | nil =>
    intro fvs0 e₁ e₂ hlen _ _ _ _
    cases fvs0 with
    | nil => exact ⟨[], [], rfl, rfl, rfl, rfl, fun _ => samePiSkeleton_refl default⟩
    | cons _ _ => simp at hlen
  | cons v vs ih =>
    intro fvs0 e₁ e₂ hlen hv1 hv2 hsk hst
    cases fvs0 with
    | nil => simp at hlen
    | cons v0 vs0 =>
      cases hsk with
      | @forallE t₁ t₂ b₁ b₂ m₁ m₂ ht hb =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        simp only [List.length_cons, Expr.stripPis, Option.isSome_map] at hst
        have hst1 := stripPis_instantiate1_isSome_s4u vs.length (v := v) 0 hst
        have hsk1 := samePiSkeleton_instantiate1 (hv1 v List.mem_cons_self) (hv2 v0 List.mem_cons_self) 0 hb
        obtain ⟨ws, ws0, h1, h2, hl1, hl2, hskW⟩ := ih vs0 hlen
          (fun x hx => hv1 x (List.mem_cons_of_mem _ hx))
          (fun x hx => hv2 x (List.mem_cons_of_mem _ hx)) hsk1 hst1
        refine ⟨t₁ :: ws, t₂ :: ws0, by simp [targetPiDomsWith, h1], by simp [targetPiDomsWith, h2],
          by simp [hl1], by simp [hl2], fun i => ?_⟩
        cases i with
        | zero => exact ht
        | succ i' => simpa [List.getD] using hskW i'
      | @nonForall e₁ e₂ hn₁ _ =>
        cases e₁ with
        | forallE t b m => exact absurd rfl (hn₁ t b m)
        | _ => simp [List.length_cons, Expr.stripPis] at hst

private theorem targetPiDomsWith_isSome_and_stripPis_s4u
    (fvs fvs0 : List (Expr .anon)) {e : Expr .anon}
    (hlen : fvs.length = fvs0.length)
    (hv1 : ∀ v ∈ fvs, ∀ a b m, v ≠ .forallE a b m)
    (hv2 : ∀ v ∈ fvs0, ∀ a b m, v ≠ .forallE a b m)
    (hst : (e.stripPis fvs.length).isSome = true) :
    ∃ ws ws0,
      targetPiDomsWith fvs e = some ws ∧
      targetPiDomsWith fvs0 e = some ws0 ∧
      ws.length = fvs.length ∧
      ws0.length = fvs0.length ∧
      ∀ i k, ((ws.getD i default).stripPis k).isSome = ((ws0.getD i default).stripPis k).isSome := by
  obtain ⟨ws, ws0, h1, h2, hl1, hl2, hsk⟩ :=
    targetPiDomsWith_skeleton_s4u fvs fvs0 hlen hv1 hv2 (samePiSkeleton_refl e) hst
  exact ⟨ws, ws0, h1, h2, hl1, hl2, fun i k => samePiSkeleton_stripPis_eq k (hsk i)⟩

private theorem targetMajorNfs_mem_inv_s4u
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {p : BlockShape .anon}
    {formerTys pfvs ds : List (Expr .anon)} {us : List Level}
    {ctors : List (ConstantVal .anon × Nat)} :
    ∀ {tbl es : List (NestCtorNf .anon)},
      targetMajorNfs ops env p formerTys pfvs us ds ctors tbl = .ok es →
      ∀ e ∈ es, e ∈ tbl ∧ ds.length = e.ds.length
  | [], es, h => by
    simp only [targetMajorNfs, pure, Except.pure, Except.ok.injEq] at h
    subst h; intro _ he; nomatch he
  | x :: rest, es, h => by
    unfold targetMajorNfs at h
    cases hrest : targetMajorNfs ops env p formerTys pfvs us ds ctors rest with
    | error _ => rw [hrest] at h; cases h
    | ok es' =>
      rw [hrest] at h; simp only [bind, Except.bind] at h
      split at h
      · cases hcm : targetClassMatch ops env p formerTys pfvs us ds x.lvls x.ds with
        | error _ => rw [hcm] at h; cases h
        | ok b =>
          rw [hcm] at h; dsimp only at h
          cases b with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
            subst h
            intro e he
            obtain ⟨hm, hl⟩ := targetMajorNfs_mem_inv_s4u hrest e he
            exact ⟨List.mem_cons_of_mem _ hm, hl⟩
          | true =>
            simp only [↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
            subst h
            intro e he
            rcases List.mem_cons.mp he with rfl | he'
            · unfold targetClassMatch at hcm
              cases hlv : Level.isEquivList us e.lvls with
              | none => rw [hlv] at hcm; cases hcm
              | some bl =>
                rw [hlv] at hcm
                cases bl with
                | false => simp [pure, Except.pure] at hcm
                | true =>
                  have hlenEq : ds.length = e.ds.length := by
                    have hgo : ∀ (xs ys : List (Expr .anon)),
                        targetParamsDefEq ops env (pfvs.length + formerTys.length)
                          (targetAbs p.memberNames (p.lps.map .param) (targetHoles formerTys pfvs.length))
                          pfvs xs ys = .ok true → xs.length = ys.length := by
                      intro xs
                      induction xs with
                      | nil =>
                        intro ys h0; cases ys with
                        | nil => rfl
                        | cons _ _ => simp [targetParamsDefEq, pure, Except.pure] at h0
                      | cons a as ih =>
                        intro ys h0; cases ys with
                        | nil => simp [targetParamsDefEq, pure, Except.pure] at h0
                        | cons b bs =>
                          unfold targetParamsDefEq at h0
                          split at h0
                          · dsimp only at h0
                            split at h0
                            · exact congrArg Nat.succ (ih bs h0)
                            · obtain ⟨_, _, h0⟩ := Ix.Kernel.exceptBind_ok h0
                              obtain ⟨_, _, h0⟩ := Ix.Kernel.exceptBind_ok h0
                              obtain ⟨ok, _, h0⟩ := Ix.Kernel.exceptBind_ok h0
                              split at h0
                              · exact congrArg Nat.succ (ih bs h0)
                              · simp [pure, Except.pure] at h0
                          · simp [pure, Except.pure] at h0
                    exact hgo ds e.ds hcm
                  exact ⟨List.mem_cons_self, hlenEq⟩
            · obtain ⟨hm, hl⟩ := targetMajorNfs_mem_inv_s4u hrest e he'
              exact ⟨List.mem_cons_of_mem _ hm, hl⟩
      · simp only [pure, Except.pure, Except.ok.injEq] at h; subst h
        intro e he
        obtain ⟨hm, hl⟩ := targetMajorNfs_mem_inv_s4u hrest e he
        exact ⟨List.mem_cons_of_mem _ hm, hl⟩

/-- Unconditional `instPisWith M.ds (targetCtorAt M cA.1)` discharge:
from `BlockCtorsRunJ` + `CtorNfOrigin` + `checkBlockClassesAt` + `classesNfs`, EVERY class `M ∈ Ms'`
and EVERY constructor `cA ∈ M.ctors` (having an entry `e0 ∈ M.nfs` with `e0.ctor = cA.1.name` when
`M.member = none`) satisfies `instPisWith M.ds (targetCtorAt M cA.1) = some tyD` with
`(tyD.stripPis cA.2).isSome = true` (NO `StoreAr` or `FormerCaps` required!). -/
theorem classesNfs_instPisWith_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ env_ctors : Env .anon}
    {p : BlockShape .anon} {ctx : NestCtx .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    {formerTys : List (Expr .anon)} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    (hplen : ctx.params.length = p.nP)
    (hcvLen : cvTas.length = p.members.length)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors p formerTys st.ctorNfs.toList Ms = .ok Ms') :
    ∀ M ∈ Ms', ∀ cA ∈ M.ctors,
      (M.member = none → ∃ e0 ∈ M.nfs, e0.ctor = cA.1.name) →
      ∃ tyD, instPisWith M.ds (targetCtorAt M cA.1) = some tyD ∧
        (tyD.stripPis cA.2).isSome = true := by
  obtain ⟨hlenNfs, hAtNfs⟩ := classesNfs_run hnfs
  intro M' hM' cA hcA he0Aux
  obtain ⟨i, hiM', hEqM'⟩ := List.mem_iff_getElem.mp hM'
  have hiMs : i < Ms.length := hlenNfs ▸ hiM'
  obtain ⟨nfs, hM'At, htmn⟩ := hAtNfs i (Ms[i]'hiMs) (List.getElem?_eq_getElem hiMs)
  have hM'Eq : M' = { Ms[i]'hiMs with nfs := nfs } := by
    have h1 : Ms'[i]? = some M' := by rw [List.getElem?_eq_getElem hiM', hEqM']
    exact Option.some.inj (h1.symm.trans hM'At)
  subst hM'Eq
  set M := Ms[i]'hiMs
  obtain ⟨_, hprim, hout⟩ := checkBlockClassesAt_major_shapes hcls M (List.getElem_mem hiMs)
  cases hm : M.member with
  | some m =>
    obtain ⟨ms, hmsAt, hctAt, _, hMds, _, _⟩ := hprim m hm
    have hmLt : m < p.members.length := (List.getElem?_eq_some_iff.mp hmsAt).1
    have hzipAt : (p.members.zip cvTas)[m]? = some (ms, cvTas[m]'(hcvLen.symm ▸ hmLt)) := by
      rw [List.getElem?_zip_eq_some]
      exact ⟨hmsAt, List.getElem?_eq_getElem (hcvLen.symm ▸ hmLt)⟩
    obtain ⟨ctorsA, sortss, hctA', _, hdeclCtors⟩ := hCtors.2.2 m _ hzipAt
    have hctEq : ctorsA = M.ctors := Option.some.inj (hctA'.symm.trans hctAt)
    subst hctEq
    obtain ⟨k, hkAt⟩ := List.getElem?_of_mem hcA
    have hkLt : k < ms.ctors.length := hdeclCtors.1 ▸ (List.getElem?_eq_some_iff.mp hkAt).1
    obtain ⟨hnFEq, sorts, _, _, ⟨cbs, cbody, hstrip, _⟩, _⟩ :=
      hdeclCtors.2.2 k _ cA (List.getElem?_eq_getElem hkLt) hkAt
    have hMdsLen : M.ds.length = p.nP := by rw [hMds, List.length_take, hplen, Nat.min_self]
    have hst : (cA.1.type.stripPis (M.ds.length + cA.2)).isSome = true := by
      rw [hMdsLen, hnFEq, hstrip]; rfl
    obtain ⟨tyD, hinst, hstD⟩ := instPisWith_stripPis_s4u M.ds cA.2 hst
    exact ⟨tyD, by simpa [targetCtorAt, hm] using hinst, hstD⟩
  | none =>
    obtain ⟨hdsLen, _, htc, _, _⟩ := hout hm
    obtain ⟨e0, he0Mem, he0Ctor⟩ := he0Aux hm
    obtain ⟨he0Tbl, hlenDs⟩ := targetMajorNfs_mem_inv_s4u htmn e0 he0Mem
    obtain ⟨_, hallC⟩ := Ix.Kernel.Semantics.nestContainer_entries htc
    obtain ⟨nm, ci, nPx, hfn, hent⟩ := hallC cA hcA
    dsimp only at hfn
    rw [Ix.Kernel.mkFEnv_find?] at hfn
    obtain ⟨rfl, _, _, _, _, _⟩ := Ix.Kernel.Semantics.nestCtorEntry_some hent
    have hname : cA.1.name = nm := env_find?_name_s4u hfn
    rw [← hname] at hfn
    have hst0 : (cA.1.type.stripPis (M.ds.length + cA.2)).isSome = true := by
      rcases horig e0 he0Tbl with ⟨_, _, hnone⟩ | ⟨cv', nPx', nF', hfind', hst', _⟩
      · rw [he0Ctor, hfn] at hnone; cases hnone
      · rw [he0Ctor, hfn] at hfind'
        obtain ⟨rfl, rfl, rfl⟩ := ConstantInfo.ctorInfo.inj (Option.some.inj hfind')
        rwa [hlenDs]
    have hstInst : ((cA.1.type.instantiateLevelParams cA.1.levelParams M.lvls).stripPis (M.ds.length + cA.2)).isSome = true :=
      Expr.stripPis_instantiateLevelParams_isSome cA.1.levelParams M.lvls (M.ds.length + cA.2) hst0
    obtain ⟨tyD, hinst, hstD⟩ := instPisWith_stripPis_s4u M.ds cA.2 hstInst
    exact ⟨tyD, by simpa [targetCtorAt, hm] using hinst, hstD⟩

/-- Unconditional `ClassGen.major` non-emptiness: from `BlockIndsRunJ` +
`checkBlockClassesAt` + `classesNfs` + `classFormerTy`, `(g0.major c d).isSome = true` (and hence
`(g0.motiveTy c d).isSome = true`) holds for EVERY class `c < Ms'.length` and EVERY depth `d`. -/
theorem classGen_major_isSome_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env env₁ env_ctors : Env .anon}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params formerTys formerTysC : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    (hplen : params.length = (p₀.complete p₁).nP)
    (hInds : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
      params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors (p₀.complete p₁).toBlockShape formerTys tbl Ms = .ok Ms')
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC)
    (henvExt : EnvExt env₁ env_ctors) :
    let p := (p₀.complete p₁).toBlockShape
    let g0 : ClassGen .anon := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, []⟩
    ∀ c < Ms'.length, ∀ d : Nat, (g0.major c d).isSome = true ∧ (g0.motiveTy c d).isSome = true := by
  intro p g0 c hc d
  obtain ⟨hlenNfs, hAtNfs⟩ := classesNfs_run hnfs
  have hcMs : c < Ms.length := hlenNfs ▸ hc
  obtain ⟨nfs, hM'At, _⟩ := hAtNfs c (Ms[c]'hcMs) (List.getElem?_eq_getElem hcMs)
  have hgetD : g0.cls.getD c default = { Ms[c]'hcMs with nfs := nfs } := by
    simp [g0, List.getD_eq_getElem?_getD, hM'At]
  obtain ⟨ftyC, hftyAt, hcfTy⟩ := Ix.Kernel.mapM_ok_getElem? hformers c _ hM'At
  have hgetFty : g0.formerTys.getD c default = ftyC := by
    simp [g0, List.getD_eq_getElem?_getD, hftyAt]
  obtain ⟨_, hprim, hout⟩ := checkBlockClassesAt_major_shapes hcls (Ms[c]'hcMs) (List.getElem_mem hcMs)
  have hmajSome : (g0.major c d).isSome = true := by
    unfold ClassGen.major
    dsimp only
    rw [hgetD]
    cases hm : (Ms[c]'hcMs).member with
    | some m =>
      obtain ⟨ms, hmsAt, _, _, hMds, _, hMnIdx⟩ := hprim m hm
      unfold classFormerTy at hcfTy
      simp only [hm, pure, Except.pure, Except.ok.injEq] at hcfTy
      obtain ⟨ms0, rest, cvTa0, s0, cvs, hmemEq, htele0, hteles, _, hp₁Eq, hcvTasEq, _⟩ := hInds
      have hnpEq : p.nP = p₀.nP := by simp [p, hp₁Eq, BlockShape.withSorts]
      have hmembersEq : p.members = p₀.members := by
        simp [p, hp₁Eq, BlockShape.withSorts]
      rw [hmembersEq, hmemEq] at hmsAt
      have hstripM : ((cvTas.getD m default).type.stripPis (p.nP + ms.nIdx)).isSome = true := by
        cases m with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hmsAt
          subst ms
          obtain ⟨_, bs, _, _, _, hst0⟩ := htele0
          rw [hcvTasEq]; simp [List.getD_eq_getElem?_getD, hnpEq, hst0]
        | succ m' =>
          simp only [List.getElem?_cons_succ] at hmsAt
          obtain ⟨q, hqAt, _, bs, _, _, _, hstQ⟩ := hteles.2 m' ms hmsAt
          have hcvAt : cvTas[m' + 1]? = some q.1 := by
            rw [hcvTasEq]; simp [List.getElem?_cons_succ, hqAt]
          simp [List.getD_eq_getElem?_getD, hcvAt, hnpEq, hstQ]
      have hMdsLen : (Ms[c]'hcMs).ds.length = p.nP := by
        rw [hMds, List.length_take, hplen, Nat.min_self]
      have hst : ((cvTas.getD m default).type.stripPis ((Ms[c]'hcMs).ds.length + ms.nIdx)).isSome = true := by
        rwa [hMdsLen]
      obtain ⟨ty, hinst, hstTy⟩ := instPisWith_stripPis_s4u (Ms[c]'hcMs).ds ms.nIdx hst
      have hop := openPisAtFvars_isSome_of_stripPis_s4u ms.nIdx d hstTy
      obtain ⟨⟨ifs, body⟩, hopEq⟩ := Option.isSome_iff_exists.mp hop
      rw [hgetFty, ← hcfTy]; dsimp only
      rw [hinst]; dsimp only [bind, Option.bind]
      rw [hMnIdx, hopEq]; rfl
    | none =>
      obtain ⟨_, _, _, _, cvI, capsI, ty, sI, hfind1, hinst, hlenIdx, _⟩ := hout hm
      have hfind2 : (mkFEnv env_ctors).find? (Ms[c]'hcMs).ind = some (.indInfo cvI capsI) := by
        rw [mkFEnv_find?]; exact henvExt.find hfind1
      unfold classFormerTy at hcfTy
      simp only [hm, hfind2, pure, Except.pure, Except.ok.injEq] at hcfTy
      have hstTy : (ty.stripPis (Ms[c]'hcMs).nIdx).isSome = true := by
        rw [← hlenIdx]; exact piBinders_stripPis_isSome_s4u ty
      have hop := openPisAtFvars_isSome_of_stripPis_s4u (Ms[c]'hcMs).nIdx d hstTy
      obtain ⟨⟨ifs, body⟩, hopEq⟩ := Option.isSome_iff_exists.mp hop
      rw [hgetFty, ← hcfTy]; dsimp only
      rw [hinst]; dsimp only [bind, Option.bind]
      rw [hopEq]; rfl
  refine ⟨hmajSome, ?_⟩
  obtain ⟨⟨ifs, maj⟩, hmajEq⟩ := Option.isSome_iff_exists.mp hmajSome
  simp [ClassGen.motiveTy, hmajEq]

private theorem classFieldsAgree_stripPis_s4u
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon} {p : BlockShape .anon}
    {formerTys : List (Expr .anon)} {Ms : List (TargetMajor .anon)} {fvs : List (Expr .anon)}
    {ctor : Key .anon} {e0 : NestCtorNf .anon} {E : List (NestCtorNf .anon)}
    (he0 : E.head? = some e0) :
    ∀ (base : Nat) (ks : List ClassField),
      classFieldsAgree ops env p formerTys Ms fvs ctor E base ks = .ok () →
      ∀ (j t tele : Nat), ks[j]? = some (.recursive t tele) →
        ∃ f₀, ((targetPiDomsWith fvs e0.ty).getD [])[base + j]? = some f₀ ∧
          (f₀.stripPis tele).isSome = true
  | _, [], _, _, _, _, hj => nomatch hj
  | base, .ordinary :: ks, h, j, t, tele, hj => by
    unfold classFieldsAgree at h
    cases j with
    | zero => simp at hj
    | succ j' =>
      simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using
        classFieldsAgree_stripPis_s4u he0 (base + 1) ks h j' t tele hj
  | base, .recursive t' tele' :: ks, h, j, t, tele, hj => by
    unfold classFieldsAgree at h
    obtain ⟨⟨teleB, leaf⟩, hspU, h⟩ := Ix.Kernel.exceptBind_ok h
    have hsp := Ix.Kernel.unwrapOr_ok hspU
    dsimp only at h
    split at h
    · obtain ⟨_, hna, h⟩ := Ix.Kernel.exceptBind_ok h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, ClassField.recursive.injEq] at hj
        obtain ⟨rfl, rfl⟩ := hj
        cases E with
        | nil => simp at he0
        | cons e' es =>
          simp only [List.head?_cons, Option.some.injEq] at he0
          subst e'
          unfold classNodesAgree at hna
          cases hf₀ : ((targetPiDomsWith fvs e0.ty).getD [])[base]? with
          | none => rw [hf₀] at hna; cases hna
          | some f₀ =>
            rw [hf₀] at hna; dsimp only at hna
            obtain ⟨b, hk53, hna⟩ := Ix.Kernel.exceptBind_ok hna
            cases b with
            | false => simp [bind, Except.bind, throw] at hna
            | true =>
              have hteleLen : teleB.length = tele' := by
                have hgo : ∀ (n : Nat) (x : Expr .anon) (bs : List (Expr .anon × BinderMeta)) (r : Expr .anon),
                    x.stripPis n = some (bs, r) → bs.length = n := by
                  intro n; induction n with
                  | zero => intro _ _ _ h0; simp [Expr.stripPis] at h0; obtain ⟨rfl, _⟩ := h0; rfl
                  | succ n ihn =>
                    intro x bs r h0
                    cases x with
                    | forallE _ b _ =>
                      simp only [Expr.stripPis] at h0
                      cases hb : b.stripPis n with
                      | none => rw [hb] at h0; cases h0
                      | some q =>
                        rw [hb] at h0; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
                        rw [← h0.1]; exact congrArg Nat.succ (ihn b q.1 q.2 hb)
                    | _ => simp [Expr.stripPis] at h0
                exact hgo tele' _ teleB leaf hsp
              unfold targetK53 at hk53
              rw [hteleLen] at hk53
              cases hfsp : f₀.stripPis tele' with
              | none => rw [hfsp] at hk53; simp [pure, Except.pure] at hk53
              | some _ => exact ⟨f₀, by simp, by simp [hfsp]⟩
      | succ j' =>
        simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using
          classFieldsAgree_stripPis_s4u he0 (base + 1) ks h j' t tele hj
    · simp [throw, bind, Except.bind] at h

/-- Unconditional `ClassGen.minorTy` non-emptiness: from `BlockCtorsRunJ` + `CtorNfOrigin` +
`checkBlockClassesAt` + `classesNfs` + `classesCtors`, EVERY constructor `x` in `ctors.getD c []`
satisfies `(g0.minorTy c x d).isSome = true` at EVERY depth `d`! -/
theorem classGen_minorTy_isSome_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ env_ctors : Env .anon}
    {p : BlockShape .anon} {ctx : NestCtx .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    {formerTys formerTysC : List (Expr .anon)} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    (hplen : ctx.params.length = p.nP)
    (hcvLen : cvTas.length = p.members.length)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors p formerTys st.ctorNfs.toList Ms = .ok Ms')
    (hctors : classesCtors ops env_ctors p formerTys rd Ms' 0 Ms' = .ok ctors) :
    let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, []⟩
    ∀ (c : Nat) (x : ClassCtor .anon),
      c < Ms'.length → x ∈ ctors.getD c [] → ∀ d : Nat, (g0.minorTy c x d).isSome = true := by
  intro g0 c x hc hx d
  obtain ⟨hlenCt, hAtCt⟩ := classesCtors_run hctors
  obtain ⟨xs, hxsAt, hctOf⟩ := hAtCt c (Ms'[c]'hc) (List.getElem?_eq_getElem hc)
  have hxInXs : x ∈ xs := by simpa [List.getD_eq_getElem?_getD, hxsAt] using hx
  obtain ⟨hlenOf, hAtOf⟩ := classCtorsOf_run hctOf
  obtain ⟨k, hkAt⟩ := List.getElem?_of_mem hxInXs
  have hkLt : k < (Ms'[c]'hc).ctors.length := hlenOf ▸ (List.getElem?_eq_some_iff.mp hkAt).1
  obtain ⟨x', hx'At, ⟨run⟩⟩ := hAtOf k _ (List.getElem?_eq_getElem hkLt)
  have hxEq : x = x' := Option.some.inj (hkAt.symm.trans hx'At)
  subst hxEq
  have hMgetD : Ms'.getD c default = Ms'[c]'hc := by simp [List.getD_eq_getElem?_getD, hc]
  have hMgetD0 : Ms'.getD (0 + c) default = Ms'[c]'hc := by simpa using hMgetD
  have he0Mem : run.e0 ∈ (Ms'[c]'hc).nfs ∧ run.e0.ctor = ((Ms'[c]'hc).ctors[k]'hkLt).1.name := by
    have hm : run.e0 ∈ run.E := List.mem_of_head? run.he0
    rw [run.hE] at hm
    rw [hMgetD0, List.mem_filter] at hm
    exact ⟨hm.1, beq_iff_eq.mp hm.2⟩
  obtain ⟨tyD', hinstD', hstD'⟩ := classesNfs_instPisWith_uncond hplen hcvLen hCtors horig hcls hnfs
    (Ms'[c]'hc) (List.getElem_mem hc) _ (List.getElem_mem hkLt)
    (fun _ => ⟨run.e0, he0Mem.1, he0Mem.2⟩)
  have htyDEq : x.tyD = tyD' := by
    have hD := run.hD
    rw [Nat.zero_add, hMgetD] at hD
    exact Option.some.inj (hD.symm.trans hinstD')
  have hnFEq : x.nF = ((Ms'[c]'hc).ctors[k]'hkLt).2 := congrArg ClassCtor.nF run.hx
  have htyNEq : x.tyN = run.e0.ty := congrArg ClassCtor.tyN run.hx
  have hopD_isSome : (openPisAtFvars x.nF x.tyD d).isSome = true :=
    openPisAtFvars_isSome_of_stripPis_s4u x.nF d (by rw [htyDEq, hnFEq]; exact hstD')
  obtain ⟨⟨fvs, res⟩, hopD⟩ := Option.isSome_iff_exists.mp hopD_isSome
  obtain ⟨hfvsLen, _, hfvsFvar⟩ := openPisAtFvars_stripPis_and_fvars_s4u x.nF hopD
  obtain ⟨hfvs0Len, hstN, hfvs0Fvar⟩ := openPisAtFvars_stripPis_and_fvars_s4u ((Ms'[c]'hc).ctors[k]'hkLt).2 run.hopen
  obtain ⟨ws, ws0, hws, hws0, _, _, hstripEq⟩ := targetPiDomsWith_isSome_and_stripPis_s4u fvs run.fvs
    (by rw [hfvsLen, hfvs0Len, hnFEq])
    (fun v hv a b m heq => by obtain ⟨_, _, hvEq⟩ := hfvsFvar v hv; rw [hvEq] at heq; cases heq)
    (fun v hv a b m heq => by obtain ⟨_, _, hvEq⟩ := hfvs0Fvar v hv; rw [hvEq] at heq; cases heq)
    (by rw [hfvsLen, hnFEq]; exact hstN)
  unfold ClassGen.minorTy
  dsimp only
  rw [hopD]; dsimp only [bind, Option.bind]
  rw [htyNEq, hws]; dsimp only [bind, Option.bind]
  set recs := (List.range x.nF).filterMap fun i =>
    match x.kinds.getD i .ordinary with
    | .recursive t tele => some (i, t, tele)
    | .ordinary => none
  have hmapSome : ((List.range recs.length).mapM fun l => do
      let (i, t, tele) := recs.getD l default
      let e := d + x.nF + l
      let (xs, idx) ← g0.ihParts t tele (ws.getD i default) e
      pure (closeTelescope (xs.map g0.binder) e
        (Expr.mkAppN (g0.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g0.bm)).isSome = true := by
    have hgo : ∀ (ls : List Nat) (f : Nat → Option (Expr .anon × BinderMeta)),
        (∀ l ∈ ls, (f l).isSome = true) → (ls.mapM f).isSome = true := by
      intro ls f
      induction ls with
      | nil => intro _; rfl
      | cons a as ih =>
        intro hall
        rw [List.mapM_cons]
        obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (hall a List.mem_cons_self)
        obtain ⟨vas, hvas⟩ := Option.isSome_iff_exists.mp (ih (fun l hl => hall l (List.mem_cons_of_mem _ hl)))
        simp [hva, hvas]
    apply hgo
    intro l hl
    have hlLt : l < recs.length := List.mem_range.mp hl
    have hrecMem : recs.getD l default ∈ recs := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlLt]
      exact List.getElem_mem hlLt
    rcases hrecEq : recs.getD l default with ⟨i, t, tele⟩
    rw [hrecEq] at hrecMem
    obtain ⟨i', _, hmatch⟩ := List.mem_filterMap.mp hrecMem
    cases hkind : x.kinds.getD i' .ordinary with
    | ordinary => rw [hkind] at hmatch; cases hmatch
    | recursive t' tele' =>
      rw [hkind] at hmatch
      simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
      obtain ⟨hiEq, htEq, hteleEq⟩ := hmatch
      subst i'; subst t'; subst tele'
      have hkindAt : x.kinds[i]? = some (.recursive t tele) := by
        rw [List.getD_eq_getElem?_getD] at hkind
        cases hk' : x.kinds[i]? with
        | none => rw [hk'] at hkind; cases hkind
        | some v => rw [hk'] at hkind; exact congrArg some hkind
      obtain ⟨f₀, hf₀At, hf₀St⟩ := classFieldsAgree_stripPis_s4u run.he0 0 x.kinds run.hna i t tele hkindAt
      simp only [Nat.zero_add, hws0, Option.getD_some] at hf₀At
      have hws0At : ws0.getD i default = f₀ := by simp [List.getD_eq_getElem?_getD, hf₀At]
      have hwsSt : ((ws.getD i default).stripPis tele).isSome = true := by
        rw [hstripEq i tele, hws0At]; exact hf₀St
      obtain ⟨⟨xsI, leafI⟩, hopI⟩ :=
        Option.isSome_iff_exists.mp (openPisAtFvars_isSome_of_stripPis_s4u tele (d + x.nF + l) hwsSt)
      dsimp only
      unfold ClassGen.ihParts
      rw [hopI]; rfl
  obtain ⟨ihs, hihs⟩ := Option.isSome_iff_exists.mp hmapSome
  have hihs' : Option.bind ((List.range recs.length).mapM fun l => do
      let (i, t, tele) := recs.getD l default
      let e := d + x.nF + l
      let (xs, idx) ← g0.ihParts t tele (ws.getD i default) e
      pure (closeTelescope (xs.map g0.binder) e
        (Expr.mkAppN (g0.motVar t) (idx ++ [Expr.mkAppN (fvs.getD i default) xs])), g0.bm))
      (fun ihs => pure (closeTelescope (fvs.map g0.binder ++ ihs) d
        (Expr.mkAppN (g0.motVar c)
          (res.getAppArgs.drop (g0.cls.getD c default).nPc ++
            [Expr.mkAppN (.const x.cv.name (g0.cls.getD c default).lvls)
              ((g0.cls.getD c default).ds ++ fvs)])))) =
      some (closeTelescope (fvs.map g0.binder ++ ihs) d
        (Expr.mkAppN (g0.motVar c)
          (res.getAppArgs.drop (g0.cls.getD c default).nPc ++
            [Expr.mkAppN (.const x.cv.name (g0.cls.getD c default).lvls)
              ((g0.cls.getD c default).ds ++ fvs)]))) := by
    rw [hihs]; rfl
  exact congrArg Option.isSome hihs'

/-- Unconditional `prefixBinders` discharge: closes BOTH `hmot` and `hmin` of
`ordinaryStage4_prefixBinders_final` with ZERO residual hypotheses! -/
theorem ordinaryStage4_prefixBinders_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env env₁ env_ctors : Env .anon}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {formerTys formerTysC : List (Expr .anon)} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    (hctx : blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hInds : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
      ((p₀.complete p₁).toBlockShape.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
      ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors (p₀.complete p₁).toBlockShape formerTys st.ctorNfs.toList Ms = .ok Ms')
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC)
    (hctors : classesCtors ops env_ctors (p₀.complete p₁).toBlockShape formerTys rd Ms' 0 Ms' = .ok ctors)
    (henvExt : EnvExt env₁ env_ctors)
    (hcovM : ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      rd.slots[s]? = some (.minor c C ihs) →
      ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C) :
    let p := (p₀.complete p₁).toBlockShape
    let g0 : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, []⟩
    ∃ pre : List (Expr .anon × BinderMeta),
      g0.prefixBinders = some pre ∧
      pre.length = g0.nP + g0.slots.length ∧
      (∀ b ∈ pre, b.2 = g0.bm) ∧
      (∀ b ∈ pre, b.2.display = default) := by
  have hplen : ctx.params.length = (p₀.complete p₁).nP := by
    unfold blockNestCtx at hctx
    obtain ⟨cv0, _, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    obtain ⟨⟨pvs, rest⟩, hopU, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    have hop := Ix.Kernel.unwrapOr_ok hopU
    obtain ⟨hs, _, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hctx
    obtain ⟨rfl, rfl⟩ := hctx
    exact (openPisAtFvars_stripPis_and_fvars_s4u _ hop).1
  have hcvLen : cvTas.length = (p₀.complete p₁).toBlockShape.members.length := by
    obtain ⟨ms0, rest, cvTa0, s0, cvs, hmemEq, _, hteles, _, hp₁Eq, hcvTasEq, _⟩ := hInds
    have hmembersEq : (p₀.complete p₁).toBlockShape.members = p₀.members := by
      simp [BlockParts.complete, hp₁Eq, BlockShape.withSorts]
    rw [hmembersEq, hmemEq, hcvTasEq]
    simp [hteles.1]
  have hclsLen : rd.classes.length = Ms'.length := by
    obtain ⟨hlenNfs, _⟩ := classesNfs_run hnfs
    rw [hlenNfs]
    unfold checkBlockClassesAt at hcls
    obtain ⟨rd0, _, hcls⟩ := Ix.Kernel.exceptBind_ok hcls
    obtain ⟨keys, hks, hcls⟩ := Ix.Kernel.exceptBind_ok hcls
    obtain ⟨Ms0, hms, hcls⟩ := Ix.Kernel.exceptBind_ok hcls
    dsimp only at hcls
    split at hcls
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hcls
      obtain ⟨rfl, rfl⟩ := hcls
      have h1 : keys.length = rd0.classes.length := Ix.Kernel.mapM_ok_length hks
      have h2 : ∀ (ks : List (ClassKey .anon)) (xs : List (TargetMajor .anon)),
          classMajorsAt semanticEqLvl ops (mkFEnv env₁) (p₀.complete p₁).toBlockShape
            ctorsAs ctx.params ks = .ok xs → xs.length = ks.length := by
        intro ks; induction ks with
        | nil => intro xs h0; simp [classMajorsAt, pure, Except.pure] at h0; subst h0; rfl
        | cons k ks' ih =>
          intro xs h0; unfold classMajorsAt at h0
          obtain ⟨M0, _, h0⟩ := Ix.Kernel.exceptBind_ok h0
          obtain ⟨_, _, h0⟩ := Ix.Kernel.exceptBind_ok h0
          obtain ⟨xs', hrest, h0⟩ := Ix.Kernel.exceptBind_ok h0
          simp only [pure, Except.pure, Except.ok.injEq] at h0; subst h0
          simp [ih xs' hrest]
      rw [h2 keys Ms0 hms, h1]
    · simp [throw, bind, Except.bind] at hcls
  refine ordinaryStage4_prefixBinders_final hctx ?_ ?_
  · intro g0 s hsLt hmot
    have hcLt : ((List.range s).filter fun s' =>
        match rd.slots.getD s' default with | .motive _ => true | _ => false).length < Ms'.length := by
      rw [← hclsLen]
      unfold ClassRead.classes
      have hcount : ∀ (l : List (ClassSlot .anon)) (n : Nat),
          n < l.length →
          (match l.getD n default with | .motive _ => True | _ => False) →
          ((List.range n).filter fun s' =>
            match l.getD s' default with | .motive _ => true | _ => false).length <
          (l.filterMap fun | .motive k => some k | _ => none).length := by
        intro l
        induction l with
        | nil => intro _ hn; cases hn
        | cons a as ih =>
          intro n hn hm
          cases n with
          | zero =>
            cases a with
            | motive k => simp
            | minor _ _ _ => cases hm
          | succ n' =>
            have hrec := ih n' (Nat.lt_of_succ_lt_succ hn) (by simpa [List.getD] using hm)
            cases a with
            | motive k =>
              have hshift : ((List.range (n' + 1)).filter fun s' =>
                  match (ClassSlot.motive k :: as).getD s' default with | .motive _ => true | _ => false).length =
                  1 + ((List.range n').filter fun s' =>
                    match as.getD s' default with | .motive _ => true | _ => false).length := by
                rw [List.range_succ_eq_map, List.filter_cons]
                simp only [List.getD_cons_zero, ↓reduceIte, List.length_cons, List.filter_map]
                simp only [Function.comp_def, List.getD_cons_succ, List.length_map]
                omega
              have hfm : (List.filterMap (fun | .motive k => some k | _ => none) (.motive k :: as)).length =
                  (List.filterMap (fun | .motive k => some k | _ => none) as).length + 1 := by
                simp
              rw [hshift, hfm]; omega
            | minor cls ctor ihs =>
              have hshift : ((List.range (n' + 1)).filter fun s' =>
                  match (ClassSlot.minor cls ctor ihs :: as).getD s' default with | .motive _ => true | _ => false).length =
                  ((List.range n').filter fun s' =>
                    match as.getD s' default with | .motive _ => true | _ => false).length := by
                rw [List.range_succ_eq_map, List.filter_cons]
                simp only [List.getD_cons_zero, Bool.false_eq_true, ↓reduceIte, List.filter_map]
                simp only [Function.comp_def, List.getD_cons_succ, List.length_map]
              have hfm : (List.filterMap (fun | .motive k => some k | _ => none) (.minor cls ctor ihs :: as)).length =
                  (List.filterMap (fun | .motive k => some k | _ => none) as).length := by
                simp
              rw [hshift, hfm]; omega
      have hres := hcount rd.slots s hsLt hmot
      convert hres using 2
      congr 1; funext x; cases x <;> rfl
    exact (classGen_major_isSome_uncond hplen hInds hcls hnfs hformers henvExt _ hcLt _).2
  · intro g0 s c C ihs hsLt hsl
    have hslAt : rd.slots[s]? = some (.minor c C ihs) := by
      rw [List.getElem?_eq_getElem hsLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hsLt] at hsl
      exact congrArg some hsl
    obtain ⟨M, hMAt, cA, hcAMem, hname⟩ := hcovM s c C ihs hslAt
    have hcLt : c < Ms'.length := (List.getElem?_eq_some_iff.mp hMAt).1
    obtain ⟨_, hAtCt⟩ := classesCtors_run hctors
    obtain ⟨xs, hxsAt, hctOf⟩ := hAtCt c M hMAt
    obtain ⟨_, hAtOf⟩ := classCtorsOf_run hctOf
    obtain ⟨k, hkAt⟩ := List.getElem?_of_mem hcAMem
    obtain ⟨x, hxAt, ⟨run⟩⟩ := hAtOf k cA hkAt
    have hxsGetD : ctors.getD c [] = xs := by simp [List.getD_eq_getElem?_getD, hxsAt]
    have hxMem : x ∈ xs := List.mem_of_getElem? hxAt
    have hxName : (x.cv.name == C) = true := by
      have : x.cv = cA.1 := congrArg ClassCtor.cv run.hx
      rw [this, hname, beq_self_eq_true]
    have hfindSome : (xs.find? (·.cv.name == C)).isSome = true := by
      rw [List.find?_isSome]
      exact ⟨x, hxMem, hxName⟩
    obtain ⟨x', hx'Find⟩ := Option.isSome_iff_exists.mp hfindSome
    have hx'Mem : x' ∈ ctors.getD c [] := by rw [hxsGetD]; exact List.mem_of_find?_eq_some hx'Find
    refine ⟨x', by rwa [hxsGetD],
      classGen_minorTy_isSome_uncond hplen hcvLen hCtors horig hcls hnfs hctors c x' hcLt hx'Mem _⟩

/-! ## Section 3b: Unconditional `classesCtors` Assembly -/

/-- Direct datum-field `targetK53` discharge: for `fvs` opened from `e0.ty` by `openPisAtFvars`,
the `i`-th domain returned by `targetPiDomsWith fvs e0.ty` is literally `(fvs.getD i default).fvarTypeD`,
so `targetK53` at the datum reduces strictly to `classLeafAt`, `nestOcc`, and `targetClassMatch`. -/
theorem targetK53_of_datum_s4u
    {ops : CheckerOps .anon (CheckM .anon)} {env : Env .anon}
    {p : BlockShape .anon} {formerTys : List (Expr .anon)} {Mc : TargetMajor .anon}
    {n d i tele : Nat} {e0ty body0 leaf : Expr .anon} {fvs : List (Expr .anon)}
    {teleB : List (Expr .anon × BinderMeta)} {I : Key .anon} {us' : List Level}
    (hopen : openPisAtFvars n e0ty d = some (fvs, body0))
    (hi : i < fvs.length)
    (hstrip : (fvs.getD i default).fvarTypeD.stripPis tele = some (teleB, leaf))
    (hfn : leaf.getAppFn = .const I us')
    (hocc : (Expr.mkAppN (.const I us') (leaf.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 = true)
    (hmatch : targetClassMatch ops env p formerTys Mc.pfvs Mc.lvls Mc.ds us'
      (leaf.getAppArgs.take Mc.nPc) = .ok true) :
    ((targetPiDomsWith fvs e0ty).getD [])[i]? = some (fvs.getD i default).fvarTypeD ∧
    targetK53 ops env p formerTys Mc teleB leaf (fvs.getD i default).fvarTypeD = .ok true := by
  have hpd := targetPiDomsWith_of_openPisAtFvars_s4u n hopen
  have hfAt : ((targetPiDomsWith fvs e0ty).getD [])[i]? = some (fvs.getD i default).fvarTypeD := by
    rw [hpd, Option.getD_some, List.getElem?_map, List.getElem?_eq_getElem hi, Option.map_some]
    simp [List.getD_eq_getElem?_getD, hi]
  have hteleLen : teleB.length = tele := by
    have hgo : ∀ (k : Nat) (x : Expr .anon) (bs : List (Expr .anon × BinderMeta)) (r : Expr .anon),
        x.stripPis k = some (bs, r) → bs.length = k := by
      intro k; induction k with
      | zero => intro _ _ _ h0; simp [Expr.stripPis] at h0; obtain ⟨rfl, _⟩ := h0; rfl
      | succ k ihk =>
        intro x bs r h0
        cases x with
        | forallE _ b _ =>
          simp only [Expr.stripPis] at h0
          cases hb : b.stripPis k with
          | none => rw [hb] at h0; cases h0
          | some q =>
            rw [hb] at h0; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h0
            rw [← h0.1]; exact congrArg Nat.succ (ihk b q.1 q.2 hb)
        | _ => simp [Expr.stripPis] at h0
    exact hgo tele _ teleB leaf hstrip
  refine ⟨hfAt, targetK53_of_match (by rwa [hteleLen]) rfl hfn hfn rfl rfl hocc hmatch⟩

/-- Unconditional `classesCtors` assembly: automatically discharges `instPisWith` via
`classesNfs_instPisWith_uncond`, `openPisAtFvars` via `openPisAtFvars_isSome_of_stripPis_s4u`,
and datum `targetPiDomsWith` + `targetK53` via `targetK53_of_datum_s4u`, wiring
`ordinaryStage4_classesCtors_final` to produce `classesCtors = .ok ctors` and `hminors`. -/
theorem ordinaryStage4_classesCtors_uncond
    {T : OracleTables}
    {env₁ : Env .anon} {p : BlockShape .anon} {ctx : NestCtx .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    (hplen : ctx.params.length = p.nP)
    (hcvLen : cvTas.length = p.members.length)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs (oracleOps T) (consBlockCtors p.nP ctorsAs env₁) p (cvTas.map (·.type))
      st.ctorNfs.toList Ms = .ok Ms')
    (hndM : ∀ M ∈ Ms', (M.ctors.map (·.1.name)).Nodup)
    (hcovM : ∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
      rd.slots[s]? = some (.minor c C ihs) →
      ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C)
    (hslotFields : ∀ (j : Nat) (M : TargetMajor .anon), Ms'[j]? = some M →
      ∀ (k : Nat) (cA : ConstantVal .anon × Nat), M.ctors[k]? = some cA →
        ∃ (e0 : NestCtorNf .anon) (s : Nat) (ihs : List (Nat × Nat)) (ks : List ClassField),
          (M.nfs.filter (·.ctor == cA.1.name)).head? = some e0 ∧
          (e0.ty.stripPis cA.2).isSome = true ∧
          s < rd.slots.length ∧
          rd.slots[s]? = some (.minor j cA.1.name ihs) ∧
          (∀ s' c' C' ihs', rd.slots[s']? = some (.minor c' C' ihs') →
            c' = j → C' = cA.1.name → s' = s) ∧
          ∀ (fvs : List (Expr .anon)) (body0 : Expr .anon),
            openPisAtFvars cA.2 e0.ty (p.nP + p.k) = some (fvs, body0) →
            fvs.length = ks.length ∧
            (∀ (i : Nat) (f : Expr .anon) (kf : ClassField),
              fvs[i]? = some f → ks[i]? = some kf →
              let w := f.fvarTypeD
              (w.nestOcc p.memberNames 0 0 = false ∧ ihs.filter (·.1 == i) = [] ∧ kf = .ordinary) ∨
              (∃ t, w.nestOcc p.memberNames 0 0 = true ∧ ihs.filter (·.1 == i) = [(i, t)] ∧
                kf = .recursive t w.piBinders.1.length)) ∧
            ∀ (i t tele : Nat),
              ks[i]? = some (.recursive t tele) →
              let Mc := Ms'.getD t default
              ∃ teleB leaf I us',
                (fvs.getD i default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
                leaf.getAppFn = .const I us' ∧ I = Mc.ind ∧
                (Expr.mkAppN (.const I us') (leaf.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 = true ∧
                targetClassMatch (oracleOps T) (consBlockCtors p.nP ctorsAs env₁) p (cvTas.map (·.type))
                  Mc.pfvs Mc.lvls Mc.ds us' (leaf.getAppArgs.take Mc.nPc) = .ok true ∧
                ∀ e ∈ M.nfs.filter (·.ctor == cA.1.name),
                  ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
                    (fvs.getD i default).fvarTypeD.eraseFVarTys = f.eraseFVarTys) :
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    ∃ ctors : List (List (ClassCtor .anon)),
      classesCtors (oracleOps T) env_ctors p (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors ∧
      Ms'.length = ctors.length ∧
      (rd.slots.filter ClassSlot.isMinor).length = (ctors.map List.length).sum := by
  refine ordinaryStage4_classesCtors_final hndM hcovM ?_
  intro j M hMAt k cA hcAAt
  obtain ⟨e0, s, ihs, ks, hhead, hstripE0, hsLt, hslot, huniq, hfvsAll⟩ :=
    hslotFields j M hMAt k cA hcAAt
  obtain ⟨⟨fvs, body0⟩, hopen⟩ :=
    Option.isSome_iff_exists.mp (openPisAtFvars_isSome_of_stripPis_s4u cA.2 (p.nP + p.k) hstripE0)
  obtain ⟨hksLen, hfields, hrec⟩ := hfvsAll fvs body0 hopen
  have he0Mem : e0 ∈ M.nfs ∧ e0.ctor = cA.1.name := by
    have hm := List.mem_of_head? hhead
    rw [List.mem_filter] at hm
    exact ⟨hm.1, beq_iff_eq.mp hm.2⟩
  obtain ⟨tyD, htyD, _⟩ := classesNfs_instPisWith_uncond hplen hcvLen hCtors horig hcls hnfs
    M (List.mem_of_getElem? hMAt) cA (List.mem_of_getElem? hcAAt) (fun _ => ⟨e0, he0Mem.1, he0Mem.2⟩)
  refine ⟨e0, s, ihs, fvs, body0, tyD, ks, hhead, hsLt, hslot, huniq, hopen, hksLen, hfields, ?_, htyD⟩
  intro i t tele hki
  have hiLt : i < fvs.length := hksLen ▸ (List.getElem?_eq_some_iff.mp hki).1
  obtain ⟨teleB, leaf, I, us', hsp, hfn, hIEq, hocc, hmatch, hall⟩ := hrec i t tele hki
  obtain ⟨hf₀At, hk53⟩ := targetK53_of_datum_s4u hopen hiLt hsp hfn hocc hmatch
  have hleafAt : classLeafAt (Ms'.getD t default) leaf = true := by
    unfold classLeafAt; rw [hfn, hIEq]; simp
  exact ⟨teleB, leaf, (fvs.getD i default).fvarTypeD, hsp, hleafAt, hf₀At, hk53, hall⟩

/-! ## Section 5: Unconditional `classRecTysOk` Without `[cS₂.TableKeyed]` -/

/-- Unconditional `classGenRecTy` non-emptiness: follows directly from `classGen_major_isSome_uncond`. -/
theorem classGenRecTy_isSome_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env env₁ env_ctors : Env .anon}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params formerTys formerTysC : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))} {pre : List (Expr .anon × BinderMeta)}
    (hplen : params.length = (p₀.complete p₁).nP)
    (hInds : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
      params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors (p₀.complete p₁).toBlockShape formerTys tbl Ms = .ok Ms')
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv env_ctors) cvTas) = .ok formerTysC)
    (henvExt : EnvExt env₁ env_ctors) :
    let p := (p₀.complete p₁).toBlockShape
    let g : ClassGen .anon := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, pre⟩
    ∀ c < Ms'.length, ∃ gty, classGenRecTy g c = some gty := by
  intro p g c hc
  have hmaj := (classGen_major_isSome_uncond (ctors := ctors) hplen hInds hcls hnfs hformers henvExt c hc pre.length).1
  obtain ⟨⟨ifs, maj⟩, hmajEq⟩ := Option.isSome_iff_exists.mp hmaj
  have hsome : (classGenRecTy g c).isSome = true := by
    unfold classGenRecTy
    dsimp only
    have hmajEq' : g.major c g.pre.length = some (ifs, maj) := hmajEq
    rw [hmajEq']; rfl
  exact Option.isSome_iff_exists.mp hsome

private theorem posOfLevel_param_idx_s4u {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) {q : LevelParam}
    (hq : q ∈ ps) :
    ∃ i, ps[i]? = some q ∧ Level.subst ps (Core.posLevels ps) (.param q) = .param i := by
  have hnd : ps.Nodup := hperm.nodup_iff.mpr List.nodup_range
  have hgo : ∀ (ks : List LevelParam) (k : Nat),
      ks.Nodup → q ∈ ks →
      ∃ i, ks[i]? = some q ∧
        Level.subst.go ks ((List.range ks.length).map fun j => Level.param (k + j)) q = .param (k + i) := by
    intro ks
    induction ks with
    | nil => intro _ _ h; nomatch h
    | cons a rest ih =>
      intro k hndK hmem
      rw [List.nodup_cons] at hndK
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · refine ⟨0, rfl, ?_⟩
        simp [Level.subst.go, List.range_succ_eq_map]
      · have hne : a ≠ q := fun heq => hndK.1 (heq ▸ hmem')
        obtain ⟨i, hiAt, hgoR⟩ := ih (k + 1) hndK.2 hmem'
        refine ⟨i + 1, by simpa using hiAt, ?_⟩
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
        simp only [Level.subst.go, ite_eq_right hne]
        have hmap : ((List.range rest.length).map ((fun j => Level.param (k + j)) ∘ Nat.succ)) =
            (List.range rest.length).map (fun j => Level.param (k + 1 + j)) := by
          apply List.map_congr_left
          intro j _; simp [Nat.add_assoc, Nat.add_comm 1 j]
        rw [hmap, hgoR]
        simp [Nat.add_assoc, Nat.add_comm 1 i]
  obtain ⟨i, hiAt, hsubst⟩ := hgo ps 0 hnd hq
  refine ⟨i, hiAt, ?_⟩
  unfold Level.subst Core.posLevels
  simpa using hsubst

private theorem eval_posOfLevel_s4u {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) (φ : LevelParam → Nat) :
    ∀ {u : Level}, u.allParamsDefined ps = true →
      Level.eval (fun i => φ (ps.getD i i)) (Level.subst ps (Core.posLevels ps) u) = Level.eval φ u
  | .zero, _ => rfl
  | .succ u, h => congrArg Nat.succ (eval_posOfLevel_s4u hperm φ h)
  | .max a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.eval, eval_posOfLevel_s4u hperm φ h.1, eval_posOfLevel_s4u hperm φ h.2]
  | .imax a b, h => by
    simp only [Level.allParamsDefined, Bool.and_eq_true] at h
    simp only [Level.subst, Level.eval, eval_posOfLevel_s4u hperm φ h.1, eval_posOfLevel_s4u hperm φ h.2]
  | .param q, h => by
    have hmem : q ∈ ps := by simpa [Level.allParamsDefined] using h
    obtain ⟨i, hiAt, hs⟩ := posOfLevel_param_idx_s4u hperm hmem
    rw [hs]; simp [Level.eval, List.getD_eq_getElem?_getD, hiAt]

private theorem lvEq_of_posOf_perm_s4u {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) {u₁ u₂ : KLevel}
    (h1 : u₁.allParamsDefined ps = true) (h2 : u₂.allParamsDefined ps = true)
    (heq : Core.LvEq (Level.subst ps (Core.posLevels ps) u₁) (Level.subst ps (Core.posLevels ps) u₂)) :
    Core.LvEq u₁ u₂ := by
  intro φ
  rw [← eval_posOfLevel_s4u hperm φ h1, ← eval_posOfLevel_s4u hperm φ h2]
  exact heq (fun i => φ (ps.getD i i))

private theorem lvEqList_of_posOf_perm_s4u {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) :
    ∀ {us₁ us₂ : List KLevel},
      us₁.all (Level.allParamsDefined ps) = true →
      us₂.all (Level.allParamsDefined ps) = true →
      Core.LvEqList (us₁.map (Level.subst ps (Core.posLevels ps)))
        (us₂.map (Level.subst ps (Core.posLevels ps))) →
      Core.LvEqList us₁ us₂
  | [], [], _, _, _ => fun _ => trivial
  | [], _ :: _, _, _, h => by exfalso; exact h (fun _ => 0)
  | _ :: _, [], _, _, h => by exfalso; exact h (fun _ => 0)
  | u₁ :: us₁, u₂ :: us₂, h1, h2, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h1 h2
    have hu : Core.LvEq u₁ u₂ :=
      lvEq_of_posOf_perm_s4u hperm h1.1 h2.1 (fun φ => (h φ).1)
    have hus : Core.LvEqList us₁ us₂ :=
      lvEqList_of_posOf_perm_s4u hperm h1.2 h2.2 (fun φ => (h φ).2)
    exact fun φ => ⟨hu φ, hus φ⟩

private theorem pw_eq_of_substPW_posOf_perm_s4u {ps : List LevelParam}
    (hperm : ps.Perm (List.range ps.length)) {pw₁ pw₂ : PropWhen}
    (h1 : pw₁.paramsDefined ps = true) (h2 : pw₂.paramsDefined ps = true)
    (heq : Level.substPW ps (Core.posLevels ps) pw₁ = Level.substPW ps (Core.posLevels ps) pw₂) :
    pw₁ = pw₂ := by
  have hholds : ∀ (φ : LevelParam → Nat) (pw : PropWhen),
      pw.paramsDefined ps = true →
      (Level.substPW ps (Core.posLevels ps) pw).holds (fun i => φ (ps.getD i i)) = pw.holds φ := by
    intro φ pw hpw
    rw [Level.holds_substPW]
    cases pw with
    | never => rfl
    | ifAllZero ls =>
      simp only [PropWhen.paramsDefined_ifAllZero, List.all_eq_true] at hpw
      simp only [PropWhen.holds_ifAllZero]
      have hcongr : ∀ q ∈ ls, Level.substFn (fun i => φ (ps.getD i i)) ps (Core.posLevels ps) q = φ q := by
        intro q hq
        have hqMem : q ∈ ps := List.contains_iff_mem.mp (hpw q hq)
        have hdef : (Level.param q).allParamsDefined ps = true := by
          simpa [Level.allParamsDefined] using hqMem
        have hev := eval_posOfLevel_s4u hperm φ hdef
        rw [← Level.eval_subst_go]
        simpa [Level.subst, Level.eval] using hev
      induction ls with
      | nil => rfl
      | cons q rest ih =>
        simp only [List.all_cons, hcongr q List.mem_cons_self]
        rw [ih (fun x hx => hpw x (List.mem_cons_of_mem _ hx))
               (fun x hx => hcongr x (List.mem_cons_of_mem _ hx))]
  rw [PropWhen.eq_iff_holds]
  intro φ
  rw [← hholds φ pw₁ h1, ← hholds φ pw₂ h2, heq]

private theorem consumeLeanOnce_posOf_inv_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    {ps : List LevelParam} {g a' : KExpr}
    (_hhead : leanWrapperHead (Core.posOf ps g) = true)
    (h1 : consumeLeanOnce find? (Core.posOf ps g) = some a') :
    ∃ a, leanWrapperHead g = true ∧ consumeLeanOnce find? g = some a ∧
      a' = Core.posOf ps a ∧
      (g.allLevelParamsDefined ps = true → a.allLevelParamsDefined ps = true) := by
  have hfnPos : ∀ e : KExpr, (Core.posOf ps e).getAppFn = Core.posOf ps e.getAppFn := by
    intro e; induction e with
    | app f a ihf _ => simpa [Core.posOf, Expr.instantiateLevelParams, Expr.getAppFn] using ihf
    | _ => rfl
  have hargsPos : ∀ e : KExpr, (Core.posOf ps e).getAppArgs = e.getAppArgs.map (Core.posOf ps) := by
    intro e; induction e with
    | app f a ihf _ =>
      simp only [Core.posOf, Expr.instantiateLevelParams, Expr.getAppArgs, List.map_append, List.map_singleton]
      rw [← ihf]; rfl
    | _ => rfl
  have hdefArg : ∀ (e : KExpr), e.allLevelParamsDefined ps = true →
      ∀ a ∈ e.getAppArgs, a.allLevelParamsDefined ps = true := by
    intro e; induction e with
    | app f a ihf _ =>
      intro h x hx
      simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at h
      simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact ihf h.1 x hx'
      · exact h.2
    | _ => intro _ _ hx; simp [Expr.getAppArgs] at hx
  unfold consumeLeanOnce at h1
  rw [hfnPos, hargsPos] at h1
  cases hfn : g.getAppFn with
  | const w us =>
    rw [hfn] at h1; simp only [Core.posOf, Expr.instantiateLevelParams] at h1
    cases hargs : g.getAppArgs with
    | nil => rw [hargs] at h1; simp at h1
    | cons a rest =>
      rw [hargs, List.map_cons] at h1; dsimp only at h1
      split at h1
      · rename_i hcond
        obtain rfl := Option.some.inj h1
        have hcond' : (wrapperPinArity w == some (rest.length + 1) &&
            wrapperArity find? w == some (rest.length + 1)) = true := by
          simpa using hcond
        have hheadG : leanWrapperHead g = true := by
          unfold leanWrapperHead; rw [hfn, hargs]
          simp only [Bool.and_eq_true] at hcond'; exact hcond'.1
        have h1G : consumeLeanOnce find? g = some a := by
          unfold consumeLeanOnce; rw [hfn, hargs]; dsimp only
          rw [ite_eq_left hcond']
        refine ⟨a, hheadG, h1G, rfl, fun hdef => hdefArg g hdef a (by rw [hargs]; exact List.mem_cons_self)⟩
      · cases h1
  | bvar _ | fvar _ _ | sort _ | app _ _ | lam _ _ _ | forallE _ _ _
  | letE _ _ _ _ | lit _ | proj _ _ _ =>
    rw [hfn] at h1; simp [Core.posOf, Expr.instantiateLevelParams] at h1

private theorem consumeLeanSteps_posOf_inv_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    {ps : List LevelParam} :
    ∀ {k : Nat} {g b' : KExpr},
      ConsumeLeanSteps find? k (Core.posOf ps g) b' →
      ∃ b, ConsumeLeanSteps find? k g b ∧ b' = Core.posOf ps b ∧
        (g.allLevelParamsDefined ps = true → b.allLevelParamsDefined ps = true) := by
  intro k g b' h
  generalize hgEq : Core.posOf ps g = gp at h
  induction h generalizing g with
  | zero _ => exact ⟨g, .zero g, hgEq.symm, fun hd => hd⟩
  | @step k' gp a' b'' hhead h1 hrest ih =>
    subst hgEq
    obtain ⟨a, hheadG, h1G, haEq, hdefA⟩ := consumeLeanOnce_posOf_inv_s4u hhead h1
    obtain ⟨b, hstepsB, hbEq, hdefB⟩ := ih haEq.symm
    exact ⟨b, .step hheadG h1G hstepsB, hbEq, fun hd => hdefB (hdefA hd)⟩

/-- Transports `WrapRelLean find? (Core.posOf ps g) (Core.posOf ps d)` back to
`WrapRelLean find? g d` when `ps.Perm (List.range ps.length)` and both expressions have
`allLevelParamsDefined ps = true`. -/
theorem wrapRelLean_of_posOf_perm_s4u {find? : Key .anon → Option (ConstantInfo .anon)}
    {ps : List LevelParam} (hperm : ps.Perm (List.range ps.length)) :
    ∀ {g d : KExpr},
      g.allLevelParamsDefined ps = true →
      d.allLevelParamsDefined ps = true →
      WrapRelLean find? (Core.posOf ps g) (Core.posOf ps d) →
      WrapRelLean find? g d := by
  intro g d hg hd hw
  generalize hgp : Core.posOf ps g = gp at hw
  generalize hdp : Core.posOf ps d = dp at hw
  induction hw generalizing g d with
  | bvar i =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain rfl := hgp; obtain rfl := hdp; exact .bvar _
  | fvar _ ih =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl⟩ := hdp
    exact .fvar (ih hg hd rfl rfl)
  | sort hu =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    subst hgp hdp
    exact .sort (lvEq_of_posOf_perm_s4u hperm hg hd hu)
  | const hus =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl⟩ := hdp
    exact .const (lvEqList_of_posOf_perm_s4u hperm hg hd hus)
  | lit l =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain rfl := hgp; obtain rfl := hdp; exact .lit _
  | app _ _ ihf iha =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl⟩ := hdp
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hg hd
    exact .app (ihf hg.1 hd.1 rfl rfl) (iha hg.2 hd.2 rfl rfl)
  | lam hpw hsteps _ _ ihw ihb =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl, rfl⟩ := hdp
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hg hd
    obtain ⟨a, hstepsA, haEq, hdefA⟩ := consumeLeanSteps_posOf_inv_s4u hsteps
    exact .lam (pw_eq_of_substPW_posOf_perm_s4u hperm hg.2 hd.2 hpw)
      hstepsA (ihw (hdefA hg.1.1) hd.1.1 haEq.symm rfl) (ihb hg.1.2 hd.1.2 rfl rfl)
  | forallE hpw hsteps _ _ ihw ihb =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl, rfl⟩ := hdp
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hg hd
    obtain ⟨a, hstepsA, haEq, hdefA⟩ := consumeLeanSteps_posOf_inv_s4u hsteps
    exact .forallE (pw_eq_of_substPW_posOf_perm_s4u hperm hg.2 hd.2 hpw)
      hstepsA (ihw (hdefA hg.1.1) hd.1.1 haEq.symm rfl) (ihb hg.1.2 hd.1.2 rfl rfl)
  | letE _ _ _ iht ihv ihb =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl, rfl, rfl⟩ := hdp
    simp only [Expr.allLevelParamsDefined, Bool.and_eq_true] at hg hd
    exact .letE (iht hg.1.1 hd.1.1 rfl rfl) (ihv hg.1.2 hd.1.2 rfl rfl) (ihb hg.2 hd.2 rfl rfl)
  | proj _ ihe =>
    cases g <;> cases d <;> simp [Core.posOf, Expr.instantiateLevelParams] at hgp hdp
    obtain ⟨rfl, rfl, rfl⟩ := hgp; obtain ⟨rfl, rfl, rfl⟩ := hdp
    exact .proj (ihe hg hd rfl rfl)

/-- Extracts `WrapRelLean cS₂.env.find? (Core.posOf ps gty) (Core.posOf ps tyA)` directly from
`ScopedCanonicalGenFacts`'s type comparison (`kexpr_struct_eq = 1` OR `wrap_rel = 1`) WITHOUT
requiring `[cS₂.TableKeyed]`! -/
theorem wrapRelLean_of_scopedCanonical_tyBranch_scoped
    {cS₂ : Core.ScopedCtx} {calls : List (Call F)}
    {rc flat slot nc block idx np nm nn lvls family own rules ty pty pnl pni elim off : SV}
    {h h' : Heap F} {gty tyA : KExpr} {ps : List LevelParam}
    (hwf : cS₂.t.wf = true)
    (hall : ∀ cl, cS₂.allowed cl)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hcan : ScopedCanonicalGenFacts calls rc flat slot nc block idx np nm nn lvls family own rules
      ty pty pnl pni elim off h h')
    (hrc : Core.RCRep cS₂.t cS₂.lim h rc)
    (htyTm : Core.Tm (Core.keyOf cS₂.t) 0 Core.FireAux.Γ₀ h 0 (Core.posOf ps tyA) ty)
    (hbuildTm : ∀ h₀ h₁ canonTy csB,
      Heap.Extends h h₀ →
      ObsFn Obs.W "KernelCheck::build_rec_type"
        [rc, pty, pnl, np, pni, elim, off, flat, own, slot] h₀ canonTy h₁ csB →
      Core.Tm cS₂.κ 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf ps gty) canonTy) :
    WrapRelLean cS₂.env.find? (Core.posOf ps gty) (Core.posOf ps tyA) := by
  obtain ⟨h₀, h₁, h₂, _, canonTy, _, _, _, ext0, ⟨_, _, evB⟩, htyBranch, _⟩ := hcan
  have hcanTm : Core.Tm cS₂.κ 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf ps gty) canonTy :=
    hbuildTm h₀ h₁ canonTy _ ext0 evB
  have hcanTK : Core.Tm (Core.keyOf cS₂.t) 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf ps gty) canonTy :=
    tm_to_tableKeyed_s4u hcanTm
  have htyTK₁ : Core.Tm (Core.keyOf cS₂.t) 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf ps tyA) ty :=
    htyTm.mono (ext0.trans evB.heap_extends)
  rcases htyBranch with ⟨mEq, csEq, _, evEq, _⟩ | ⟨mW1, mW2, csW, ext1W, hsubW, evW, _⟩
  · exact WrapRelLean.ofExprSemEq (Decl.kexpr_struct_eq_tm_one hcanTK htyTK₁ evEq)
  · have hrcW1 : Core.RCRep cS₂.t cS₂.lim mW1 rc :=
      hrc.mono (ext0.trans (evB.heap_extends.trans ext1W))
    have hgoodW : Core.CoreGood cS₂ csW := hgood.sub hsubW
    exact (wrap_rel_any_mode_spec_scoped hwf hall hlf hgoodW hrcW1
      (hcanTm.mono ext1W) (htyTK₁.mono ext1W) evW).1

/-- `stagedOver`-compatible `classRecTysOk` discharge (without `[cS₂.TableKeyed]`):
wires `classGenRecTy_isSome_uncond` + `wrapRelLean_of_scopedCanonical_tyBranch_scoped` +
`wrapRelLean_of_posOf_perm_s4u` + `ordinaryStage4_classRecTysOk_final` to produce `gtys` and
`classRecTysOk ... = .ok cvGs` for BOTH `form ≠ 2` (`kexpr_struct_eq = 1`) and `form = 2` (`wrap_rel = 1`)! -/
theorem ordinaryStage4_classRecTysOk_scoped
    {T : OracleTables} (hT : OracleSound T)
    {cS₂ : Core.ScopedCtx} {calls : List (Call F)}
    {env env₁ : Env .anon} {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {params formerTys formerTysC : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))} {pre : List (Expr .anon × BinderMeta)}
    {tyAs : List (Expr .anon)}
    (hplen : params.length = (p₀.complete p₁).nP)
    (hInds : BlockIndsRunJ rulesJ env p₀ isRec env₁ cvTas p₁)
    (hcls : checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁
      (p₀.complete p₁).toBlockShape params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape formerTys tbl Ms = .ok Ms')
    (hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv cS₂.env) cvTas) = .ok formerTysC)
    (henvExt : EnvExt env₁ cS₂.env)
    (hwf : cS₂.t.wf = true)
    (hall : ∀ cl, cS₂.allowed cl)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hlen1 : (p₀.complete p₁).toBlockShape.recs.length = tyAs.length)
    (hlen2 : (p₀.complete p₁).toBlockShape.recs.length = rd.recCls.length)
    (hslotMeta : let p := (p₀.complete p₁).toBlockShape
      let g : ClassGen .anon := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, pre⟩
      ∀ (j : Nat) (rc : RecShape .anon) (tyA : Expr .anon) (c : Nat),
        p.recs[j]? = some rc → tyAs[j]? = some tyA → rd.recCls[j]? = some c →
        c < Ms'.length ∧
        rc.tgt = (g.cls.getD c default).member.getD p.k ∧
        rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
        cS₂.env.find? rc.cvR.name = none ∧
        reservedBasisNames.contains rc.cvR.name = false ∧
        rc.cvR.name.isProjFnShape = false ∧
        LevelParam.nodup rc.cvR.levelParams = true ∧
        rc.cvR.levelParams.Perm (List.range rc.cvR.levelParams.length) ∧
        tyA.allLevelParamsDefined rc.cvR.levelParams = true ∧
        letFree tyA = true ∧
        ∀ gty, classGenRecTy g c = some gty →
          gty.looseBVarsBounded 0 = true ∧
          gty.hasFvar = false ∧
          gty.allLevelParamsDefined rc.cvR.levelParams = true ∧
          gty.constsResolve cS₂.env = true ∧
          Decl.defnAritiesOk cS₂.env.find? gty = true ∧
          (∃ s, rulesJ.infer cS₂.env 0 gty s) ∧
          (∀ s, rulesJ.infer cS₂.env 0 gty s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
          (rulesJ.defeq cS₂.env 0 tyA gty ∨
            ∃ (rcV flat slot nc block idx np nm nn lvls family own rules tyV pty pnl pni elim off : SV)
              (h h' : Heap F),
              ScopedCanonicalGenFacts calls rcV flat slot nc block idx np nm nn lvls family own rules
                tyV pty pnl pni elim off h h' ∧
              Core.RCRep cS₂.t cS₂.lim h rcV ∧
              Core.Tm (Core.keyOf cS₂.t) 0 Core.FireAux.Γ₀ h 0 (Core.posOf rc.cvR.levelParams tyA) tyV ∧
              ∀ h₀ h₁ canonTy csB,
                Heap.Extends h h₀ →
                ObsFn Obs.W "KernelCheck::build_rec_type"
                  [rcV, pty, pnl, np, pni, elim, off, flat, own, slot] h₀ canonTy h₁ csB →
                Core.Tm cS₂.κ 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf rc.cvR.levelParams gty) canonTy)) :
    let p := (p₀.complete p₁).toBlockShape
    let g : ClassGen .anon := ⟨p.nP, params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, pre⟩
    ∃ (gtys : List (Expr .anon)),
      gtys.length = p.recs.length ∧
      classRecTysOk (oracleOps T) (mkFEnv cS₂.env) g p.k p.recs
        ((p.recs.zip tyAs).map fun (rcS, tyA) => { rcS.cvR with type := tyA }) rd.recCls =
        .ok ((p.recs.zip gtys).map fun (rc, gty) => { rc.cvR with type := gty }) := by
  intro p g
  refine ordinaryStage4_classRecTysOk_final hT hlen1 hlen2 ?_
  intro j rc tyA c hrc htyA hc
  obtain ⟨hcLt, htgt, hrP, hmI, hfresh, hresB, hproj, hnd, hperm, htyDef, htyLf, hgtyAll⟩ :=
    hslotMeta j rc tyA c hrc htyA hc
  obtain ⟨gty, hgtyEq⟩ := classGenRecTy_isSome_uncond hplen hInds hcls hnfs hformers henvExt c hcLt
  obtain ⟨hlbb, hnfv, hdefG, hresG, hokG, hinfG, hsortG, hdeqOrCan⟩ := hgtyAll gty hgtyEq
  refine ⟨gty, htgt, hrP, hmI, hgtyEq, hfresh, hresB, hproj, hnd, hlbb, hnfv, hdefG, hresG, hinfG, hsortG, ?_⟩
  rcases hdeqOrCan with hdeq | ⟨rcV, flat, slot, nc, block, idx, np, nm, nn, lvls, family, own,
      rules, tyV, pty, pnl, pni, elim, off, h, h', hcan, hrcRep, htyTm, hbuildTm⟩
  · exact Or.inl hdeq
  · right
    have hwPos := wrapRelLean_of_scopedCanonical_tyBranch_scoped hwf hall hlf hgood
      hcan hrcRep htyTm hbuildTm
    exact ⟨wrapRelLean_of_posOf_perm_s4u hperm hdefG htyDef hwPos, htyLf, hokG⟩

/-! ## Section 6: Unconditional `classRecsRulesOk` -/

/-- Unconditional `classGenRule` non-emptiness: from `classesCtors` + `classesNfs_instPisWith_uncond`
+ `targetPiDomsWith_isSome_and_stripPis_s4u` + `recOf` totality on landing classes, `classGenRule`
always returns `some gen` for every class `c < Ms'.length` and every `x ∈ ctors.getD c []`! -/
theorem classGenRule_isSome_uncond
    {ops : CheckerOps .anon (CheckM .anon)} {env₁ env_ctors : Env .anon}
    {p : BlockShape .anon} {ctx : NestCtx .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    {formerTys formerTysC : List (Expr .anon)} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))} {pre : List (Expr .anon × BinderMeta)}
    {recOf : Nat → Option (Key .anon)} {rlvls : List Level}
    (hplen : ctx.params.length = p.nP)
    (hcvLen : cvTas.length = p.members.length)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs ops env_ctors p formerTys st.ctorNfs.toList Ms = .ok Ms')
    (hctors : classesCtors ops env_ctors p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hrecOf : ∀ (c : Nat) (x : ClassCtor .anon) (i t tele : Nat),
      c < Ms'.length → x ∈ ctors.getD c [] → x.kinds[i]? = some (.recursive t tele) →
      (recOf t).isSome = true) :
    let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, pre⟩
    ∀ (c : Nat) (x : ClassCtor .anon),
      c < Ms'.length → x ∈ ctors.getD c [] →
      ∃ gen, classGenRule g recOf rlvls c x = some gen := by
  intro g c x hc hx
  obtain ⟨hlenCt, hAtCt⟩ := classesCtors_run hctors
  obtain ⟨xs, hxsAt, hctOf⟩ := hAtCt c (Ms'[c]'hc) (List.getElem?_eq_getElem hc)
  have hxInXs : x ∈ xs := by simpa [List.getD_eq_getElem?_getD, hxsAt] using hx
  obtain ⟨hlenOf, hAtOf⟩ := classCtorsOf_run hctOf
  obtain ⟨k, hkAt⟩ := List.getElem?_of_mem hxInXs
  have hkLt : k < (Ms'[c]'hc).ctors.length := hlenOf ▸ (List.getElem?_eq_some_iff.mp hkAt).1
  obtain ⟨x', hx'At, ⟨run⟩⟩ := hAtOf k _ (List.getElem?_eq_getElem hkLt)
  have hxEq : x = x' := Option.some.inj (hkAt.symm.trans hx'At)
  subst hxEq
  have hMgetD : Ms'.getD c default = Ms'[c]'hc := by simp [List.getD_eq_getElem?_getD, hc]
  have hMgetD0 : Ms'.getD (0 + c) default = Ms'[c]'hc := by simpa using hMgetD
  have he0Mem : run.e0 ∈ (Ms'[c]'hc).nfs ∧ run.e0.ctor = ((Ms'[c]'hc).ctors[k]'hkLt).1.name := by
    have hm : run.e0 ∈ run.E := List.mem_of_head? run.he0
    rw [run.hE] at hm
    rw [hMgetD0, List.mem_filter] at hm
    exact ⟨hm.1, beq_iff_eq.mp hm.2⟩
  obtain ⟨tyD', hinstD', hstD'⟩ := classesNfs_instPisWith_uncond hplen hcvLen hCtors horig hcls hnfs
    (Ms'[c]'hc) (List.getElem_mem hc) _ (List.getElem_mem hkLt)
    (fun _ => ⟨run.e0, he0Mem.1, he0Mem.2⟩)
  have htyDEq : x.tyD = tyD' := by
    have hD := run.hD
    rw [Nat.zero_add, hMgetD] at hD
    exact Option.some.inj (hD.symm.trans hinstD')
  have hnFEq : x.nF = ((Ms'[c]'hc).ctors[k]'hkLt).2 := congrArg ClassCtor.nF run.hx
  have htyNEq : x.tyN = run.e0.ty := congrArg ClassCtor.tyN run.hx
  have hcvEq : x.cv = ((Ms'[c]'hc).ctors[k]'hkLt).1 := congrArg ClassCtor.cv run.hx
  -- 1. Slot lookup succeeds from `run.hslot` (`classMinorSlot`)
  have hslotSome : ((List.range rd.slots.length).zip rd.slots |>.find? fun (_, sl) =>
      match sl with | .minor c' C _ => c' == c && C == x.cv.name | _ => false).isSome = true := by
    have hms := run.hslot
    unfold classMinorSlot at hms
    dsimp only at hms
    split at hms
    · rename_i hit hhits
      have hmemHit := hhits ▸ (List.mem_cons_self : hit ∈ [hit])
      obtain ⟨s, hsRange, hmatchS⟩ := List.mem_filterMap.mp hmemHit
      have hsLt : s < rd.slots.length := List.mem_range.mp hsRange
      rw [List.getElem?_eq_getElem hsLt] at hmatchS
      cases hsl : rd.slots[s]'hsLt with
      | motive _ => rw [hsl] at hmatchS; cases hmatchS
      | minor c' C' ihs =>
        rw [hsl] at hmatchS; dsimp only at hmatchS
        split at hmatchS
        · rename_i hcond
          rw [List.find?_isSome]
          refine ⟨(s, .minor c' C' ihs), ?_, ?_⟩
          · have hget : ((List.range rd.slots.length).zip rd.slots)[s]? = some (s, rd.slots[s]'hsLt) := by
              rw [List.getElem?_zip_eq_some]
              exact ⟨List.getElem?_range hsLt, List.getElem?_eq_getElem hsLt⟩
            rw [hsl] at hget
            exact List.mem_of_getElem? hget
          · simpa [hcvEq] using hcond
        · cases hmatchS
    · simp [throw] at hms
  obtain ⟨⟨s, sl⟩, hslotFind⟩ := Option.isSome_iff_exists.mp hslotSome
  -- 2. `openPisAtFvars x.nF x.tyD pre.length` and `targetPiDomsWith fvs x.tyN` succeed
  have hstX : (x.tyD.stripPis x.nF).isSome = true := by rw [htyDEq, hnFEq]; exact hstD'
  obtain ⟨⟨fvs, bodyD⟩, hopD⟩ :=
    Option.isSome_iff_exists.mp (openPisAtFvars_isSome_of_stripPis_s4u x.nF pre.length hstX)
  obtain ⟨hfvsLen, _, hfvsFvar⟩ := openPisAtFvars_stripPis_and_fvars_s4u x.nF hopD
  obtain ⟨hfvs0Len, hstN, hfvs0Fvar⟩ := openPisAtFvars_stripPis_and_fvars_s4u ((Ms'[c]'hc).ctors[k]'hkLt).2 run.hopen
  obtain ⟨ws, ws0, hws, hws0, _, _, hstripEq⟩ := targetPiDomsWith_isSome_and_stripPis_s4u fvs run.fvs
    (by rw [hfvsLen, hfvs0Len, hnFEq])
    (fun v hv a b m heq => by obtain ⟨_, _, hvEq⟩ := hfvsFvar v hv; rw [hvEq] at heq; cases heq)
    (fun v hv a b m heq => by obtain ⟨_, _, hvEq⟩ := hfvs0Fvar v hv; rw [hvEq] at heq; cases heq)
    (by rw [hfvsLen, hnFEq]; exact hstN)
  -- 3. `filterMapM` succeeds for every field `i < x.nF`
  have hfmSome : ((List.range x.nF).filterMapM fun i =>
      match x.kinds.getD i .ordinary with
      | .ordinary => some none
      | .recursive t tele => do
        let f := fvs.getD i default
        let (xsI, idx) ← g.ihParts t tele (ws.getD i default) (pre.length + x.nF)
        let r ← recOf t
        pure (some (closeLams (xsI.map g.binder) (pre.length + x.nF)
          (Expr.mkAppN (.const r rlvls)
            (((List.range pre.length).map fun j =>
              if j < g.nP then g.params.getD j default else g.slotVar (j - g.nP)) ++
              idx ++ [Expr.mkAppN f xsI]))))).isSome = true := by
    have hgo : ∀ (ls : List Nat) (f : Nat → Option (Option (Expr .anon))),
        (∀ i ∈ ls, (f i).isSome = true) → (ls.filterMapM f).isSome = true := by
      intro ls f hall
      have hloop : ∀ (xs : List Nat) (acc : List (Expr .anon)),
          (∀ i ∈ xs, (f i).isSome = true) → (List.filterMapM.loop f xs acc).isSome = true := by
        intro xs
        induction xs with
        | nil => intro _ _; rfl
        | cons a as ih =>
          intro acc ha
          obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (ha a List.mem_cons_self)
          simp only [List.filterMapM.loop, hva, bind, Option.bind]
          cases va with
          | none => exact ih acc (fun x hx => ha x (List.mem_cons_of_mem _ hx))
          | some v => exact ih (v :: acc) (fun x hx => ha x (List.mem_cons_of_mem _ hx))
      exact hloop ls [] hall
    apply hgo
    intro i _
    cases hkind : x.kinds.getD i .ordinary with
    | ordinary => rfl
    | recursive t tele =>
      have hkindAt : x.kinds[i]? = some (.recursive t tele) := by
        rw [List.getD_eq_getElem?_getD] at hkind
        cases hk' : x.kinds[i]? with
        | none => rw [hk'] at hkind; cases hkind
        | some v => rw [hk'] at hkind; exact congrArg some hkind
      obtain ⟨f₀, hf₀At, hf₀St⟩ := classFieldsAgree_stripPis_s4u run.he0 0 x.kinds run.hna i t tele hkindAt
      simp only [Nat.zero_add, hws0, Option.getD_some] at hf₀At
      have hws0At : ws0.getD i default = f₀ := by simp [List.getD_eq_getElem?_getD, hf₀At]
      have hwsSt : ((ws.getD i default).stripPis tele).isSome = true := by
        rw [hstripEq i tele, hws0At]; exact hf₀St
      obtain ⟨⟨xsI, leafI⟩, hopI⟩ :=
        Option.isSome_iff_exists.mp (openPisAtFvars_isSome_of_stripPis_s4u tele (pre.length + x.nF) hwsSt)
      obtain ⟨r, hrEq⟩ := Option.isSome_iff_exists.mp (hrecOf c x i t tele hc hx hkindAt)
      dsimp only
      unfold ClassGen.ihParts
      rw [hopI]; dsimp only [bind, Option.bind]
      rw [hrEq]; rfl
  have hruleSome : (classGenRule g recOf rlvls c x).isSome = true := by
    unfold classGenRule
    dsimp only [g, bind, Option.bind]
    split
    · rename_i hnone
      rw [List.find?_isSome] at hslotSome
      obtain ⟨p0, hp0, hpred⟩ := hslotSome
      have hff := List.find?_eq_none.mp hnone p0 hp0
      rcases p0 with ⟨p1, p2⟩
      cases p2 with
      | motive _ => simp at hpred
      | minor c' C' ihs' => simp at hpred hff; exact absurd hpred.2 (hff hpred.1)
    · rename_i slPair _
      simp only [hopD, htyNEq, hws]
      split
      · rename_i hfmNone
        have hgo : ∀ (ls : List Nat) (f : Nat → Option (Option (Expr .anon))),
            (∀ i ∈ ls, (f i).isSome = true) → (ls.filterMapM f).isSome = true := by
          intro ls f hall
          have hloop : ∀ (xs : List Nat) (acc : List (Expr .anon)),
              (∀ i ∈ xs, (f i).isSome = true) → (List.filterMapM.loop f xs acc).isSome = true := by
            intro xs
            induction xs with
            | nil => intro _ _; rfl
            | cons a as ih =>
              intro acc ha
              obtain ⟨va, hva⟩ := Option.isSome_iff_exists.mp (ha a List.mem_cons_self)
              simp only [List.filterMapM.loop, hva, bind, Option.bind]
              cases va with
              | none => exact ih acc (fun y hy => ha y (List.mem_cons_of_mem _ hy))
              | some v => exact ih (v :: acc) (fun y hy => ha y (List.mem_cons_of_mem _ hy))
          exact hloop ls [] hall
        have hgo' : ∀ (ls : List Nat) (f : Nat → Option (Option (Expr .anon))),
            ls.filterMapM f = none → (∀ i ∈ ls, (f i).isSome = true) → False := by
          intro ls f hnone' hall
          have hs := hgo ls f hall
          rw [hnone'] at hs; cases hs
        exfalso
        refine hgo' _ _ hfmNone fun i _ => ?_
        cases hkind : x.kinds.getD i .ordinary with
        | ordinary => rfl
        | recursive t tele =>
          have hkindAt : x.kinds[i]? = some (.recursive t tele) := by
            rw [List.getD_eq_getElem?_getD] at hkind
            cases hk' : x.kinds[i]? with
            | none => rw [hk'] at hkind; cases hkind
            | some v => rw [hk'] at hkind; exact congrArg some hkind
          obtain ⟨f₀, hf₀At, hf₀St⟩ := classFieldsAgree_stripPis_s4u run.he0 0 x.kinds run.hna i t tele hkindAt
          simp only [Nat.zero_add, hws0, Option.getD_some] at hf₀At
          have hws0At : ws0.getD i default = f₀ := by simp [List.getD_eq_getElem?_getD, hf₀At]
          have hwsSt : ((ws.getD i default).stripPis tele).isSome = true := by
            rw [hstripEq i tele, hws0At]; exact hf₀St
          obtain ⟨⟨xsI, leafI⟩, hopI⟩ :=
            Option.isSome_iff_exists.mp (openPisAtFvars_isSome_of_stripPis_s4u tele (pre.length + x.nF) hwsSt)
          obtain ⟨r, hrEq⟩ := Option.isSome_iff_exists.mp (hrecOf c x i t tele hc hx hkindAt)
          have hihEq : g.ihParts t tele (ws.getD i default) (pre.length + x.nF) = some (xsI, leafI.getAppArgs.drop (Ms'.getD t default).nPc) := by
            unfold ClassGen.ihParts; rw [hopI]; rfl
          dsimp only [g] at hihEq
          dsimp only
          rw [hihEq]; dsimp only
          rw [hrEq]; rfl
      · rfl
  exact Option.isSome_iff_exists.mp hruleSome

/-- Unconditional `classRecsRulesOk` assembly: wires `classGenRule_isSome_uncond` and
`ordinaryStage4_classRecsRulesOk_final` to produce `rhssList` and `classRecsRulesOk ... = .ok out`. -/
theorem ordinaryStage4_classRecsRulesOk_uncond
    {T : OracleTables} (hT : OracleSound T)
    {env₁ env_ctors : Env .anon} {feT feR : FEnv .anon}
    {p : BlockShape .anon} {ctx : NestCtx .anon} {cvTas : List (ConstantVal .anon)}
    {ctorsAs : List (List (ConstantVal .anon × Nat))} {sortsss : List (List (List Level))}
    {formerTys formerTysC : List (Expr .anon)} {st : NestState .anon}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))} {pre : List (Expr .anon × BinderMeta)}
    {recOf : Nat → Option (Key .anon)} {cvGs : List (ConstantVal .anon)}
    (hplen : ctx.params.length = p.nP)
    (hcvLen : cvTas.length = p.members.length)
    (hCtors : BlockCtorsRunJ rulesJ env₁ env₁ p (p.members.zip cvTas) ctorsAs sortsss)
    (horig : CtorNfOrigin env₁ ctx st)
    (hcls : checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁ p ctx.params ctorsAs = .ok (rd, Ms))
    (hnfs : classesNfs (oracleOps T) env_ctors p formerTys st.ctorNfs.toList Ms = .ok Ms')
    (hctors : classesCtors (oracleOps T) env_ctors p formerTys rd Ms' 0 Ms' = .ok ctors)
    (hpreLen : pre.length = p.nP + rd.slots.length)
    (hpreBm : ∀ b ∈ pre, b.2 = (⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, pre⟩ : ClassGen .anon).bm)
    (hcvGsLen : cvGs.length = rd.recCls.length)
    (hclsLt : ∀ c ∈ rd.recCls, c < Ms'.length)
    (hrecOf : ∀ (c : Nat) (x : ClassCtor .anon) (i t tele : Nat),
      c < Ms'.length → x ∈ ctors.getD c [] → x.kinds[i]? = some (.recursive t tele) →
      (recOf t).isSome = true)
    (hruleBody : let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, pre⟩
      ∀ (j : Nat) (cvG : ConstantVal .anon) (c : Nat),
        cvGs[j]? = some cvG → rd.recCls[j]? = some c →
        ∀ (k : Nat) (x : ClassCtor .anon), (g.ctors.getD c [])[k]? = some x →
        ∀ gen, classGenRule g recOf (cvG.levelParams.map .param) c x = some gen →
          let n := g.nP + g.slots.length + x.nF
          gen.looseBVarsBounded 0 = true ∧
          gen.hasFvar = false ∧
          gen.allLevelParamsDefined cvG.levelParams = true ∧
          gen.constsResolveF feR = true ∧
          (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
            rbs.all (fun b => b.1.constsResolveF feT) = true) ∧
          ∃ (fvs : List (Expr .anon)) (minorIdx motIdx d : Nat)
            (minorTy maj : Expr .anon) (args ifs margs : List (Expr .anon)),
            openLamsAtFvars n gen 0 = some (fvs, Expr.mkAppN (.fvar minorIdx minorTy) args) ∧
            minorIdx < n ∧
            margs.length = ifs.length + 1 ∧
            instPisWith args minorTy =
              some (Expr.mkAppN (.fvar motIdx
                (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default))) margs) ∧
            ∀ (i : Nat) (a dom body : Expr .anon) (bm : BinderMeta),
              args[i]? = some a →
              instPisWith (args.take i) minorTy = some (.forallE dom body bm) →
              ∃ aty, Infer feR.env .full n a aty ∧ DefEq feR.env n aty dom) :
    let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
      structElimLevel p.elim p.large, pre⟩
    ∃ rhssList : List (List (Expr .anon)),
      rhssList.length = cvGs.length ∧
      classRecsRulesOk (oracleOps T) .plain feT feR g recOf (Level.zeronessOf g.elim) cvGs rd.recCls =
        .ok ((cvGs.zip (rd.recCls.zip rhssList)).map fun (cvG, c, gens) =>
          (cvG, g.cls.getD c default, gens)) := by
  intro g
  refine ordinaryStage4_classRecsRulesOk_final hT hpreLen hpreBm hcvGsLen ?_
  intro j cvG c hcvG hc k x hx
  have hcLt : c < Ms'.length := hclsLt c (List.mem_of_getElem? hc)
  obtain ⟨gen, hgen⟩ := classGenRule_isSome_uncond hplen hcvLen hCtors horig hcls hnfs hctors hrecOf
    c x hcLt (List.mem_of_getElem? hx)
  exact ⟨gen, hgen, hruleBody j cvG c hcvG hc k x hx gen hgen⟩

/-! ## Section 7: `ScopedMajorFacts` & `tgtStoredRules_fire_ne_inert` on Both `out` and `out'` -/

private theorem exprSize_pos_s4u : ∀ (e : Expr .anon), 1 ≤ exprSize e
  | .bvar _ | .sort _ | .const _ _ | .lit _ => le_refl 1
  | .fvar _ _ | .app _ _ | .lam _ _ _ | .forallE _ _ _ | .letE _ _ _ _ | .proj _ _ _ => by
    simp [exprSize]

private theorem constsResolve_stripPis_s4u {env : Env .anon} :
    ∀ (n : Nat) {e rem : Expr .anon} {bs : List (Expr .anon × BinderMeta)},
      e.constsResolve env = true →
      e.stripPis n = some (bs, rem) →
      rem.constsResolve env = true
  | 0, _, _, _, he, hs => by simp only [Expr.stripPis, Option.some.injEq, Prod.mk.injEq] at hs; exact hs.2 ▸ he
  | n + 1, .forallE t b m, rem, bs, he, hs => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at he
    simp only [Expr.stripPis] at hs
    cases hb : b.stripPis n with
    | none => rw [hb] at hs; cases hs
    | some q =>
      rcases q with ⟨qbs, qrem⟩
      rw [hb] at hs; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨_, rfl⟩ := hs
      exact constsResolve_stripPis_s4u n he.2 hb
  | _ + 1, .bvar _, _, _, _, hs | _ + 1, .fvar _ _, _, _, _, hs | _ + 1, .sort _, _, _, _, hs
  | _ + 1, .const _ _, _, _, _, hs | _ + 1, .app _ _, _, _, _, hs | _ + 1, .lam _ _ _, _, _, _, hs
  | _ + 1, .letE _ _ _ _, _, _, _, hs | _ + 1, .lit _, _, _, _, hs | _ + 1, .proj _ _ _, _, _, _, hs => by
    simp [Expr.stripPis] at hs

private theorem constsResolve_getAppArgs_s4u {env : Env .anon} :
    ∀ (e : Expr .anon), e.constsResolve env = true →
      ∀ a ∈ e.getAppArgs, a.constsResolve env = true
  | .app f a, h, x, hx => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.getAppArgs, List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact constsResolve_getAppArgs_s4u f h.1 x hx'
    · exact h.2
  | .bvar _, _, _, hx | .fvar _ _, _, _, hx | .sort _, _, _, hx | .const _ _, _, _, hx
  | .lam _ _ _, _, _, hx | .forallE _ _ _, _, _, hx | .letE _ _ _ _, _, _, hx
  | .lit _, _, _, hx | .proj _ _ _, _, _, hx => by simp [Expr.getAppArgs] at hx

private theorem constsResolve_lowerBVars_s4u {env : Env .anon} (n : Nat) :
    ∀ (e : Expr .anon) (k : Nat),
      e.constsResolve env = true → (e.lowerBVars n k).constsResolve env = true
  | .bvar _, _, _ => by unfold Expr.lowerBVars; split <;> rfl
  | .fvar _ _, _, h => h
  | .sort _, _, _ => rfl
  | .const _ _, _, h => h
  | .lit _, _, h => h
  | .app f a, k, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_lowerBVars_s4u n f k h.1, constsResolve_lowerBVars_s4u n a k h.2⟩
  | .lam t b _, k, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_lowerBVars_s4u n t k h.1, constsResolve_lowerBVars_s4u n b (k + 1) h.2⟩
  | .forallE t b _, k, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨constsResolve_lowerBVars_s4u n t k h.1, constsResolve_lowerBVars_s4u n b (k + 1) h.2⟩
  | .letE t v b _, k, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨⟨constsResolve_lowerBVars_s4u n t k h.1.1, constsResolve_lowerBVars_s4u n v k h.1.2⟩,
      constsResolve_lowerBVars_s4u n b (k + 1) h.2⟩
  | .proj _ _ e, k, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h
    simp only [Expr.lowerBVars, Expr.constsResolve, Bool.and_eq_true]
    exact ⟨h.1, constsResolve_lowerBVars_s4u n e k h.2⟩

private theorem nestedRuleSyn_of_auxMajorRead_s4u {env : Env .anon} {p : BlockShape .anon}
    {j nPc : Nat} {lps : List LevelParam} {ty ty' : Expr .anon}
    (hres' : ty'.constsResolve env = true)
    (hauxEq : auxMajorRead p j nPc lps ty' = auxMajorRead p j nPc lps ty)
    (hne : Expr.nestedRuleSyn (·.constsResolve env) lps ty (p.majorIdxAt j) (p.rulePrefixAt j) nPc ≠ none) :
    Expr.nestedRuleSyn (·.constsResolve env) lps ty' (p.majorIdxAt j) (p.rulePrefixAt j) nPc ≠ none := by
  have hauxSome : (auxMajorRead p j nPc lps ty).isSome = true := by
    unfold auxMajorRead
    unfold Expr.nestedRuleSyn at hne ⊢
    split at hne
    · rw [ite_eq_left ‹_›]
      cases hst : ty.stripPis (p.majorIdxAt j) with
      | none => simp [hst] at hne
      | some q =>
        rcases q with ⟨pre, rem⟩
        cases rem with
        | forallE dom body bm =>
          simp only [hst] at hne ⊢
          cases hfn : dom.getAppFn with
          | const D us =>
            simp only [hfn] at hne ⊢
            split at hne
            · rename_i hcond
              have hcond' : dom.getAppArgs.length = nPc + (p.majorIdxAt j - p.rulePrefixAt j) ∧
                  (dom.getAppArgs.take nPc ==
                    ((dom.getAppArgs.take nPc).map (Expr.lowerBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)).map
                      (Expr.liftLooseBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)) = true ∧
                  (dom.getAppArgs.drop nPc ==
                    (List.range (p.majorIdxAt j - p.rulePrefixAt j)).map
                      (fun i => Expr.bvar (p.majorIdxAt j - p.rulePrefixAt j - 1 - i))) = true ∧
                  ((dom.getAppArgs.take nPc).map (Expr.lowerBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)).all
                    (fun q => !q.hasFvar && q.looseBVarsBounded (p.rulePrefixAt j) && true &&
                      q.allLevelParamsDefined lps) = true ∧
                  us.all (Level.allParamsDefined lps) = true := by
                refine ⟨hcond.1, hcond.2.1, hcond.2.2.1, ?_, hcond.2.2.2.2⟩
                rw [List.all_eq_true] at hcond ⊢
                intro q hq
                have := hcond.2.2.2.1 q hq
                simp only [Bool.and_eq_true] at this ⊢
                exact ⟨⟨⟨this.1.1.1, this.1.1.2⟩, trivial⟩, this.2⟩
              rw [ite_eq_left hcond']; rfl
            · exact absurd rfl hne
          | _ => simp [hfn] at hne
        | _ => simp [hst] at hne
    · exact absurd rfl hne
  rw [← hauxEq] at hauxSome
  unfold auxMajorRead at hauxSome
  unfold Expr.nestedRuleSyn at hauxSome ⊢
  split at hauxSome
  · rw [ite_eq_left ‹_›]
    cases hst : ty'.stripPis (p.majorIdxAt j) with
    | none => simp [hst] at hauxSome
    | some q =>
      rcases q with ⟨pre, rem⟩
      cases rem with
      | forallE dom body bm =>
        simp only [hst] at hauxSome ⊢
        cases hfn : dom.getAppFn with
        | const D us =>
          simp only [hfn] at hauxSome ⊢
          split at hauxSome
          · rename_i hcond
            have hresRem := constsResolve_stripPis_s4u (p.majorIdxAt j) hres' hst
            simp only [Expr.constsResolve, Bool.and_eq_true] at hresRem
            have hcond' : dom.getAppArgs.length = nPc + (p.majorIdxAt j - p.rulePrefixAt j) ∧
                (dom.getAppArgs.take nPc ==
                  ((dom.getAppArgs.take nPc).map (Expr.lowerBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)).map
                    (Expr.liftLooseBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)) = true ∧
                (dom.getAppArgs.drop nPc ==
                  (List.range (p.majorIdxAt j - p.rulePrefixAt j)).map
                    (fun i => Expr.bvar (p.majorIdxAt j - p.rulePrefixAt j - 1 - i))) = true ∧
                ((dom.getAppArgs.take nPc).map (Expr.lowerBVars (p.majorIdxAt j - p.rulePrefixAt j) 0)).all
                  (fun q => !q.hasFvar && q.looseBVarsBounded (p.rulePrefixAt j) && q.constsResolve env &&
                    q.allLevelParamsDefined lps) = true ∧
                us.all (Level.allParamsDefined lps) = true := by
              refine ⟨hcond.1, hcond.2.1, hcond.2.2.1, ?_, hcond.2.2.2.2⟩
              rw [List.all_eq_true]
              intro q hq
              have h0 := List.all_eq_true.mp hcond.2.2.2.1 q hq
              simp only [Bool.and_eq_true] at h0 ⊢
              obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
              have hresA := constsResolve_getAppArgs_s4u dom hresRem.1 a (List.mem_of_mem_take ha)
              exact ⟨⟨⟨h0.1.1.1, h0.1.1.2⟩, constsResolve_lowerBVars_s4u _ a 0 hresA⟩, h0.2⟩
            rw [ite_eq_left hcond']; simp
          · cases hauxSome
        | _ => simp [hfn] at hauxSome
      | _ => simp [hst] at hauxSome
  · cases hauxSome

/-- `stagedOver`-compatible `tgtStoredRules_fire_ne_inert` on both `out[j]` and `out'[j]`:
combines `ordinaryStage4_genRecTy_fire_ne_inert_final` (for `out[j]`) with `auxMajorRead` invariance
and `recRulePlain` invariance (for `out'[j]`)! -/
theorem ordinaryStage4_fire_ne_inert_both_uncond
    {env : Env .anon} {p : BlockShape .anon} {rd : ClassRead .anon}
    {g : ClassGen .anon} {es : List Eliminator}
    {out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hpreDisp : ∀ b ∈ g.pre, b.2.display = default)
    (hrecClsLen : rd.recCls.length = out.length)
    (hout'Len : out'.length = out.length)
    (houtShape : ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (c : Nat),
      out[j]? = some entry → rd.recCls[j]? = some c →
      entry.2.1 = g.cls.getD c default ∧
      p.rulePrefixAt j = g.pre.length ∧
      p.majorIdxAt j = g.pre.length + (g.cls.getD c default).nIdx ∧
      classGenRecTy g c = some entry.1.type ∧
      (∃ motSlot, (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = motSlot ∧ g.nP + motSlot < g.pre.length) ∧
      (∀ m, (g.cls.getD c default).member = some m →
        (g.cls.getD c default).nPc ≤ g.pre.length ∧
        (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
        (∀ k < (g.cls.getD c default).nPc, ∃ tyK, (g.cls.getD c default).ds[k]? = some (.fvar k tyK)) ∧
        (∀ ct ∈ (g.cls.getD c default).ctors, (g.cls.getD c default).lvls = ct.1.levelParams.map Level.param)) ∧
      ((g.cls.getD c default).member = none →
        entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
        (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
        ∀ d ∈ (g.cls.getD c default).ds,
          d.bvarB = 0 ∧ d.fvarB ≤ g.pre.length ∧ d.constsResolve env = true))
    (hout'Rel : ∀ (j : Nat) (e : Eliminator)
        (entry entry' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      es[j]? = some e → out[j]? = some entry → out'[j]? = some entry' →
      entry'.2.1 = entry.2.1 ∧
      entry'.1 = { entry.1 with type := entry'.1.type } ∧
      (entry.2.1.member = none →
        entry'.1.type.constsResolve env = true ∧
        auxMajorRead p j entry.2.1.nPc entry.1.levelParams entry'.1.type =
          auxMajorRead p j entry.2.1.nPc entry.1.levelParams entry.1.type) ∧
      (∀ m, entry.2.1.member = some m →
        ∀ ct ∈ entry.2.1.ctors,
          Expr.recRulePlain entry'.1.type (p.majorIdxAt j) (p.rulePrefixAt j)
            entry.2.1.nPc ct.1.levelParams = true))
    (hesLen : es.length = out.length) :
    (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some entry →
      ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry.1
          (p.majorIdxAt j) (p.rulePrefixAt j) entry.2.1 entry.2.2,
        rl.fire ≠ .inert) ∧
    (∀ (j : Nat) (entry' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'[j]? = some entry' →
      ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry'.1
          (p.majorIdxAt j) (p.rulePrefixAt j) entry'.2.1 entry'.2.2,
        rl.fire ≠ .inert) := by
  have houtFire : ∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out[j]? = some entry →
      ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry.1
          (p.majorIdxAt j) (p.rulePrefixAt j) entry.2.1 entry.2.2,
        rl.fire ≠ .inert := by
    intro j entry houtJ
    have hjLt : j < out.length := (List.getElem?_eq_some_iff.mp houtJ).1
    have hjC : j < rd.recCls.length := hrecClsLen.symm ▸ hjLt
    obtain ⟨hM, hrP, hmI, hty, ⟨motSlot, hms, hmlt⟩, hmem, haux⟩ :=
      houtShape j entry (rd.recCls[j]'hjC) houtJ (List.getElem?_eq_getElem hjC)
    rw [hrP, hmI, hM]
    exact ordinaryStage4_genRecTy_fire_ne_inert_final hty hpreDisp hms hmlt hmem haux
  refine ⟨houtFire, ?_⟩
  intro j entry' hout'J rl hrl
  have hjLt : j < out.length := hout'Len ▸ (List.getElem?_eq_some_iff.mp hout'J).1
  have hjE : j < es.length := hesLen.symm ▸ hjLt
  have hjC : j < rd.recCls.length := hrecClsLen.symm ▸ hjLt
  set entry := out[j]'hjLt
  obtain ⟨hMEq, hcvEq, hauxRel, hmemRel⟩ :=
    hout'Rel j (es[j]'hjE) entry entry' (List.getElem?_eq_getElem hjE) (List.getElem?_eq_getElem hjLt) hout'J
  cases hm : entry'.2.1.member with
  | some m =>
    have h1 : ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry'.1
        (p.majorIdxAt j) (p.rulePrefixAt j) entry'.2.1 entry'.2.2, rl.fire ≠ .inert := by
      apply tgtStoredRules_fire_ne_inert
      rw [hm]; dsimp only
      rw [hMEq] at hm ⊢
      exact hmemRel m hm
    exact h1 rl hrl
  | none =>
    cases hctors : entry'.2.1.ctors with
    | nil =>
      unfold tgtStoredRules sumRules at hrl
      rw [hm, hctors] at hrl
      simp at hrl
    | cons ct0 rest =>
      have hmE : entry.2.1.member = none := hMEq ▸ hm
      obtain ⟨hres', hauxEq⟩ := hauxRel hmE
      obtain ⟨hM, hrP, hmI, hty, ⟨motSlot, hms, hmlt⟩, hmem, haux⟩ :=
        houtShape j entry (rd.recCls[j]'hjC) (List.getElem?_eq_getElem hjLt) (List.getElem?_eq_getElem hjC)
      have hneEntry : Expr.nestedRuleSyn (·.constsResolve env) entry.1.levelParams entry.1.type
          (p.majorIdxAt j) (p.rulePrefixAt j) entry.2.1.nPc ≠ none := by
        intro hnone
        have hfire0 := ordinaryStage4_genRecTy_fire_ne_inert_final (env := env) (rhss := [default])
          hty hpreDisp hms hmlt hmem haux
        have hfire0' : ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry.1
            (p.majorIdxAt j) (p.rulePrefixAt j) entry.2.1 [default], rl.fire ≠ .inert := by
          rw [hrP, hmI, hM]; exact hfire0
        have hmem0 : (tgtStoredRules env.find? (·.constsResolve env) entry.1
            (p.majorIdxAt j) (p.rulePrefixAt j) entry.2.1 [default]).head? ≠ none := by
          unfold tgtStoredRules sumRules
          rw [← hMEq, hm, hctors]; simp
        obtain ⟨rl0, hrl0⟩ := Option.ne_none_iff_exists'.mp hmem0
        have hne0 := hfire0' rl0 (List.mem_of_head? hrl0)
        unfold tgtStoredRules sumRules at hrl0
        rw [← hMEq, hm, hctors] at hrl0
        simp only [List.map_cons, List.head?_cons, Option.some.injEq] at hrl0
        subst hrl0
        simp only [auxRuleFireR, hMEq, hnone] at hne0
        exact hne0 rfl
      have hne' := nestedRuleSyn_of_auxMajorRead_s4u hres' hauxEq hneEntry
      have hlpsEq : entry'.1.levelParams = entry.1.levelParams := by rw [hcvEq]
      have h1 : ∀ rl ∈ tgtStoredRules env.find? (·.constsResolve env) entry'.1
          (p.majorIdxAt j) (p.rulePrefixAt j) entry'.2.1 entry'.2.2, rl.fire ≠ .inert := by
        apply tgtStoredRules_fire_ne_inert
        rw [hm]; dsimp only
        rw [hlpsEq, hMEq]; exact Option.isSome_iff_ne_none.mpr hne'
      exact h1 rl hrl

/-! ## Section 8: Unified `StoredRecsRun` for Both `form ≠ 2` and `form = 2` -/

private theorem hasLeanBinders_replicate_lean_pis_s4u :
    ∀ (n : Nat) (e : Expr .anon),
      n ≤ leadingPis e → HasLeanBinders (List.replicate n .lean) .plain e
  | 0, _, _ => trivial
  | n + 1, .forallE _ b _, h => by
    simp only [leadingPis] at h
    exact ⟨trivial, hasLeanBinders_replicate_lean_pis_s4u n b (by omega)⟩
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .lam _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [leadingPis] at h

private theorem hasLeanBinders_replicate_lean_lams_s4u :
    ∀ (n : Nat) (e : Expr .anon),
      n ≤ leadingLams e → HasLeanBinders (List.replicate n .lean) .plain e
  | 0, _, _ => trivial
  | n + 1, .lam _ b _, h => by
    simp only [leadingLams] at h
    exact ⟨trivial, hasLeanBinders_replicate_lean_lams_s4u n b (by omega)⟩
  | _ + 1, .bvar _, h | _ + 1, .fvar _ _, h | _ + 1, .sort _, h | _ + 1, .const _ _, h
  | _ + 1, .app _ _, h | _ + 1, .forallE _ _ _, h | _ + 1, .letE _ _ _ _, h
  | _ + 1, .lit _, h | _ + 1, .proj _ _ _, h => by simp [leadingLams] at h

private theorem hasLeanBinders_motivePos_s4u :
    ∀ (e : Expr .anon), 1 ≤ leadingPis e → HasLeanBinders (motivePos e) .plain e := by
  intro e h
  have hgo : ∀ (k : Nat) (x : Expr .anon),
      k + 1 ≤ leadingPis x → HasLeanBinders (List.replicate k .lean ++ [.plain]) .plain x := by
    intro k; induction k with
    | zero =>
      intro x hx; cases x with
      | forallE _ _ _ => exact ⟨trivial, trivial⟩
      | _ => simp [leadingPis] at hx
    | succ k ih =>
      intro x hx; cases x with
      | forallE _ b _ => simp only [leadingPis] at hx; exact ⟨trivial, ih b (by omega)⟩
      | _ => simp [leadingPis] at hx
  unfold motivePos
  exact hgo (leadingPis e - 1) e (by omega)

private theorem hasLeanBinders_minorPos_s4u (nIh : Nat) :
    ∀ (e : Expr .anon), nIh ≤ leadingPis e → HasLeanBinders (minorPos nIh e) .plain e := by
  intro e h
  have hgo : ∀ (k m : Nat) (x : Expr .anon),
      k + m ≤ leadingPis x →
      HasLeanBinders (List.replicate k .lean ++ List.replicate m .ih) .plain x := by
    intro k; induction k with
    | zero =>
      intro m; induction m with
      | zero => intro _ _; trivial
      | succ m ihm =>
        intro x hx; cases x with
        | forallE _ b _ => simp only [leadingPis] at hx; exact ⟨trivial, ihm b (by omega)⟩
        | _ => simp [leadingPis] at hx
    | succ k ihk =>
      intro m x hx; cases x with
      | forallE _ b _ => simp only [leadingPis] at hx; exact ⟨trivial, ihk m b (by omega)⟩
      | _ => simp [leadingPis] at hx
  unfold minorPos
  exact hgo (leadingPis e - nIh) nIh e (by omega)

/-- Mirror of `zetaBindersFuel_of_resetMeta_eq_s4` for `WrapAtFuel`:
builds `WrapAtFuel` / `WrapBindersFuel` / `WrapSpineFuel` at `z = false` from `resetMeta` agreement
at every valid `HasLeanBinders` shape. -/
theorem wrapBindersFuel_of_resetMeta_s4u {find? : Key .anon → Option (ConstantInfo .anon)} :
    ∀ (f : Nat),
      (∀ (p : LeanPos) (t t' : Expr .anon),
        2 * exprSize t + 2 ≤ f →
        t.resetMeta = t'.resetMeta →
        HasLeanAt p t →
        ∃ out ds, WrapAtFuel find? false f p t t' out ds ∧ out.resetMeta = t.resetMeta) ∧
      (∀ (ps : List LeanPos) (e : LeanEnd) (g d : Expr .anon),
        2 * exprSize g + 1 ≤ f →
        g.resetMeta = d.resetMeta →
        HasLeanBinders ps e g →
        ∃ out cs, WrapAtFuel.WrapBindersFuel find? false f ps e g d out cs ∧ out.resetMeta = g.resetMeta) ∧
      (∀ (n : Nat) (g d : Expr .anon),
        2 * exprSize g ≤ f →
        g.resetMeta = d.resetMeta →
        HasLeanSpine n g →
        ∃ out cs, WrapAtFuel.WrapSpineFuel find? false f n g d out cs ∧ out.resetMeta = g.resetMeta)
  | 0 => ⟨fun _ t _ hf _ _ => by have := exprSize_pos_s4u t; omega,
          fun _ _ g _ hf _ _ => by have := exprSize_pos_s4u g; omega,
          fun _ g _ hf _ _ => by have := exprSize_pos_s4u g; omega⟩
  | f + 1 => by
    obtain ⟨ihAt, ihBind, ihSp⟩ := wrapBindersFuel_of_resetMeta_s4u f
    refine ⟨?_, ?_, ?_⟩
    · intro p t t' hf hrm hpos
      cases p with
      | lean => exact ⟨t, [0], ⟨0, .zero t, hrm, rfl⟩, rfl⟩
      | plain => exact ⟨t, [], ⟨hrm, rfl, rfl⟩, rfl⟩
      | motive =>
        obtain ⟨out, cs, hw, hrmO⟩ := ihBind (motivePos t) .plain t t' (by omega) hrm
          (hasLeanBinders_motivePos_s4u t hpos)
        exact ⟨out, cs.flatten, ⟨cs, hw, rfl⟩, hrmO⟩
      | minor n =>
        obtain ⟨out, cs, hw, hrmO⟩ := ihBind (minorPos n t) .plain t t' (by omega) hrm
          (hasLeanBinders_minorPos_s4u n t hpos)
        exact ⟨out, cs.flatten, ⟨cs, hw, rfl⟩, hrmO⟩
      | ih =>
        obtain ⟨out, cs, hw, hrmO⟩ := ihBind (ihPos t) .plain t t' (by omega) hrm
          (hasLeanBinders_replicate_lean_pis_s4u (leadingPis t) t (le_refl _))
        exact ⟨out, cs.flatten, ⟨cs, hw, rfl⟩, hrmO⟩
    · intro ps e g d hf hrm hhb
      cases ps with
      | nil =>
        cases e with
        | plain => exact ⟨g, [], ⟨hrm, rfl, rfl⟩, rfl⟩
        | spine n => exact ihSp n g d (by omega) hrm hhb
      | cons p ps' =>
        cases g with
        | forallE t b m =>
          cases d with
          | forallE t' b' m' =>
            simp only [Expr.resetMeta, Expr.forallE.injEq] at hrm
            simp only [exprSize] at hf
            have hpt := exprSize_pos_s4u t; have hpb := exprSize_pos_s4u b
            obtain ⟨x, cx, hx, hrmX⟩ := ihAt p t t' (by omega) hrm.1 hhb.1
            obtain ⟨y, cy, hy, hrmY⟩ := ihBind ps' e b b' (by omega) hrm.2.1 hhb.2
            exact ⟨.forallE x y { m' with pw := m.pw }, cx :: cy,
              ⟨x, y, cx, cy, hx, hy, rfl, rfl⟩, by simp [Expr.resetMeta, hrmX, hrmY]⟩
          | _ => simp [Expr.resetMeta] at hrm
        | lam t b m =>
          cases d with
          | lam t' b' m' =>
            simp only [Expr.resetMeta, Expr.lam.injEq] at hrm
            simp only [exprSize] at hf
            have hpt := exprSize_pos_s4u t; have hpb := exprSize_pos_s4u b
            obtain ⟨x, cx, hx, hrmX⟩ := ihAt p t t' (by omega) hrm.1 hhb.1
            obtain ⟨y, cy, hy, hrmY⟩ := ihBind ps' e b b' (by omega) hrm.2.1 hhb.2
            exact ⟨.lam x y { m' with pw := m.pw }, cx :: cy,
              ⟨x, y, cx, cy, hx, hy, rfl, rfl⟩, by simp [Expr.resetMeta, hrmX, hrmY]⟩
          | _ => simp [Expr.resetMeta] at hrm
        | bvar _ | fvar _ _ | sort _ | const _ _ | app _ _ | letE _ _ _ _ | lit _ | proj _ _ _ =>
          exact False.elim hhb
    · intro n g d hf hrm hsp
      cases n with
      | zero => exact ⟨g, [], ⟨hrm, rfl, rfl⟩, rfl⟩
      | succ n' =>
        cases g with
        | app fa a =>
          cases d with
          | app fa' a' =>
            simp only [Expr.resetMeta, Expr.app.injEq] at hrm
            simp only [exprSize] at hf
            have hpfa := exprSize_pos_s4u fa; have hpa := exprSize_pos_s4u a
            obtain ⟨x, cs, hx, hrmX⟩ := ihSp n' fa fa' (by omega) hrm.1 hsp
            obtain ⟨y, cy, hy, hrmY⟩ := ihBind (List.replicate (leadingLams a) .lean) .plain a a'
              (by omega) hrm.2 (hasLeanBinders_replicate_lean_lams_s4u (leadingLams a) a (le_refl _))
            exact ⟨.app x y, cs ++ [cy.flatten], ⟨x, y, cs, cy, hx, hy, rfl, rfl⟩,
              by simp [Expr.resetMeta, hrmX, hrmY]⟩
          | _ => simp [Expr.resetMeta] at hrm
        | bvar _ | fvar _ _ | sort _ | const _ _ | lam _ _ _ | forallE _ _ _
        | letE _ _ _ _ | lit _ | proj _ _ _ => exact False.elim hsp

/-- Unified `StoredRecsRun` discharge (without `[cS₂.TableKeyed]`):
combines `ordinaryStage4_storedRaw_final` + `storedRecShape_of_classesCtors` +
`ordinaryStage4_hnoK_uncond` + `storedRecsRun_of_member_ruleK_false` to produce `out'` and
`StoredRecsRun env_ctors.find? p.toBlockShape rd (Declared.block (m0 :: dataRest) es) out out'`
for BOTH `form ≠ 2` (`kexpr_struct_eq = 1`) and `form = 2` (`wrap_rel = 1`)! -/
theorem ordinaryStage4_storedRaw_scoped
    {calls : List (Call F)} {t : RoleTable} {E₀ : Ixon.Env}
    {A rb : _root_.Address} {c : Ixon.Constant} {lim : Option Nat}
    {env : Env .anon} {b₀ bRec : ByteAddr} {ptrBlk : SV}
    {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {ops : CheckerOps .anon (CheckM .anon)} {w : StructWalkers .anon}
    {feT feR : FEnv .anon} {params : List (Expr .anon)} {tbl : List (NestCtorNf .anon)}
    {rd : ClassRead .anon} {Ms Ms' : List (TargetMajor .anon)}
    {ctors : List (List (ClassCtor .anon))}
    {gGen : ClassGen .anon} {recOf : Nat → Option (Key .anon)} {pw : PropWhen}
    {cvGs : List (ConstantVal .anon)}
    {out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (htrace : OrdinaryGateTrace calls t E₀ A rb lim)
    (hrecA : recordOf E₀ A = some c)
    (hS : LoadedReads.RunStore calls E₀)
    (hbound : Bounded calls)
    (hroute : Route.blockRoute E₀ A = some true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf E₀ (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf E₀ (ctorAddr A i j) = some (constructorProjection A i j))
    (hb₀ : ixAddr b₀ = A)
    (hread : Declared.ReadsBlock calls t E₀ b₀ bRec ptrBlk (m0 :: dataRest) es)
    (hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup)
    (hpMembers : p₀.members = (m0 :: dataRest).map Member.shape)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hcls : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      checkBlockClassesAt semanticEqLvl ops (mkFEnv env₁) env₁ (p₀.complete p₁).toBlockShape
        params ctorsAs = .ok (rd, Ms))
    (hnfs : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      classesNfs ops env_ctors (p₀.complete p₁).toBlockShape (cvTas.map (·.type)) tbl Ms = .ok Ms')
    (hctors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      classesCtors ops env_ctors (p₀.complete p₁).toBlockShape (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors)
    (hgCls : gGen.cls = Ms')
    (hrrules : classRecsRulesOk ops w feT feR gGen recOf pw cvGs rd.recCls = .ok out)
    (hesLen : es.length = out.length)
    (hslots : let p := (p₀.complete p₁).toBlockShape
      let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      ∀ (j : Nat) (e : Eliminator)
        (g : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (sh : LeanRecShape),
        es[j]? = some e → out[j]? = some g → storedRecShape p rd j g.2.1 = some sh →
        e.key = g.1.name ∧
        e.params = g.1.levelParams ∧
        e.rules.length = g.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
          e.rules[k]? = some r → g.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
        sh.rules.length = g.2.2.length ∧
        sh.rules.length = (e.rules.map (·.rhs)).length ∧
        letFree g.1.type = true ∧
        g.1.type.hasFvar = false ∧
        g.1.type.allLevelParamsDefined g.1.levelParams = true ∧
        ((g.1.type.resetMeta = e.type.resetMeta ∧
          HasLeanBinders ({ sh with lets := false }.typePos g.1.type) .plain g.1.type ∧
          ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
            sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧ gr.hasFvar = false ∧
              gr.allLevelParamsDefined g.1.levelParams = true ∧
              gr.resetMeta = dr.resetMeta ∧
              HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
              let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel g.1.type)
                ({ sh with lets := false }.typePos g.1.type) .plain g.1.type
              let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
         (∃ (l : Bool) (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
          sh.rules.length = outRhss.length ∧
          WrapAtFuel.WrapBindersFuel env_ctors.find? l (leanFuel g.1.type)
            ({ sh with lets := l }.typePos g.1.type) .plain g.1.type e.type outTy ct ∧
          (∀ (k : Nat) (r : Nat × Nat) (gr dr outR : Expr .anon),
            sh.rules[k]? = some r → g.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            outRhss[k]? = some outR →
            ∃ (nIh : Nat) (cr : List (List Nat)),
              sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧ gr.hasFvar = false ∧
              gr.allLevelParamsDefined g.1.levelParams = true ∧
              WrapAtFuel.WrapBindersFuel env_ctors.find? l (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr outR cr ∧
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
          (g.2.1.member = none → leadingPis g.1.type = p.majorIdxAt j + 1) ∧
          (g.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j)))) :
    let p := (p₀.complete p₁).toBlockShape
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    ∃ out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
      out'.length = out.length ∧
      StoredRecsRun env_ctors.find? p rd (Declared.block (m0 :: dataRest) es) out out' ∧
      ∀ (j : Nat) (e : Eliminator)
        (g x : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some g → out'[j]? = some x →
        x.2.1 = g.2.1 ∧
        x.1 = { g.1 with type := x.1.type } ∧
        (g.2.1.member = none →
          auxMajorRead p j g.2.1.nPc g.1.levelParams x.1.type =
            auxMajorRead p j g.2.1.nPc g.1.levelParams g.1.type) := by
  intro p env₁ env_ctors
  obtain ⟨out', hout'Len, hout'Slots⟩ :=
    ordinaryStage4_storedRaw_final (find? := env_ctors.find?) (p := p) (rd := rd) hesLen
      (fun j e g he hg => by
        obtain ⟨sh, hsh, _, _, _⟩ := storedRecShape_of_classesCtors hctors hgCls hrrules hg
        exact ⟨sh, hsh, hslots j e g sh he hg hsh⟩)
  refine ⟨out', hout'Len, ?_, fun j e g x he hg hx => ?_⟩
  · refine storedRecsRun_of_member_ruleK_false hesLen hout'Len
      (fun j g hg hsome => ordinaryStage4_hnoK_uncond htrace hrecA hS hbound hroute hmembersA hb₀ hread
        hblockNd hpMembers hInd hCtors hcls hnfs hgCls hrrules hg hsome)
      (fun j e g x he hg hx => ?_)
    obtain ⟨h1, h2, _, _, h5, h6, h7⟩ := hout'Slots j e g x he hg hx
    exact ⟨h1, h2, h5, h6, h7⟩
  · obtain ⟨_, _, _, _, h5, h6, _, _, _, _, hauxEq⟩ := hout'Slots j e g x he hg hx
    exact ⟨h5, h6, hauxEq⟩

/-! ## Section 9: Stage 5 `checkBlockTables` & Complete `stage4_unconditional` Assembly -/

private theorem constsResolve_mono_find_s4u {env env' : Env .anon}
    (hfind : ∀ k ci, env.find? k = some ci → env'.find? k = some ci) :
    ∀ (e : Expr .anon), e.constsResolve env = true → e.constsResolve env' = true
  | .bvar _, _ | .sort _, _ => rfl
  | .fvar _ t, h => constsResolve_mono_find_s4u hfind t h
  | .lit (.natVal _), h => by
    have hm : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true := fun k hk => by
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
      simp [hfind k ci hci]
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨hm _ h.1.1, hm _ h.1.2⟩, hm _ h.2⟩
  | .lit (.strVal _), h => by
    have hm : ∀ k, (env.find? k).isSome = true → (env'.find? k).isSome = true := fun k hk => by
      obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp hk
      simp [hfind k ci hci]
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hm _ h.1.1.1.1.1.1.1.1.1, hm _ h.1.1.1.1.1.1.1.1.2⟩,
      hm _ h.1.1.1.1.1.1.1.2⟩, hm _ h.1.1.1.1.1.1.2⟩, hm _ h.1.1.1.1.1.2⟩,
      hm _ h.1.1.1.1.2⟩, hm _ h.1.1.1.2⟩, hm _ h.1.1.2⟩, hm _ h.1.2⟩, hm _ h.2⟩
  | .const n _, h => by
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h
    simp [Expr.constsResolve, hfind n ci hci]
  | .app f a, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_mono_find_s4u hfind f h.1, constsResolve_mono_find_s4u hfind a h.2⟩
  | .lam t b _, h | .forallE t b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨constsResolve_mono_find_s4u hfind t h.1, constsResolve_mono_find_s4u hfind b h.2⟩
  | .letE t v b _, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    exact ⟨⟨constsResolve_mono_find_s4u hfind t h.1.1, constsResolve_mono_find_s4u hfind v h.1.2⟩,
      constsResolve_mono_find_s4u hfind b h.2⟩
  | .proj s _ e, h => by
    simp only [Expr.constsResolve, Bool.and_eq_true] at h ⊢
    obtain ⟨ci, hci⟩ := Option.isSome_iff_exists.mp h.1
    exact ⟨by simp [hfind s ci hci], constsResolve_mono_find_s4u hfind e h.2⟩

private theorem consBlockRecsT_find?_of_ne_s4u
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon} :
    ∀ (m : Nat) (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (env : Env .anon) {k : Key .anon},
      (∀ o ∈ out, o.1.name ≠ k) →
      (consBlockRecsT f res p m out env).find? k = env.find? k
  | _, [], _, _, _ => rfl
  | m, (cv, M, rhss) :: rest, env, k, hne => by
    unfold consBlockRecsT
    rw [consBlockRecsT_find?_of_ne_s4u (m + 1) rest _ (fun o ho => hne o (List.mem_cons_of_mem _ ho))]
    unfold Env.find?
    simp only [List.find?_cons, ConstantInfo.name, ConstantInfo.toConstantVal,
      beq_eq_false_iff_ne.mpr (hne _ List.mem_cons_self)]

private theorem consBlockRecsT_find?_of_fresh_s4u
    {f : Key .anon → Option (ConstantInfo .anon)} {res : Expr .anon → Bool}
    {p : BlockShape .anon} (m : Nat)
    (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
    (env : Env .anon)
    (hfresh : ∀ o ∈ out, env.find? o.1.name = none)
    {k : Key .anon} {ci : ConstantInfo .anon}
    (hk : env.find? k = some ci) :
    (consBlockRecsT f res p m out env).find? k = some ci := by
  rw [consBlockRecsT_find?_of_ne_s4u m out env (fun o ho heq => by
    have hf := hfresh o ho; rw [heq, hk] at hf; cases hf)]
  exact hk

private theorem hasFvar_false_of_annot_zero_s4u {env : Env .anon} {e e' : Expr .anon}
    (h : rulesJ.annot env 0 e e') (hfv : e.hasFvar = false) : e'.hasFvar = false := by
  have h1 : ∀ (x : Expr .anon), x.WScoped 0 ↔ x.hasFvar = false := by
    intro x
    induction x with
    | bvar _ | sort _ | const _ _ | lit _ => simp [Expr.WScoped, Expr.hasFvar]
    | fvar _ _ => simp [Expr.WScoped, Expr.hasFvar]
    | app f a ihf iha => simp [Expr.WScoped, Expr.hasFvar, ihf, iha]
    | lam t b _ iht ihb | forallE t b _ iht ihb => simp [Expr.WScoped, Expr.hasFvar, iht, ihb]
    | letE t v b _ iht ihv ihb => simp [Expr.WScoped, Expr.hasFvar, iht, ihv, ihb, and_assoc]
    | proj _ _ s ihs => simp [Expr.WScoped, Expr.hasFvar, ihs]
  exact (h1 e').mp (Ix.Kernel.Model.annot_wscoped h ((h1 e).mpr hfv))

private theorem zip_map_fst_s4u {α β : Type} {xs : List α} {ys : List β}
    (h : xs.length = ys.length) : (xs.zip ys).map Prod.fst = xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons a as ih =>
    cases ys with
    | nil => cases h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.map_cons]
      exact congrArg (a :: ·) (ih (Nat.succ.inj h))

private theorem constantValCheckJ_names_eq_s4u {env : Env .anon} {cv cv' : ConstantVal .anon}
    (h : ConstantValCheckJ rulesJ env cv cv') : cv'.name = cv.name := by
  obtain ⟨_, _, rfl⟩ := h; rfl

private theorem blockTeleRunJ_name_eq_s4u {env : Env .anon} {nP : Nat} {ms : MemberShape .anon}
    {cvTa : ConstantVal .anon} {s : Level}
    (h : BlockTeleRunJ rulesJ env nP ms cvTa s) : cvTa.name = ms.cvT.name := by
  obtain ⟨cvT, _, hnm, _, hchk, _⟩ := h
  exact (constantValCheckJ_names_eq_s4u hchk).trans hnm

/-- Unconditional Stage 5 `checkBlockTables` discharge: derives all constructor well-formedness,
`stripPis`, and former-presence invariants directly from `BlockIndsRunJ` + `BlockCtorsRunJ`
and wires `ExtractRecsAndTables.checkBlockTables_of_ordinary`. -/
theorem ordinaryStage4_checkBlockTables_uncond
    {env : Env .anon} {p₀ : BlockParts .anon} {p₁ : BlockShape .anon} {isRec : Bool}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))}
    (hInd : BlockIndsRunJ rulesJ env p₀ isRec (consBlockInds p₁ isRec cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ isRec cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (hshapeLps : ∀ ms ∈ p₀.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₀.lps)
    (hmemNd : p₀.memberNames.Nodup)
    (hfreshRecs : let env₁ := consBlockInds p₁ isRec cvTas 0 env
      let env_ctors := consBlockCtors (p₀.complete p₁).nP ctorsAs env₁
      ∀ o ∈ out', env_ctors.find? o.1.name = none)
    (hfreshAux : let p := (p₀.complete p₁).toBlockShape
      let env₁ := consBlockInds p₁ isRec cvTas 0 env
      let env_ctors := consBlockCtors p.nP ctorsAs env₁
      let env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p 0 out' env_ctors
      ∀ ms ∈ p.members,
        (∀ j, env_recs.find? (projFnName ms.cvT.name j) = none) ∧
        env_recs.find? (projTableName ms.cvT.name) = none) :
    let p := (p₀.complete p₁).toBlockShape
    let env₁ := consBlockInds p₁ isRec cvTas 0 env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    let env_recs := consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p 0 out' env_ctors
    ∃ env₂ : Env .anon,
      checkBlockTables (m := CheckM .anon) p
        (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))) env_recs = .ok env₂ := by
  intro p env₁ env_ctors env_recs
  obtain ⟨ms0, rest, cvTa0, s0, cvs, hmemEq, hcv0, hrestOk, _, hp₁Eq, hcvTasEq, _⟩ := hInd
  have hpMembers : p.members = p₀.members := by
    simp [p, hp₁Eq, BlockShape.withSorts]
  have hpLps : p.lps = p₀.lps := by
    simp [p, hp₁Eq, BlockShape.withSorts, BlockShape.lps]
  have hcvTasNames : cvTas.map (·.name) = p₀.memberNames := by
    rw [hcvTasEq, BlockShape.memberNames, hmemEq]
    simp only [List.map_cons, blockTeleRunJ_name_eq_s4u hcv0, List.map_map]
    congr 1
    apply List.ext_getElem (by simp [hrestOk.1])
    intro i hi1 hi2
    have hiRest : i < rest.length := by simpa using hi2
    have hiCvs : i < cvs.length := hrestOk.1 ▸ hiRest
    obtain ⟨cv, hcvAt, htele⟩ := hrestOk.2 i (rest[i]'hiRest) (List.getElem?_eq_getElem hiRest)
    have hcvEq : cvs[i]'hiCvs = cv :=
      Option.some.inj ((List.getElem?_eq_getElem hiCvs).symm.trans hcvAt)
    simp only [List.getElem_map, Function.comp_def, hcvEq]
    exact blockTeleRunJ_name_eq_s4u htele
  have hlenCvTas : cvTas.length = p.members.length := by
    have := congrArg List.length hcvTasNames
    simpa [BlockShape.memberNames, hpMembers] using this
  have hlenZip : (p.members.zip cvTas).length = p.members.length := by
    rw [List.length_zip, hlenCvTas, Nat.min_self]
  have hlenCtorsAs : ctorsAs.length = p.members.length := hCtors.1.trans hlenZip
  have hlenSortsss : sortsss.length = p.members.length := hCtors.2.1.trans hlenZip
  have hlenSorts : p.memberSorts.length = p.members.length := by
    simp [p, hp₁Eq, BlockShape.withSorts, hmemEq, hrestOk.1]
  have hcvTasNd : (cvTas.map (·.name)).Nodup := hcvTasNames ▸ hmemNd
  have hmemEq_entries :
      (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))).map (·.1.cvT.name) =
        p₀.memberNames := by
    have hlenRhs : (ctorsAs.zip (sortsss.zip p.memberSorts)).length = p.members.length := by
      simp [hlenCtorsAs, hlenSortsss, hlenSorts]
    have hfst := zip_map_fst_s4u hlenRhs.symm
    have hmap : (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))).map (·.1.cvT.name) =
        ((p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts))).map Prod.fst).map (·.cvT.name) := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hfst, hpMembers]; rfl
  obtain ⟨_, hctFresh⟩ := blockCtorsRunJ_freshAt hCtors
  have hfindLift : ∀ k ci, env₁.find? k = some ci → env_recs.find? k = some ci := by
    intro k ci hk
    apply consBlockRecsT_find?_of_fresh_s4u 0 out' env_ctors hfreshRecs
    rw [consBlockCtors_find?_of_not_mem' (fun cs hcs c hc heq => by
      have hf := (hctFresh cs hcs c hc).1
      rw [heq, hk] at hf; cases hf)]
    exact hk
  refine checkBlockTables_of_ordinary (p := p) (env := env_recs)
    (entries := p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
    (by rw [hmemEq_entries]; exact hmemNd)
    (fun e he => by
      have hmem : e.1 ∈ p.members := by
        have hlenRhs : (ctorsAs.zip (sortsss.zip p.memberSorts)).length = p.members.length := by
          simp [hlenCtorsAs, hlenSortsss, hlenSorts]
        rw [← zip_map_fst_s4u hlenRhs.symm]
        exact List.mem_map_of_mem he
      exact hfreshAux e.1 hmem)
    (fun ms cA sorts s hmemE _ => ?_)
  obtain ⟨idx, hidxE, hgetE⟩ := List.mem_iff_getElem.mp hmemE
  have hidxM : idx < p.members.length := by simp only [List.length_zip] at hidxE; omega
  have hidxC : idx < ctorsAs.length := by omega
  have hmsEq : p.members[idx]'hidxM = ms := by simpa using congrArg Prod.fst hgetE
  have hcsEq : ctorsAs[idx]'hidxC = [cA] := by simpa using congrArg (fun x => x.2.1) hgetE
  have hiZ : idx < (p.members.zip cvTas).length := by rw [List.length_zip]; omega
  obtain ⟨cs', _, hcs', _, hdeclC⟩ := hCtors.2.2 idx _ (List.getElem?_eq_getElem hiZ)
  have hcs'Eq : cs' = [cA] :=
    Option.some.inj (hcs'.symm.trans ((List.getElem?_eq_getElem hidxC).trans (by rw [hcsEq])))
  subst hcs'Eq
  have hmsCtLen : ms.ctors.length = 1 := by
    have h1 := hdeclC.1
    simp only [List.getElem_zip, hmsEq] at h1
    exact h1.symm
  obtain ⟨c0, hc0Eq⟩ : ∃ c0, ms.ctors = [c0] := by
    cases h : ms.ctors with
    | nil => simp [h] at hmsCtLen
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [h] at hmsCtLen
  have hc0At : ((p.members.zip cvTas)[idx]'hiZ).1.ctors[0]? = some c0 := by
    simp [List.getElem_zip, hmsEq, hc0Eq]
  obtain ⟨hnF_eq, _, _, hrun⟩ := hdeclC.2.2 0 c0 cA hc0At rfl
  obtain ⟨type', hcvRun, hcA1Eq⟩ := hrun.1
  obtain ⟨_, _, _, _, hlb0, hfv0, hann0, hdef0, hres0, _⟩ := hcvRun
  have hcATyEq : cA.1.type = type' := by rw [hcA1Eq]
  have hcALpsEq : cA.1.levelParams = p.lps := by
    rw [hcA1Eq, hpLps]
    exact hshapeLps ms (hpMembers ▸ hmsEq ▸ List.getElem_mem hidxM) c0 (by rw [hc0Eq]; exact List.mem_cons_self)
  obtain ⟨cbs, cbody, hst, _⟩ := hrun.2.1
  have hstripSome : (cA.1.type.stripPis (p.nP + cA.2)).isSome = true := by
    rw [hnF_eq, hst]; rfl
  have hcvIdx : idx < cvTas.length := hlenCvTas.symm ▸ hidxM
  have hnameEq : (cvTas[idx]'hcvIdx).name = ms.cvT.name := by
    have h1 := congrArg (fun l => l[idx]?) hcvTasNames
    have hidx0 : idx < p₀.members.length := hpMembers ▸ hidxM
    simp only [List.getElem?_map, List.getElem?_eq_getElem hcvIdx,
      BlockShape.memberNames, List.getElem?_eq_getElem hidx0, Option.map_some,
      Option.some.injEq] at h1
    have hms0 : p₀.members[idx]'hidx0 = ms := by
      rw [← hmsEq]
      exact Option.some.inj (by
        rw [← List.getElem?_eq_getElem hidx0, ← List.getElem?_eq_getElem hidxM, hpMembers])
    rw [h1, hms0]
  have hci : env₁.find? ms.cvT.name =
      some (.indInfo (cvTas[idx]'hcvIdx) (blockCapsAt p₁ (0 + idx) isRec)) := by
    rw [← hnameEq]
    exact consBlockInds_find?_at (p₁ := p₁) (isRec := isRec) (i := 0) (env := env)
      hcvTasNd (List.getElem?_eq_getElem hcvIdx)
  refine ⟨hstripSome, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hcATyEq]; exact hasFvar_false_of_annot_zero_s4u hann0 hfv0
  · rw [hcATyEq, ← hcALpsEq, hcA1Eq]; exact hdef0
  · rw [hcATyEq]; exact constsResolve_mono_find_s4u hfindLift type' hres0
  · rw [hcATyEq]; exact Ix.Kernel.Model.annot_bounded hann0 hlb0
  · exact Option.isSome_iff_exists.mpr ⟨_, hfindLift _ _ hci⟩

private theorem classRecOf_isSome_of_mem_s4u {recCls : List Nat} {cvGs : List (ConstantVal .anon)}
    {t : Nat} (hlen : cvGs.length = recCls.length) (hmem : t ∈ recCls) :
    (classRecOf recCls cvGs t).isSome = true := by
  obtain ⟨r, hrLt, hrEq⟩ := List.mem_iff_getElem.mp hmem
  unfold classRecOf
  rw [Option.isSome_map, List.find?_isSome]
  refine ⟨r, List.mem_range.mpr (hlen.symm ▸ hrLt), ?_⟩
  simp [List.getD_eq_getElem?_getD, hrLt, hrEq]

private theorem classFieldsOf_recursive_ihs_s4u {p : BlockShape .anon} {ctor : Key .anon}
    {ihs : List (Nat × Nat)} :
    ∀ (fvs : List (Expr .anon)) (i0 : Nat) (ks : List ClassField),
      classFieldsOf (m := CheckM .anon) p ctor ihs i0 fvs = .ok ks →
      ∀ (j t tele : Nat), ks[j]? = some (.recursive t tele) →
        ∃ a, ihs.filter (·.1 == i0 + j) = [(a, t)]
  | [], _, ks, h, j, _, _, hj => by
    simp only [classFieldsOf, pure, Except.pure, Except.ok.injEq] at h
    subst h; cases hj
  | f :: fs, i0, ks, h, j, t, tele, hj => by
    unfold classFieldsOf at h
    dsimp only at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ks', hks', h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [Except.ok.injEq] at h
      subst h
      cases j with
      | zero => simp at hj
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have ih := classFieldsOf_recursive_ihs_s4u fs (i0 + 1) ks' hks' j' t tele hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih
    · rename_i hflt
      simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ks', hks', h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [Except.ok.injEq] at h
      subst h
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, ClassField.recursive.injEq] at hj
        exact ⟨_, by simpa [Nat.add_zero, hj.1] using hflt⟩
      | succ j' =>
        simp only [List.getElem?_cons_succ] at hj
        have ih := classFieldsOf_recursive_ihs_s4u fs (i0 + 1) ks' hks' j' t tele hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j'] using ih
    · simp [throw, bind, Except.bind] at h

private theorem classFieldsOf_length_s4u {p : BlockShape .anon} {ctor : Key .anon}
    {ihs : List (Nat × Nat)} :
    ∀ (fvs : List (Expr .anon)) (i0 : Nat) (ks : List ClassField),
      classFieldsOf (m := CheckM .anon) p ctor ihs i0 fvs = .ok ks →
      ks.length = fvs.length
  | [], _, ks, h => by simp [classFieldsOf, pure, Except.pure] at h; subst h; rfl
  | f :: fs, i0, ks, h => by
    unfold classFieldsOf at h
    dsimp only at h
    split at h
    · simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ks', hks', h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [Except.ok.injEq] at h; subst h
      exact congrArg Nat.succ (classFieldsOf_length_s4u fs (i0 + 1) ks' hks')
    · simp only [bind, Except.bind, pure, Except.pure] at h
      obtain ⟨ks', hks', h⟩ := Ix.Kernel.exceptBind_ok h
      simp only [Except.ok.injEq] at h; subst h
      exact congrArg Nat.succ (classFieldsOf_length_s4u fs (i0 + 1) ks' hks')
    · simp [throw, bind, Except.bind] at h

private theorem classMinorSlot_eq_at_s4u {rd : ClassRead .anon} {c s s' : Nat} {C : Key .anon}
    {ihs ihs' : List (Nat × Nat)}
    (hslot : classMinorSlot (m := CheckM .anon) rd c C = .ok (s', ihs'))
    (huniq : ∀ s2 c2 C2 ihs2, rd.slots[s2]? = some (.minor c2 C2 ihs2) → c2 = c → C2 = C → s2 = s)
    (hat : rd.slots[s]? = some (.minor c C ihs)) :
    s' = s ∧ ihs' = ihs := by
  unfold classMinorSlot at hslot
  dsimp only at hslot
  split at hslot
  · rename_i hit hhits
    simp only [pure, Except.pure, Except.ok.injEq] at hslot
    subst hslot
    have hmemHit := hhits ▸ (List.mem_cons_self : (s', ihs') ∈ [(s', ihs')])
    obtain ⟨s2, hs2R, hmatch⟩ := List.mem_filterMap.mp hmemHit
    have hs2Lt : s2 < rd.slots.length := List.mem_range.mp hs2R
    rw [List.getElem?_eq_getElem hs2Lt] at hmatch
    cases hsl : rd.slots[s2]'hs2Lt with
    | motive _ => rw [hsl] at hmatch; cases hmatch
    | minor c2 C2 ihs2 =>
      rw [hsl] at hmatch; dsimp only at hmatch
      split at hmatch
      · rename_i hcond
        simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        obtain ⟨rfl, rfl⟩ := hmatch
        have hs2Eq : s2 = s := huniq s2 c2 C2 ihs2 (by rw [List.getElem?_eq_getElem hs2Lt, hsl]) hcond.1 hcond.2
        subst hs2Eq
        have h1 : ClassSlot.minor c2 C2 ihs2 = ClassSlot.minor c C ihs :=
          Option.some.inj (by rw [← hsl, ← List.getElem?_eq_getElem hs2Lt, hat])
        cases h1; exact ⟨rfl, rfl⟩
      · cases hmatch
  · simp [throw] at hslot

/-- Master Stage 4 + Stage 5 unconditional assembly (without `[cS₂.TableKeyed]`):
parameterized over `cS₂ : Core.ScopedCtx` assuming only the `stagedOver` invariants
(`cS₂.env = env_ctors`, `cS₂.allowed = fun _ => True`, `cS₂.κ` agreeing with `keyOf` on `env_ctors`,
`CoreEnvFacts`, `ScopedLoadFacts`, `CoreGood`), wires all Stage 4+5 components
(`ordinaryStage4_slotHeader_scoped`, `ordinaryStage4_primary_target_order_final`,
`ordinaryStage4_hnfs_and_classesNfs_uncond`, `ordinaryStage4_classesCtors_uncond`,
`ordinaryStage4_classFormerTys_uncond`, `ordinaryStage4_prefixBinders_uncond`,
`ordinaryStage4_classRecTysOk_scoped`, `ordinaryStage4_classRecsRulesOk_uncond`,
`ordinaryStage4_storedRaw_scoped`, `ordinaryStage4_fire_ne_inert_both_uncond`,
`checkBlockRec_of_scopedRecSlots_ref`, `ordinaryStage4_checkBlockTables_uncond`)
to produce all four Stage 4+5 outputs of `DeclBlockRunJ` (`checkBlockRec`, `StoredRecsRun`,
`tgtStoredRules_fire_ne_inert` on `out'`, and `checkBlockTables`)! -/
theorem stage4_unconditional
    {T : OracleTables} (hT : OracleSound T)
    {cS₂ : Core.ScopedCtx} {calls csFam : List (Call F)}
    {A rb : _root_.Address} {c crb : Ixon.Constant}
    {members rs : Array Ixon.MutConst}
    {b₀ bRec : ByteAddr} {rcBlk ptrBlk locator famOut : SV}
    {hMid hFamEnd : Heap F}
    {env : Env .anon} {m0 : Member} {dataRest : List Member} {es : List Eliminator}
    {p₀ : BlockParts .anon} {p₁ : BlockShape .anon}
    {cvTas : List (ConstantVal .anon)} {ctorsAs : List (List (ConstantVal .anon × Nat))}
    {sortsss : List (List (List Level))}
    {rootFuel : Expr .anon → Nat} {seedFuel : NestKey .anon → Nat}
    {ctx : NestCtx .anon} {holes : List (Expr .anon)}
    {ks : List (List (List NestFieldKind))} {nfs : List (List (Expr .anon))}
    {st₀ st : NestState .anon} {seeds : List (NestKey .anon × Nat)}
    {rd : ClassRead .anon} {Ms : List (TargetMajor .anon)}
    {nl delta : Nat} {nested : Bool}
    -- `stagedOver`-compatible `cS₂` invariants (ZERO `[cS₂.TableKeyed]`):
    (hcS₂Env : cS₂.env = consBlockCtors (p₀.complete p₁).nP ctorsAs
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env))
    (hall : ∀ cl, cS₂.allowed cl)
    (ht : cS₂.t.check = .ok ()) (htwf : cS₂.t.wf = true)
    (hκ_find : ∀ a ci, cS₂.env.find? (Core.keyOf cS₂.t a) = some ci → cS₂.κ a = Core.keyOf cS₂.t a)
    (hef : Core.CoreEnvFacts cS₂.toCtx)
    (hlf : Core.ScopedLoadFacts cS₂)
    (hgood : Core.CoreGood cS₂ calls)
    (hstore : Ix.Kernel.Open.StoreInv cS₂.env)
    (hthm : Ix.Kernel.ThmLevels cS₂.env)
    (har : Ix.Kernel.StoreAr cS₂.env)
    -- Gate trace & `check_family` invariants:
    (htrace : OrdinaryGateTrace calls cS₂.t cS₂.E A rb cS₂.lim)
    (hS : LoadedReads.RunStore calls cS₂.E)
    (hroute : Route.blockRoute cS₂.E A = some true)
    (hmembersA : ∀ ms, c.info = .muts ms → ∀ i m, ms[i]? = some m →
      recordOf cS₂.E (memberAddr A i m) = some (memberProjection A i m) ∧
      ∀ ind j, m = .indc ind → j < ind.ctors.size →
        recordOf cS₂.E (ctorAddr A i j) = some (constructorProjection A i j))
    (hsubFam : ∀ cl ∈ csFam, cl ∈ calls)
    (hownerRef : AddressRef hMid b₀ ptrBlk)
    (hrecRef : AddressRef hMid bRec locator)
    (hownerEq : ixAddr b₀ = A) (hrecEq : ixAddr bRec = rb)
    (hrcRep : Core.RCRep cS₂.t cS₂.lim hMid rcBlk)
    (hrecA : recordOf cS₂.E A = some c) (hmutsA : c.info = .muts members)
    (honlyI : ∀ m ∈ members.toList, ∃ ind, m = .indc ind)
    (hrecRb : recordOf cS₂.E rb = some crb) (hmutsRb : crb.info = .muts rs)
    (hmemRb : ∀ i m, rs[i]? = some m →
      recordOf cS₂.E (memberAddr rb i m) = some (memberProjection rb i m))
    (obsFam : ObsFn W "KernelModeled::check_family" [rcBlk, ptrBlk, locator] hMid famOut hFamEnd csFam)
    -- Recursor ref / projection availability in `cS₂.env`:
    (husedRec : ∀ (j : Nat) (r : Ixon.Recursor), rs[j]? = some (Ixon.MutConst.recr r) →
      ∀ x, Ingress.RefUsed crb.refs.toList crb.sharing.toList r.typ x →
        ∃ ci, cS₂.env.find? (Core.keyOf cS₂.t x) = some ci)
    (hprjPerm : ∀ (j : Nat) (r : Ixon.Recursor), rs[j]? = some (Ixon.MutConst.recr r) →
      ∀ x, PrjUsedS4U crb.refs.toList crb.sharing.toList r.typ x →
        Core.ProjPermitted cS₂.κ x)
    -- Oracle pinning for canonical recursor annotations:
    (hannRec : ∀ e tyA, canonRecAnnPin cS₂.E rb rs es cS₂.env 0 e = some tyA →
      T.ann cS₂.env 0 e = some tyA)
    -- Stage 1–3 outputs & block shape invariants:
    (hread : Declared.ReadsBlock calls cS₂.t cS₂.E b₀ bRec ptrBlk (m0 :: dataRest) es)
    (helim : DeclaredElimination (m0 :: dataRest) es)
    (hblockNd : ((Declared.block (m0 :: dataRest) es).map (·.name)).Nodup)
    (hpMembers₀ : p₀.members = (m0 :: dataRest).map Member.shape)
    (hshapeLps : ∀ ms ∈ p₀.members, ∀ c ∈ ms.ctors, c.1.levelParams = p₀.lps)
    (hmemNd : p₀.memberNames.Nodup)
    (hpK : (p₀.complete p₁).toBlockShape.k = members.size)
    (hpMemLen : (p₀.complete p₁).toBlockShape.memberNames.length = members.size)
    (hpMemAt : ∀ i < members.size,
      (p₀.complete p₁).toBlockShape.memberNames[i]? = some (keyOf cS₂.t (Core.iprjAddr A i)))
    (hpRecsLen : (p₀.complete p₁).toBlockShape.recs.length = rs.size)
    (hesLen : es.length = rs.size)
    (hlps : (p₀.complete p₁).toBlockShape.lps = List.range nl)
    (hlarge : (p₀.complete p₁).toBlockShape.large = (delta == 1))
    (helimParam : delta = 1 → (p₀.complete p₁).toBlockShape.elim = nl)
    (hdelta : delta ≤ 1)
    (hrecParams : ∀ rcS ∈ (p₀.complete p₁).toBlockShape.recs,
      rcS.cvR.levelParams = Ix.Kernel.Reader.recLps (delta == 1) (List.range nl))
    (hunres : ∀ rcS ∈ (p₀.complete p₁).toBlockShape.recs, reservedRecName rcS.cvR.name = false)
    (hrecNamesNd : ((p₀.complete p₁).toBlockShape.recs.map (·.cvR.name)).Nodup)
    (hrecFront : ∀ rcS ∈ (p₀.complete p₁).toBlockShape.recs,
      cS₂.env.find? rcS.cvR.name = none ∧
      reservedBasisNames.contains rcS.cvR.name = false ∧
      rcS.cvR.name.isProjFnShape = false)
    (hlargeRes : ∀ m u d, (m0 :: dataRest)[0]? = some m → EndsAt (m.raw.params + m.raw.indices) m.type u →
      (d == (1 : Nat)) = u.isNeverZero →
      (p₀.complete p₁).toBlockShape.large = (d == 1) ∧
      (p₀.complete p₁).toBlockShape.resSort.isNeverZero = u.isNeverZero)
    (hInd : BlockIndsRunJ rulesJ env p₀ (blockRawRec p₀)
      (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cvTas p₁)
    (hCtors : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      BlockCtorsRunJ rulesJ env₁ env₁ (p₀.complete p₁).toBlockShape
        ((p₀.complete p₁).members.zip cvTas) ctorsAs sortsss)
    (henvExt : EnvExt (consBlockInds p₁ (blockRawRec p₀) cvTas 0 env) cS₂.env)
    (hctx : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      blockNestCtx (m := CheckM .anon) (p₀.complete p₁).toBlockShape cvTas env₁.find? = .ok (ctx, holes))
    (hft : ∀ ty ∈ cvTas.map (·.type), noMemberConst (p₀.complete p₁).toBlockShape.memberNames ty)
    (hpos : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      checkBlockPositivityAt semanticEqLvl rootFuel (oracleOps T) env₁ env₁.find?
        (p₀.complete p₁) cvTas ctorsAs = .ok (ks, nfs, st₀))
    (hseeds : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      nestSeedsAt semanticEqLvl seedFuel (oracleOps T) env₁ ctx seeds st₀ = .ok st)
    (hcls : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      checkBlockClassesAt semanticEqLvl (oracleOps T) (mkFEnv env₁) env₁
        (p₀.complete p₁).toBlockShape ctx.params ctorsAs = .ok (rd, Ms))
    -- Slot data connecting `p.recs`, `es`, and `rs`:
    (hslotData : let p := (p₀.complete p₁).toBlockShape
      ∀ (j : Nat) (rcS : RecShape .anon) (el : Eliminator),
        p.recs[j]? = some rcS → es[j]? = some el →
        ∃ r tyId,
          rs[j]? = some (.recr r) ∧
          rcS.tgt = recTargetOf p.memberNames rcS.mI rcS.cvR.type ∧
          rcS.mI = r.params.toNat + r.motives.toNat + r.minors.toNat + r.indices.toNat ∧
          rcS.cvR.type = el.type ∧
          rcS.cvR.levelParams = el.params ∧
          el.params.length = r.lvls.toNat ∧
          el.params.Perm (List.range el.params.length) ∧
          el.type.hasFvar = false ∧
          (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb id (blockSelf cS₂.t rb rs)).read r.typ = .ok tyId ∧
          (exprReader cS₂.t (fun x => cS₂.E.blobs.get? x) crb (Ix.Kernel.Reader.recParam el.params)
            (blockSelf cS₂.t rb rs)).read r.typ = .ok el.type)
    -- Auxiliary-class narrowing hooks (vacuously true for non-nested blocks; instantiated from trace):
    (hinertAux : let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
      let p := (p₀.complete p₁).toBlockShape
      ∀ M ∈ Ms, M.member = none →
        ∀ e ∈ st.ctorNfs.toList, M.ctors.any (·.1.name == e.ctor) = true →
        Level.isEquivList M.lvls e.lvls = some true →
        ∀ (j : Nat) (a b : Expr .anon), M.ds[j]? = some a → e.ds[j]? = some b →
          a.bvarB = 0 → b.bvarB = 0 → a.fvarB ≤ M.pfvs.length → b.fvarB ≤ M.pfvs.length →
          let absM := targetAbs p.memberNames (p.lps.map .param)
            (targetHoles (cvTas.map (·.type)) M.pfvs.length)
          let ca := targetCanonParams M.pfvs a
          let cb := targetCanonParams M.pfvs b
          absM ca ≠ absM cb →
            fvarTysMemberFree p.memberNames ca ∧
            fvarTysMemberFree p.memberNames cb ∧
            (∃ ta, InertInfer env₁ p.memberNames (p.lps.map .param)
              (cvTas.map (·.type)) .full (M.pfvs.length + (cvTas.map (·.type)).length) ca ta) ∧
            (∃ tb, InertInfer env₁ p.memberNames (p.lps.map .param)
              (cvTas.map (·.type)) .full (M.pfvs.length + (cvTas.map (·.type)).length) cb tb))
    -- Class/slot structural agreement for `classesCtors`, `classRecTysOk`, `classRecsRulesOk`, `StoredRecsRun`:
    (hrecClsLen : (p₀.complete p₁).toBlockShape.recs.length = rd.recCls.length)
    (hclassStage : ∀ (Ms' : List (TargetMajor .anon)),
      classesNfs (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
        st.ctorNfs.toList Ms = .ok Ms' →
      (∀ M ∈ Ms', (M.ctors.map (·.1.name)).Nodup) ∧
      (∀ (s c : Nat) (C : Key .anon) (ihs : List (Nat × Nat)),
        rd.slots[s]? = some (.minor c C ihs) →
        ∃ M, Ms'[c]? = some M ∧ ∃ cA ∈ M.ctors, cA.1.name = C) ∧
      (∀ c ∈ rd.recCls, c < Ms'.length) ∧
      (∀ c < Ms'.length, c ∈ rd.recCls) ∧
      (∀ (j : Nat) (M : TargetMajor .anon), Ms'[j]? = some M →
        ∀ (k : Nat) (cA : ConstantVal .anon × Nat), M.ctors[k]? = some cA →
          let p := (p₀.complete p₁).toBlockShape
          ∃ (e0 : NestCtorNf .anon) (s : Nat) (ihs : List (Nat × Nat)) (ksF : List ClassField),
            (M.nfs.filter (·.ctor == cA.1.name)).head? = some e0 ∧
            (e0.ty.stripPis cA.2).isSome = true ∧
            s < rd.slots.length ∧
            rd.slots[s]? = some (.minor j cA.1.name ihs) ∧
            (∀ s' c' C' ihs', rd.slots[s']? = some (.minor c' C' ihs') →
              c' = j → C' = cA.1.name → s' = s) ∧
            ∀ (fvs : List (Expr .anon)) (body0 : Expr .anon),
              openPisAtFvars cA.2 e0.ty (p.nP + p.k) = some (fvs, body0) →
              fvs.length = ksF.length ∧
              (∀ (i : Nat) (f : Expr .anon) (kf : ClassField),
                fvs[i]? = some f → ksF[i]? = some kf →
                let w := f.fvarTypeD
                (w.nestOcc p.memberNames 0 0 = false ∧ ihs.filter (·.1 == i) = [] ∧ kf = .ordinary) ∨
                (∃ t, w.nestOcc p.memberNames 0 0 = true ∧ ihs.filter (·.1 == i) = [(i, t)] ∧
                  kf = .recursive t w.piBinders.1.length)) ∧
              ∀ (i t tele : Nat),
                ksF[i]? = some (.recursive t tele) →
                let Mc := Ms'.getD t default
                ∃ teleB leaf I us',
                  (fvs.getD i default).fvarTypeD.stripPis tele = some (teleB, leaf) ∧
                  leaf.getAppFn = .const I us' ∧ I = Mc.ind ∧
                  (Expr.mkAppN (.const I us') (leaf.getAppArgs.take Mc.nPc)).nestOcc p.memberNames 0 0 = true ∧
                  targetClassMatch (oracleOps T) cS₂.env p (cvTas.map (·.type))
                    Mc.pfvs Mc.lvls Mc.ds us' (leaf.getAppArgs.take Mc.nPc) = .ok true ∧
                  (∀ e ∈ M.nfs.filter (·.ctor == cA.1.name),
                    ∃ f, ((targetPiDomsWith fvs e.ty).getD [])[i]? = some f ∧
                      (fvs.getD i default).fvarTypeD.eraseFVarTys = f.eraseFVarTys) ∧
                  t < Ms'.length))
    (hrecTyStage : ∀ (Ms' : List (TargetMajor .anon)) (ctors : List (List (ClassCtor .anon)))
        (formerTysC : List (Expr .anon)) (pre : List (Expr .anon × BinderMeta))
        (tyAs : List (Expr .anon)),
      classesNfs (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
        st.ctorNfs.toList Ms = .ok Ms' →
      classesCtors (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
        rd Ms' 0 Ms' = .ok ctors →
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv cS₂.env) cvTas) = .ok formerTysC →
      let p := (p₀.complete p₁).toBlockShape
      let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, pre⟩
      (⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, []⟩ : ClassGen .anon).prefixBinders = some pre →
      p.recs.length = tyAs.length →
      (∀ (j : Nat) (rc : RecShape .anon) (tyA : Expr .anon) (c : Nat),
        p.recs[j]? = some rc → tyAs[j]? = some tyA → rd.recCls[j]? = some c →
        rc.tgt = (g.cls.getD c default).member.getD p.k ∧
        rc.rP = g.nP + g.slots.length ∧
        rc.mI = rc.rP + (g.cls.getD c default).nIdx ∧
        tyA.allLevelParamsDefined rc.cvR.levelParams = true ∧
        letFree tyA = true ∧
        ∀ gty, classGenRecTy g c = some gty →
          gty.looseBVarsBounded 0 = true ∧
          gty.hasFvar = false ∧
          gty.allLevelParamsDefined rc.cvR.levelParams = true ∧
          gty.constsResolve cS₂.env = true ∧
          Decl.defnAritiesOk cS₂.env.find? gty = true ∧
          (∃ s, rulesJ.infer cS₂.env 0 gty s) ∧
          (∀ s, rulesJ.infer cS₂.env 0 gty s → ∃ u, rulesJ.sort cS₂.env 0 s u) ∧
          (rulesJ.defeq cS₂.env 0 tyA gty ∨
            ∃ (rcV flat slot nc block idx np nm nn lvls family own rules tyV pty pnl pni elim off : SV)
              (h h' : Heap F),
              ScopedCanonicalGenFacts calls rcV flat slot nc block idx np nm nn lvls family own rules
                tyV pty pnl pni elim off h h' ∧
              Core.RCRep cS₂.t cS₂.lim h rcV ∧
              Core.Tm (Core.keyOf cS₂.t) 0 Core.FireAux.Γ₀ h 0 (Core.posOf rc.cvR.levelParams tyA) tyV ∧
              ∀ h₀ h₁ canonTy csB,
                Heap.Extends h h₀ →
                ObsFn Obs.W "KernelCheck::build_rec_type"
                  [rcV, pty, pnl, np, pni, elim, off, flat, own, slot] h₀ canonTy h₁ csB →
                Core.Tm cS₂.κ 0 Core.FireAux.Γ₀ h₁ 0 (Core.posOf rc.cvR.levelParams gty) canonTy)))
    (hrecRuleStage : ∀ (Ms' : List (TargetMajor .anon)) (ctors : List (List (ClassCtor .anon)))
        (formerTysC : List (Expr .anon)) (pre : List (Expr .anon × BinderMeta))
        (gtys : List (Expr .anon)),
      classesNfs (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
        st.ctorNfs.toList Ms = .ok Ms' →
      classesCtors (oracleOps T) cS₂.env (p₀.complete p₁).toBlockShape (cvTas.map (·.type))
        rd Ms' 0 Ms' = .ok ctors →
      Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv cS₂.env) cvTas) = .ok formerTysC →
      let p := (p₀.complete p₁).toBlockShape
      let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, pre⟩
      let cvGs := (p.recs.zip gtys).map fun (rc, gty) => { rc.cvR with type := gty }
      let feR := classFeR p Ms' cvGs rd.recCls (mkFEnv cS₂.env)
      let recOf := classRecOf rd.recCls cvGs
      (⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, []⟩ : ClassGen .anon).prefixBinders = some pre →
      gtys.length = p.recs.length →
      ∀ (j : Nat) (cvG : ConstantVal .anon) (c : Nat),
        cvGs[j]? = some cvG → rd.recCls[j]? = some c →
        ∀ (k : Nat) (x : ClassCtor .anon), (g.ctors.getD c [])[k]? = some x →
        ∀ gen, classGenRule g recOf (cvG.levelParams.map .param) c x = some gen →
          let n := g.nP + g.slots.length + x.nF
          gen.looseBVarsBounded 0 = true ∧
          gen.hasFvar = false ∧
          gen.allLevelParamsDefined cvG.levelParams = true ∧
          gen.constsResolveF feR = true ∧
          (∀ rbs rbody, gen.stripLams n = some (rbs, rbody) →
            rbs.all (fun b => b.1.constsResolveF (mkFEnv cS₂.env)) = true) ∧
          ∃ (fvs : List (Expr .anon)) (minorIdx motIdx d : Nat)
            (minorTy maj : Expr .anon) (args ifs margs : List (Expr .anon)),
            openLamsAtFvars n gen 0 = some (fvs, Expr.mkAppN (.fvar minorIdx minorTy) args) ∧
            minorIdx < n ∧
            margs.length = ifs.length + 1 ∧
            instPisWith args minorTy =
              some (Expr.mkAppN (.fvar motIdx
                (closeTelescope (ifs.map classBinder) d (.forallE maj (.sort g.elim) default))) margs) ∧
            ∀ (i : Nat) (a dom body : Expr .anon) (bm : BinderMeta),
              args[i]? = some a →
              instPisWith (args.take i) minorTy = some (.forallE dom body bm) →
              ∃ aty, Infer feR.env .full n a aty ∧ DefEq feR.env n aty dom)
    (hstoredAndFire : ∀ (Ms' : List (TargetMajor .anon)) (ctors : List (List (ClassCtor .anon)))
        (formerTysC : List (Expr .anon)) (pre : List (Expr .anon × BinderMeta))
        (cvGs : List (ConstantVal .anon))
        (out : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      let p := (p₀.complete p₁).toBlockShape
      let g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
        structElimLevel p.elim p.large, pre⟩
      classesNfs (oracleOps T) cS₂.env p (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' →
      classesCtors (oracleOps T) cS₂.env p (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors →
      classRecsRulesOk (oracleOps T) .plain (mkFEnv cS₂.env)
        (classFeR p Ms' cvGs rd.recCls (mkFEnv cS₂.env)) g
        (classRecOf rd.recCls cvGs) (Level.zeronessOf g.elim) cvGs rd.recCls = .ok out →
      out.length = p.recs.length →
      (∀ (j : Nat) (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (c : Nat),
        out[j]? = some entry → rd.recCls[j]? = some c →
        entry.2.1 = g.cls.getD c default ∧
        p.rulePrefixAt j = g.pre.length ∧
        p.majorIdxAt j = g.pre.length + (g.cls.getD c default).nIdx ∧
        classGenRecTy g c = some entry.1.type ∧
        (∃ motSlot, (ClassRead.motiveSlot ⟨g.slots, []⟩ c).getD 0 = motSlot ∧ g.nP + motSlot < g.pre.length) ∧
        (∀ m, (g.cls.getD c default).member = some m →
          (g.cls.getD c default).nPc ≤ g.pre.length ∧
          (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
          (∀ k < (g.cls.getD c default).nPc, ∃ tyK, (g.cls.getD c default).ds[k]? = some (.fvar k tyK)) ∧
          (∀ ct ∈ (g.cls.getD c default).ctors, (g.cls.getD c default).lvls = ct.1.levelParams.map Level.param)) ∧
        ((g.cls.getD c default).member = none →
          entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
          (g.cls.getD c default).ds.length = (g.cls.getD c default).nPc ∧
          ∀ d ∈ (g.cls.getD c default).ds,
            d.bvarB = 0 ∧ d.fvarB ≤ g.pre.length ∧ d.constsResolve cS₂.env = true)) ∧
      (∀ (j : Nat) (e : Eliminator)
        (entry : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)) (sh : LeanRecShape),
        es[j]? = some e → out[j]? = some entry → storedRecShape p rd j entry.2.1 = some sh →
        e.key = entry.1.name ∧
        e.params = entry.1.levelParams ∧
        e.rules.length = entry.2.1.ctors.length ∧
        (∀ (k : Nat) (r : RecRule .anon) (ctR : ConstantVal .anon × Nat),
          e.rules[k]? = some r → entry.2.1.ctors[k]? = some ctR → r.ctor = ctR.1.name ∧ r.nfields = ctR.2) ∧
        sh.rules.length = entry.2.2.length ∧
        sh.rules.length = (e.rules.map (·.rhs)).length ∧
        letFree entry.1.type = true ∧
        entry.1.type.hasFvar = false ∧
        entry.1.type.allLevelParamsDefined entry.1.levelParams = true ∧
        ((entry.1.type.resetMeta = e.type.resetMeta ∧
          HasLeanBinders ({ sh with lets := false }.typePos entry.1.type) .plain entry.1.type ∧
          ∀ (k : Nat) (r : Nat × Nat) (gr dr : Expr .anon),
            sh.rules[k]? = some r → entry.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            ∃ nIh, sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧ gr.hasFvar = false ∧
              gr.allLevelParamsDefined entry.1.levelParams = true ∧
              gr.resetMeta = dr.resetMeta ∧
              HasLeanBinders (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr ∧
              let ct := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel entry.1.type)
                ({ sh with lets := false }.typePos entry.1.type) .plain entry.1.type
              let cr := zeroDepthsAtFuel.zeroDepthsBindersFuel (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∨
         (∃ (l : Bool) (outTy : Expr .anon) (outRhss : List (Expr .anon)) (ct : List (List Nat)),
          sh.rules.length = outRhss.length ∧
          WrapAtFuel.WrapBindersFuel cS₂.env.find? l (leanFuel entry.1.type)
            ({ sh with lets := l }.typePos entry.1.type) .plain entry.1.type e.type outTy ct ∧
          (∀ (k : Nat) (r : Nat × Nat) (gr dr outR : Expr .anon),
            sh.rules[k]? = some r → entry.2.2[k]? = some gr → (e.rules.map (·.rhs))[k]? = some dr →
            outRhss[k]? = some outR →
            ∃ (nIh : Nat) (cr : List (List Nat)),
              sh.slots[r.1]? = some (some nIh) ∧
              letFree gr = true ∧ gr.hasFvar = false ∧
              gr.allLevelParamsDefined entry.1.levelParams = true ∧
              WrapAtFuel.WrapBindersFuel cS₂.env.find? l (leanFuel gr)
                (sh.prefixPos ++ List.replicate r.2 .lean) (.spine nIh) gr dr outR cr ∧
              let rP := sh.nP + sh.slots.length
              cr.take rP = ct.take rP ∧ (cr.drop rP).flatten = ct.getD (sh.nP + r.1) []) ∧
          (entry.2.1.member = none → leadingPis entry.1.type = p.majorIdxAt j + 1) ∧
          (entry.2.1.member = none → sh.nP + sh.slots.length ≤ p.majorIdxAt j)))))
    (hout'Aux : ∀ (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon))),
      let p := (p₀.complete p₁).toBlockShape
      StoredRecsRun cS₂.env.find? p rd (Declared.block (m0 :: dataRest) es) out out' →
      (∀ (j : Nat) (e : Eliminator)
          (entry entry' : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        es[j]? = some e → out[j]? = some entry → out'[j]? = some entry' →
        (entry.2.1.member = none → entry'.1.type.constsResolve cS₂.env = true) ∧
        (∀ m, entry.2.1.member = some m →
          ∀ ct ∈ entry.2.1.ctors,
            Expr.recRulePlain entry'.1.type (p.majorIdxAt j) (p.rulePrefixAt j)
              entry.2.1.nPc ct.1.levelParams = true)) ∧
      (∀ o ∈ out', cS₂.env.find? o.1.name = none) ∧
      (∀ ms ∈ p.members,
        let env_recs := consBlockRecsT cS₂.env.find? (·.constsResolve cS₂.env) p 0 out' cS₂.env
        (∀ j, env_recs.find? (projFnName ms.cvT.name j) = none) ∧
        env_recs.find? (projTableName ms.cvT.name) = none)) :
    let p := (p₀.complete p₁).toBlockShape
    let env₁ := consBlockInds p₁ (blockRawRec p₀) cvTas 0 env
    let env_ctors := consBlockCtors p.nP ctorsAs env₁
    ∃ (out out' : List (ConstantVal .anon × TargetMajor .anon × List (Expr .anon)))
      (env₂ : Env .anon),
      checkBlockRec (oracleOps T) env_ctors (p₀.complete p₁) nested ctx.params
        st.ctorNfs.toList rd Ms (Declared.block (m0 :: dataRest) es) cvTas = .ok out ∧
      StoredRecsRun env_ctors.find? p rd (Declared.block (m0 :: dataRest) es) out out' ∧
      (∀ (j : Nat) (t : ConstantVal .anon × TargetMajor .anon × List (Expr .anon)),
        out'[j]? = some t →
        ∀ rl ∈ tgtStoredRules env_ctors.find? (·.constsResolve env_ctors) t.1
            (p.majorIdxAt j) (p.rulePrefixAt j) t.2.1 t.2.2,
          rl.fire ≠ .inert) ∧
      checkBlockTables (m := CheckM .anon) p
        (p.members.zip (ctorsAs.zip (sortsss.zip p.memberSorts)))
        (consBlockRecsT env_ctors.find? (·.constsResolve env_ctors) p 0 out' env_ctors) = .ok env₂ := by
  intro p env₁ env_ctors
  have hnc : ¬ View.HashedCollision { env := cS₂.E } [] calls := hgood.noCollision
  have hbound : Bounded calls := hgood.bounded
  have hpMembers : p.members = (m0 :: dataRest).map Member.shape := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hp₁Eq, _, _⟩ := hInd
    simpa [p, BlockParts.complete, hp₁Eq, BlockShape.withSorts] using hpMembers₀
  have hmemNdP : p.memberNames.Nodup := by
    obtain ⟨_, _, _, _, _, _, _, _, _, hp₁Eq, _, _⟩ := hInd
    simpa [p, BlockParts.complete, hp₁Eq, BlockShape.withSorts, BlockShape.memberNames] using hmemNd
  have hplen : ctx.params.length = p.nP := by
    unfold blockNestCtx at hctx
    obtain ⟨cv0, _, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    obtain ⟨⟨pvs, rest⟩, hopU, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    have hop := Ix.Kernel.unwrapOr_ok hopU
    obtain ⟨hs, _, hctx⟩ := Ix.Kernel.exceptBind_ok hctx
    simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hctx
    obtain ⟨rfl, rfl⟩ := hctx
    exact (openPisAtFvars_stripPis_and_fvars_s4u _ hop).1
  have hcvLen : cvTas.length = p.members.length := by
    obtain ⟨ms0, rest, cvTa0, s0, cvs, hmemEq, _, hteles, _, hp₁Eq, hcvTasEq, _⟩ := hInd
    have hme : p.members = p₀.members := by simp [p, hp₁Eq, BlockShape.withSorts]
    rw [hme, hmemEq, hcvTasEq]; simp [hteles.1]
  -- 1. Slot headers & `tyAs` (ZERO `[cS₂.TableKeyed]`):
  obtain ⟨clean, originals, flat, own, family, count, np, bnl, off, hStart, xsRec, tyAs,
    hrcClean, hxsLen, htyAsLen, hslotGen, hslotHdr⟩ :=
    ordinaryStage4_slotHeader_scoped hS hbound hnc ht hκ_find husedRec hprjPerm hsubFam
      hownerRef hrecRef hownerEq hrecEq hrcRep hrecA hmutsA honlyI hrecRb hmutsRb hmemRb obsFam
      hstore hthm har hef hlf hgood hpRecsLen hesLen
      (fun j rcS el hrcS hel => by
        obtain ⟨r, tyId, hrs, _, _, hty, hlpsE, hlenE, hpermE, hnfvE, hreadId, hreadTy⟩ :=
          hslotData j rcS el hrcS hel
        exact ⟨r, tyId, hrs, hty, hlpsE, hlenE, hpermE, hnfvE, hreadId, hreadTy⟩)
  -- 2. Primary target order (`hown`):
  obtain ⟨_, _, _, hown⟩ :=
    ordinaryStage4_primary_target_order_final hS hbound hnc ht htwf hsubFam
      hownerRef hrecRef hownerEq hrecEq hrcRep hrecA hmutsA honlyI hrecRb hmutsRb hmemRb obsFam
      hpK hpMemLen hpMemAt hmemNdP hpRecsLen
      (fun j rcS hrcS => by
        have hjLt : j < rs.size := hpRecsLen ▸ (List.getElem?_eq_some_iff.mp hrcS).1
        have hjE : j < es.length := hesLen.symm ▸ hjLt
        obtain ⟨r, tyId, hrs, htgt, hmI, hty, hlpsE, hlenE, hpermE, _, hreadId, hreadTy⟩ :=
          hslotData j rcS (es[j]'hjE) hrcS (List.getElem?_eq_getElem hjE)
        exact ⟨r, tyId, hrs, htgt, hmI, hlpsE ▸ hlenE, hlpsE ▸ hpermE, hreadId, hty ▸ hlpsE ▸ hreadTy⟩)
  -- 3. `hnfs` & `classesNfs`:
  obtain ⟨_, hctFresh⟩ := blockCtorsRunJ_freshAt hCtors
  obtain ⟨_, Ms', hnfs0, _, _⟩ :=
    ordinaryStage4_hnfs_and_classesNfs_uncond hT hctx hctFresh hmemNdP hft hpos hseeds hcls hinertAux
  have hnfs : classesNfs (oracleOps T) cS₂.env p (cvTas.map (·.type)) st.ctorNfs.toList Ms = .ok Ms' := by
    rw [hcS₂Env]; exact hnfs0
  -- 4. `CtorNfOrigin` + `classesCtors` + `hminors`:
  obtain ⟨horig0, hctxFind, _⟩ :=
    checkBlockPositivityAt_origin_s4u hctx (fun cs hcs c hc => (hctFresh cs hcs c hc).1) hpos
  have horig : CtorNfOrigin env₁ ctx st := nestSeedsAt_origin_s4u hctxFind hseeds horig0
  obtain ⟨hndM, hcovM, hclsLt, hrecClsCov, hslotFields⟩ := hclassStage Ms' hnfs
  obtain ⟨ctors, hctors0, hminors⟩ :=
    ordinaryStage4_classesCtors_uncond hplen hcvLen hCtors horig hcls hnfs0 hndM hcovM
      (fun j M hM k cA hcA => by
        obtain ⟨e0, s, ihs, ksF, h1, h2, h3, h4, h5, h6⟩ := hslotFields j M hM k cA hcA
        refine ⟨e0, s, ihs, ksF, h1, h2, h3, h4, h5, fun fvs body0 hop => ?_⟩
        obtain ⟨hf1, hf2, hf3⟩ := h6 fvs body0 hop
        exact ⟨hf1, hf2, fun i t tele hk => by
          obtain ⟨teleB, leaf, I, us', ha, hb, hc, hd, he, hf, _⟩ := hf3 i t tele hk
          rw [hcS₂Env] at he
          exact ⟨teleB, leaf, I, us', ha, hb, hc, hd, he, hf⟩⟩)
  have hctors : classesCtors (oracleOps T) cS₂.env p (cvTas.map (·.type)) rd Ms' 0 Ms' = .ok ctors := by
    rw [hcS₂Env]; exact hctors0
  -- 5. `classFormerTys` & `prefixBinders`:
  obtain ⟨formerTysC, hformers0, _⟩ :=
    ordinaryStage4_classFormerTys_uncond hCtors hcls hnfs0
  have hformers : Ms'.mapM (classFormerTy (m := CheckM .anon) (mkFEnv cS₂.env) cvTas) = .ok formerTysC := by
    rw [hcS₂Env]; exact hformers0
  obtain ⟨pre, hpre, hpreLen, hpreBm, hpreDisp⟩ :=
    ordinaryStage4_prefixBinders_uncond hctx hInd hCtors horig hcls hnfs hformers hctors henvExt hcovM
  -- 6. `classRecTysOk` (ZERO `[cS₂.TableKeyed]`):
  have hrecTyPer := hrecTyStage Ms' ctors formerTysC pre tyAs hnfs hctors hformers hpre htyAsLen
  obtain ⟨gtys, hgtysLen, hrecTys⟩ :=
    ordinaryStage4_classRecTysOk_scoped hT hplen hInd hcls hnfs hformers henvExt htwf hall hlf hgood
      htyAsLen hrecClsLen (fun j rc tyA c hrc htyA hc => by
        obtain ⟨hfresh, hresB, hnproj⟩ := hrecFront rc (List.mem_of_getElem? hrc)
        have hrcPerm : rc.cvR.levelParams.Perm (List.range rc.cvR.levelParams.length) := by
          rw [hrecParams rc (List.mem_of_getElem? hrc)]
          exact recLps_perm_range_br (delta == 1) nl
        have hnd : LevelParam.nodup rc.cvR.levelParams = true :=
          levelParam_nodup_of_nodup (hrcPerm.nodup_iff.mpr List.nodup_range)
        obtain ⟨htgt, hrP, hmI, htyDef, htyLf, hgtyAll⟩ := hrecTyPer j rc tyA c hrc htyA hc
        exact ⟨hclsLt c (List.mem_of_getElem? hc), htgt, hrP, hmI, hfresh, hresB, hnproj,
          hnd, hrcPerm, htyDef, htyLf, hgtyAll⟩)
  -- 7. `classRecsRulesOk`:
  set g : ClassGen .anon := ⟨p.nP, ctx.params, Ms', formerTysC, rd.slots, ctors,
    structElimLevel p.elim p.large, pre⟩
  set cvGs := (p.recs.zip gtys).map fun (rc, gty) => { rc.cvR with type := gty }
  have hgtysLen' : gtys.length = p.recs.length := hgtysLen
  have hrecClsLen' : p.recs.length = rd.recCls.length := hrecClsLen
  have hcvGsLen : cvGs.length = rd.recCls.length := by
    simp [cvGs, hgtysLen', hrecClsLen']
  have hruleBody := hrecRuleStage Ms' ctors formerTysC pre gtys hnfs hctors hformers hpre hgtysLen
  obtain ⟨rhssList, hrhssLen, hrules⟩ :=
    ordinaryStage4_classRecsRulesOk_uncond hT hplen hcvLen hCtors horig hcls hnfs hctors
      hpreLen hpreBm hcvGsLen hclsLt
      (fun c x i t tele hc hx hkind => by
        have htLt : t < Ms'.length := by
          obtain ⟨hlenCt, hAtCt⟩ := classesCtors_run hctors
          obtain ⟨xs, hxsAt, hctOf⟩ := hAtCt c (Ms'[c]'hc) (List.getElem?_eq_getElem hc)
          have hxIn : x ∈ xs := by simpa [List.getD_eq_getElem?_getD, hxsAt] using hx
          obtain ⟨k, hkAt⟩ := List.getElem?_of_mem hxIn
          obtain ⟨hlenOf, hAtOf⟩ := classCtorsOf_run hctOf
          have hkLt : k < (Ms'[c]'hc).ctors.length := hlenOf ▸ (List.getElem?_eq_some_iff.mp hkAt).1
          obtain ⟨x', hx'At, ⟨run⟩⟩ := hAtOf k ((Ms'[c]'hc).ctors[k]'hkLt) (List.getElem?_eq_getElem hkLt)
          have hxEq : x = x' := Option.some.inj (hkAt.symm.trans hx'At)
          subst hxEq
          obtain ⟨e0, s, ihs, ksF, he0F, _, _, hslotAt, hslotUniq, hopenF⟩ :=
            hslotFields c (Ms'[c]'hc) (List.getElem?_eq_getElem hc) k
              ((Ms'[c]'hc).ctors[k]'hkLt) (List.getElem?_eq_getElem hkLt)
          have hMgetD : Ms'.getD (0 + c) default = Ms'[c]'hc := by simp [List.getD_eq_getElem?_getD, hc]
          have he0Eq : run.e0 = e0 := by
            have h1 := run.he0
            rw [run.hE, hMgetD] at h1
            exact Option.some.inj (h1.symm.trans he0F)
          have hihsEq : run.ihs = ihs :=
            (classMinorSlot_eq_at_s4u (by simpa using run.hslot) hslotUniq hslotAt).2
          have hopRun : openPisAtFvars ((Ms'[c]'hc).ctors[k]'hkLt).2 e0.ty (p.nP + p.k) =
              some (run.fvs, run.o) := he0Eq ▸ run.hopen
          obtain ⟨hfvsLen, hfieldsF, hrecF⟩ := hopenF run.fvs run.o hopRun
          obtain ⟨a, haFlt⟩ := classFieldsOf_recursive_ihs_s4u run.fvs 0 x.kinds run.hkinds i t tele hkind
          rw [Nat.zero_add, hihsEq] at haFlt
          have hiLt : i < run.fvs.length :=
            classFieldsOf_length_s4u run.fvs 0 x.kinds run.hkinds ▸ (List.getElem?_eq_some_iff.mp hkind).1
          have hiKs : i < ksF.length := hfvsLen ▸ hiLt
          rcases hfieldsF i (run.fvs[i]'hiLt) (ksF[i]'hiKs)
            (List.getElem?_eq_getElem hiLt) (List.getElem?_eq_getElem hiKs) with ⟨_, hnil, _⟩ | ⟨t', _, hflt', hkf⟩
          · rw [haFlt] at hnil; cases hnil
          · rw [haFlt] at hflt'
            simp only [List.cons.injEq, Prod.mk.injEq, and_true] at hflt'
            obtain ⟨_, rfl⟩ := hflt'
            obtain ⟨_, _, _, _, _, _, _, _, _, _, htLt'⟩ :=
              hrecF i t _ (by rw [List.getElem?_eq_getElem hiKs, hkf])
            exact htLt'
        exact classRecOf_isSome_of_mem_s4u hcvGsLen (hrecClsCov t htLt))
      hruleBody
  set out := (cvGs.zip (rd.recCls.zip rhssList)).map fun (cvG, c, gens) =>
    (cvG, g.cls.getD c default, gens)
  have houtLen : out.length = p.recs.length := by
    simp [out, cvGs, hgtysLen', hrecClsLen', hrhssLen]
  -- 8. `StoredRecsRun` (`out'`) & `tgtStoredRules_fire_ne_inert` on BOTH `out` and `out'`:
  obtain ⟨houtShape, hslotsStored⟩ := hstoredAndFire Ms' ctors formerTysC pre cvGs out hnfs hctors hrules houtLen
  have hesOutLen : es.length = out.length := by
    have : p.recs.length = rs.size := hpRecsLen
    omega
  have hrules0 : classRecsRulesOk (oracleOps T) .plain (mkFEnv env_ctors)
      (classFeR p Ms' cvGs rd.recCls (mkFEnv env_ctors)) g
      (classRecOf rd.recCls cvGs) (Level.zeronessOf g.elim) cvGs rd.recCls = .ok out := by
    have heq : cS₂.env = env_ctors := hcS₂Env
    rw [← heq]; exact hrules
  obtain ⟨out', hout'Len, hStored0, hout'Meta⟩ :=
    ordinaryStage4_storedRaw_scoped htrace hrecA hS hbound hroute hmembersA hownerEq hread
      hblockNd hpMembers₀ hInd hCtors hcls hnfs0 hctors0 rfl hrules0 hesOutLen
      (fun j e entry sh he hentry hsh => by
        have h := hslotsStored j e entry sh he hentry hsh
        rw [hcS₂Env] at h; exact h)
  have hStoredS₂ : StoredRecsRun cS₂.env.find? p rd (Declared.block (m0 :: dataRest) es) out out' := by
    rw [hcS₂Env]; exact hStored0
  obtain ⟨hout'RelAux, hout'Fresh, hout'AuxFresh⟩ := hout'Aux out out' hStoredS₂
  have hrecClsOutLen : rd.recCls.length = out.length := by omega
  obtain ⟨hfireOut, hfireOut'⟩ :=
    ordinaryStage4_fire_ne_inert_both_uncond hpreDisp hrecClsOutLen hout'Len houtShape
      (fun j e entry entry' he hentry hentry' => by
        obtain ⟨hM, hcv, hauxEq⟩ := hout'Meta j e entry entry' he hentry hentry'
        obtain ⟨hres', hplain'⟩ := hout'RelAux j e entry entry' he hentry hentry'
        exact ⟨hM, hcv, fun hnone => ⟨hres' hnone, hauxEq hnone⟩, hplain'⟩)
      hesOutLen
  -- 9. Complete `checkBlockRec = .ok out`:
  have hcheckRecS₂ :
      checkBlockRec (oracleOps T) cS₂.env (p₀.complete p₁) nested ctx.params
        st.ctorNfs.toList rd Ms (Declared.block (m0 :: dataRest) es) cvTas = .ok out :=
    checkBlockRec_of_scopedRecSlots_ref hT hread helim hpMembers (by omega) htyAsLen hlps hlarge
      helimParam hdelta hrecParams hunres hown hrecNamesNd hlargeRes
      hstore hthm har hrcClean hef hlf hgood
      (fun j rcS tyA hrcS htyA => by
        have hjLt : j < rs.size := hpRecsLen ▸ (List.getElem?_eq_some_iff.mp hrcS).1
        have hjXs : j < xsRec.length := hxsLen.symm ▸ hjLt
        have hjE : j < es.length := hesLen.symm ▸ hjLt
        obtain ⟨hfresh, hresB, hnproj⟩ := hrecFront rcS (List.mem_of_getElem? hrcS)
        obtain ⟨_, _, _, _, _, htyE, _, _, _, hnfvE, _, _⟩ :=
          hslotData j rcS (es[j]'hjE) hrcS (List.getElem?_eq_getElem hjE)
        obtain ⟨hnl, hlb, hdef, hcanAnn, hresA, hsortAll, hgetCi⟩ :=
          hslotHdr j (xsRec[j]'hjXs) rcS tyA (List.getElem?_eq_getElem hjXs) hrcS htyA
        exact ⟨xsRec[j]'hjXs, hnl, hfresh, hresB, hnproj, hlb, htyE ▸ hnfvE, hdef,
          hannRec _ _ hcanAnn, hresA, hsortAll,
          (hslotGen j (xsRec[j]'hjXs) (List.getElem?_eq_getElem hjXs)).toScopedRecSlotFacts,
          fun ptr x h m₁ m₂ ci nl' ty ni nmin rules owner csCi _ haddr hsubCi evCi hld hci _ =>
            hgetCi ptr x h m₁ ci nl' ty ni nmin rules owner csCi haddr hsubCi evCi hld hci⟩)
      hnfs hctors hminors.2 hformers hpre hrecTys hrules hfireOut
  -- 10. Complete Stage 5 `checkBlockTables = .ok env₂`:
  have heqEnv : cS₂.env = env_ctors := hcS₂Env
  obtain ⟨env₂, hTables⟩ :=
    ordinaryStage4_checkBlockTables_uncond hInd hCtors hshapeLps hmemNd
      (by dsimp only; intro o ho; have h := hout'Fresh o ho; rw [hcS₂Env] at h; exact h)
      (by dsimp only; intro ms hms; have h := hout'AuxFresh ms hms; rw [hcS₂Env] at h; exact h)
  refine ⟨out, out', env₂, ?_, hStored0, ?_, hTables⟩
  · rw [← heqEnv]; exact hcheckRecS₂
  · rw [← heqEnv]; exact hfireOut'

end IxVM_A.Ordinary

/-! ## Kernel Axiom Guards -/

#guard_kernel_axioms IxVM_A.Ordinary.rawConvExpr_projIn_prjUsed [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.tm_to_tableKeyed_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.projPermitted_of_tm_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.consume_wrapper_one_lean_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.projPerm_of_kexpr_struct_eq_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrap_rel_any_mode_spec_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.get_ci_rprj_canon_tmExact_raw [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.scopedRecSlot_header_closure_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_slotHeader_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.declaredBlock_reads_rec_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.nestSeedsAt_origin_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockPositivityAt_origin_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.primary_ctorNf_ds_eq_of_origin [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.checkBlockClassesAt_major_shapes [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnfs_primary_vacuous [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnfs_and_classesNfs_nonNested_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_hnfs_and_classesNfs_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.openPisAtFvars_isSome_of_stripPis_s4u [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.instPisWith_stripPis_s4u [propext, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetPiDomsWith_of_openPisAtFvars_s4u [propext]
#guard_kernel_axioms IxVM_A.Ordinary.classesNfs_instPisWith_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGen_major_isSome_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGen_minorTy_isSome_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_prefixBinders_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.targetK53_of_datum_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classesCtors_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRecTy_isSome_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapRelLean_of_posOf_perm_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapRelLean_of_scopedCanonical_tyBranch_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classRecTysOk_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.classGenRule_isSome_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_classRecsRulesOk_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_fire_ne_inert_both_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.wrapBindersFuel_of_resetMeta_s4u [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_storedRaw_scoped [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.ordinaryStage4_checkBlockTables_uncond [propext, Classical.choice, Quot.sound]
#guard_kernel_axioms IxVM_A.Ordinary.stage4_unconditional [propext, Classical.choice, Quot.sound]
