import IxVM_A_Refinement.Endpoint.ComposedResidual
import IxVM_A_Refinement.Ordinary.OrdinaryComposed
import IxVM_A_Refinement.Ordinary.OrdinaryBindingDischarge
import IxVM_A_Refinement.Core.AllSteps
import IxVM_A_Refinement.Core.Open
import IxVM_A_Refinement.Core.Det
import IxVM_A_Refinement.Decl.NativeCommon
import IxVM_A_Refinement.Claim.TopDefn
import IxVM_A_Refinement.Claim.TopProj
import IxVM_A_Refinement.Binding.BlockSafety
import IxVM_A_Refinement.Binding.WalkedRefs
import IxVM_A_Refinement.StatementRel.LoadedReadsTrace
import IxVM_A_Refinement.StatementRel.LoadedReadsCanonChecked
import IxVM_A.Obs.KernelEval
import IxVM_A.Obs.KernelCheck
import IxVM_A.Obs.KernelClaim
import Ix.DynamicLink.Soundness
import IxCK.Kernel.Audit.Axioms
import IxCK.Kernel.Model.Rules.Sound
import IxCK.Kernel.Model.Capstone

/-! # Soundness of native IxVM `Claim.eval` (`KernelEval`)

This module proves companion soundness theorems for native IxVM evaluation claims
(`Claim.eval`, wire tag `0xE3`, validator `3`, `axioms = none`, `asm = none`),
alongside the frozen `IxVM.Consistency.CircuitComposed` statement (leaving
`CircuitComposed`, `InScopeTyping`, `ConsistencyAudit.lean`, and `ClosureAudit.lean`
completely untouched):

1. **`eval_nf_sound` & `eval_nf_spine_sound`**: mutual strong induction on the
   observed call trace proving that `KernelEval::eval_nf` and
   `KernelEval::eval_nf_spine` preserve `Tm` representation and produce a kernel
   `Ix.Kernel.Rules.DefEq` derivation (including transport across strict structural
   semantic equality `ExprSemEqStrict`, so `KernelCheck::kexpr_struct_eq = 1`
   transfers `DefEq` directly without general transitivity).
2. **`eval_body_sound`, `eval_output_sound`, `run_eval_sound`**: soundness of
   `KernelEval::eval_body`, `KernelEval::eval_output`, and `KernelEval::run_eval`
   under validator `3` (`RCLimRep t bAddr (some 80)` and `asm = none`).
3. **`verify_claim_eval_sound` & `circuitComposed_eval_sound`**: source-level and
   circuit-level companion theorems composing an accepted `Claim.binding` run and
   an accepted `Claim.eval` run sharing the role-table address `a`.

Zero `sorry`, zero `admit`, zero custom axioms, zero `native_decide`/`bv_decide`,
standard Lean axioms `[propext, Classical.choice, Quot.sound]` only. -/

set_option maxHeartbeats 8000000
set_option maxRecDepth 100000

universe u

namespace IxVM.Refinement.Endpoint

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Aiur.Library
open IxVM_A (F)
open IxVM.Consistency
open IxVM.Refinement.Core
open IxVM.Refinement.Decl
open Ix.Kernel.Rules (Red DefEq Infer)

/-! ## Section 1: Term closing and strict structural semantic equality -/

/-- Closing one opened free variable `d` back into local bound variable `k` on `Tm`
(the exact inverse of `Tm.open`). -/
theorem tm_close {κ : _root_.Address → KKey} {d : Nat} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {T : KExpr} (hT : Γ' d = T) (hΓ : ∀ j, j < d → Γ' j = Γ j) {k : Nat} {E : KExpr}
    {p : SourceValue F} (rep : Tm κ (d + 1) Γ' h k E p) :
    ∃ E', Tm κ d Γ h (k + 1) E' p ∧ E'.instantiate1 (.fvar d T) k = E := by
  induction rep with
  | @bvarLocal k₁ addr i cell hs hi =>
    refine ⟨.bvar (ZMod.val i), .bvarLocal cell hs (by omega), ?_⟩
    simp only [Ix.Kernel.Expr.instantiate1]
    rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  | @bvarFree k₁ addr i cell hs hk hd =>
    by_cases heq : ZMod.val i = k₁
    · refine ⟨.bvar k₁, ?_, ?_⟩
      · have hloc := Tm.bvarLocal (κ := κ) (d := d) (Γ := Γ) (k := k₁ + 1) cell hs (by omega)
        rw [heq] at hloc
        exact hloc
      · simp only [Ix.Kernel.Expr.instantiate1, ↓reduceIte]
        have hfv : fvIdx (d + 1) k₁ (ZMod.val i) = d := by unfold fvIdx; omega
        rw [hfv, hT]
    · have hk1 : k₁ + 1 ≤ ZMod.val i := by omega
      have hd1 : ZMod.val i - (k₁ + 1) < d := by omega
      have hfv : fvIdx d (k₁ + 1) (ZMod.val i) = fvIdx (d + 1) k₁ (ZMod.val i) := by
        unfold fvIdx; omega
      refine ⟨.fvar (fvIdx d (k₁ + 1) (ZMod.val i)) (Γ (fvIdx d (k₁ + 1) (ZMod.val i))),
        .bvarFree cell hs hk1 hd1, ?_⟩
      simp only [Ix.Kernel.Expr.instantiate1]
      rw [hfv, hΓ _ (by unfold fvIdx; omega)]
  | sort cell rl hu =>
    exact ⟨_, .sort cell rl hu, rfl⟩
  | const cell ra rls hus =>
    exact ⟨_, .const cell ra rls hus, rfl⟩
  | app cell _ _ ihf iha =>
    obtain ⟨Ef', hf', hfe⟩ := ihf
    obtain ⟨Ea', ha', hae⟩ := iha
    exact ⟨.app Ef' Ea', .app cell hf' ha', by simp [Ix.Kernel.Expr.instantiate1, hfe, hae]⟩
  | lam cell _ _ rl iht ihb =>
    obtain ⟨T', ht', hte⟩ := iht
    obtain ⟨B', hb', hbe⟩ := ihb
    exact ⟨.lam T' B' (bmeta _), .lam cell ht' hb' rl,
      by simp [Ix.Kernel.Expr.instantiate1, hte, hbe]⟩
  | forallE cell _ _ rl iht ihb =>
    obtain ⟨T', ht', hte⟩ := iht
    obtain ⟨B', hb', hbe⟩ := ihb
    exact ⟨.forallE T' B' (bmeta _), .forallE cell ht' hb' rl,
      by simp [Ix.Kernel.Expr.instantiate1, hte, hbe]⟩
  | @letE k₁ addr tp vp bp T₀ V B cell _ _ _ iht ihv ihb =>
    obtain ⟨T', ht', _⟩ := iht
    obtain ⟨V', hv', hve⟩ := ihv
    obtain ⟨B', hb', hbe⟩ := ihb
    refine ⟨instShift V' 0 B', .letE cell ht' hv' hb', ?_⟩
    have hcomm := Ix.Kernel.Expr.instantiate1Lift_instantiate1 (a := V')
      (s := (.fvar d T : KExpr)) (by simp [Ix.Kernel.Expr.looseBVarsBounded]) B' 0 k₁
    simp only [Nat.zero_add] at hcomm
    rw [show (instShift V' 0 B').instantiate1 (.fvar d T) k₁ =
        (B'.instantiate1Lift V' 0).instantiate1 (.fvar d T) k₁ from rfl, hcomm,
      Nat.add_comm 1 k₁, hve, hbe]
  | litNat cell rl hc =>
    exact ⟨_, .litNat cell rl hc, rfl⟩
  | litStr cell rb hs =>
    exact ⟨_, .litStr cell rb hs, rfl⟩
  | proj cell ra _ ihe =>
    obtain ⟨E', he', hee⟩ := ihe
    exact ⟨.proj _ _ E', .proj cell ra he', by simp [Ix.Kernel.Expr.instantiate1, hee]⟩

/-- Closing at local depth `0` for a binder body (`tm_close` specialized to `k = 0`). -/
theorem tm_close_body {κ : _root_.Address → KKey} {d : Nat} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {T : KExpr} (hT : Γ' d = T) (hΓ : ∀ j, j < d → Γ' j = Γ j) {E : KExpr}
    {p : SourceValue F} (rep : Tm κ (d + 1) Γ' h 0 E p) :
    ∃ E', Tm κ d Γ h 1 E' p ∧ E'.instantiate1 (.fvar d T) = E :=
  tm_close hT hΓ rep

/-- Congruence of `TypesRep` along ghost contexts agreeing below `d`. -/
theorem typesRep_congr_ghost {κ : _root_.Address → KKey} {Γ Γ' : Nat → KExpr} {h : Heap F}
    {d : Nat} {p : SourceValue F} (rep : TypesRep κ Γ h d p)
    (hΓ : ∀ j, j < d → Γ j = Γ' j) : TypesRep κ Γ' h d p := by
  induction rep with
  | nil cell => exact .nil cell
  | @cons d' addr tp rest cell hT _ ih =>
    have hTd' : Tm κ d' Γ' h 0 (Γ' d') tp := by
      rw [← hΓ d' (Nat.lt_succ_self d')]
      exact hT.congr_ghost (fun j hj => (hΓ j (Nat.lt_succ_of_lt hj)).symm)
    exact .cons cell hTd' (ih (fun j hj => hΓ j (Nat.lt_succ_of_lt hj)))

/-- Every `Tm` representation at opening depth `0` has `hasFvar = false`. -/
private theorem exprHasFvar_liftLooseBVars {e : KExpr} (h : e.hasFvar = false) :
    ∀ n c, (e.liftLooseBVars n c).hasFvar = false := by
  induction e with
  | bvar i => intro n c; simp only [Ix.Kernel.Expr.liftLooseBVars]; split <;> rfl
  | fvar _ _ => simp [Ix.Kernel.Expr.hasFvar] at h
  | sort _ | const _ _ | lit _ => intro _ _; rfl
  | app _ _ ihf iha =>
    intro n c
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.hasFvar, ihf h.1 n c, iha h.2 n c]
  | lam _ _ _ iht ihb =>
    intro n c
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.hasFvar, iht h.1 n c, ihb h.2 n (c + 1)]
  | forallE _ _ _ iht ihb =>
    intro n c
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.hasFvar, iht h.1 n c, ihb h.2 n (c + 1)]
  | letE _ _ _ _ iht ihv ihb =>
    intro n c
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.hasFvar,
      iht h.1.1 n c, ihv h.1.2 n c, ihb h.2 n (c + 1)]
  | proj _ _ _ ihe =>
    intro n c
    simp [Ix.Kernel.Expr.liftLooseBVars, Ix.Kernel.Expr.hasFvar, ihe h n c]

private theorem exprHasFvar_instantiate1Lift {v : KExpr} (hv : v.hasFvar = false)
    {e : KExpr} (he : e.hasFvar = false) :
    ∀ j, (e.instantiate1Lift v j).hasFvar = false := by
  induction e with
  | bvar i =>
    intro j
    simp only [Ix.Kernel.Expr.instantiate1Lift]
    split
    · exact exprHasFvar_liftLooseBVars hv j 0
    · split <;> rfl
  | fvar _ _ => simp [Ix.Kernel.Expr.hasFvar] at he
  | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ ihf iha =>
    intro j
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at he
    simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.hasFvar, ihf he.1 j, iha he.2 j]
  | lam _ _ _ iht ihb =>
    intro j
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at he
    simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.hasFvar, iht he.1 j, ihb he.2 (j + 1)]
  | forallE _ _ _ iht ihb =>
    intro j
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at he
    simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.hasFvar, iht he.1 j, ihb he.2 (j + 1)]
  | letE _ _ _ _ iht ihv ihb =>
    intro j
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at he
    simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.hasFvar,
      iht he.1.1 j, ihv he.1.2 j, ihb he.2 (j + 1)]
  | proj _ _ _ ihe =>
    intro j
    simp [Ix.Kernel.Expr.instantiate1Lift, Ix.Kernel.Expr.hasFvar, ihe he j]

/-- Expressions containing no `.letE` nodes (true of every `Tm`-represented kernel term). -/
def ExprNoLet : KExpr → Prop
  | .bvar _ => True
  | .fvar _ _ => True
  | .sort _ => True
  | .const _ _ => True
  | .lit _ => True
  | .app f a => ExprNoLet f ∧ ExprNoLet a
  | .lam t b _ => ExprNoLet t ∧ ExprNoLet b
  | .forallE t b _ => ExprNoLet t ∧ ExprNoLet b
  | .letE _ _ _ _ => False
  | .proj _ _ e => ExprNoLet e

theorem exprNoLet_liftLooseBVars {e : KExpr} (h : ExprNoLet e) :
    ∀ n c, ExprNoLet (e.liftLooseBVars n c) := by
  induction e with
  | bvar i => intro n c; simp only [Ix.Kernel.Expr.liftLooseBVars]; split <;> trivial
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _ _; trivial
  | app _ _ ihf iha => intro n c; exact ⟨ihf h.1 n c, iha h.2 n c⟩
  | lam _ _ _ iht ihb => intro n c; exact ⟨iht h.1 n c, ihb h.2 n (c + 1)⟩
  | forallE _ _ _ iht ihb => intro n c; exact ⟨iht h.1 n c, ihb h.2 n (c + 1)⟩
  | letE _ _ _ _ => cases h
  | proj _ _ _ ihe => intro n c; exact ihe h n c

theorem exprNoLet_instantiate1Lift {v : KExpr} (hv : ExprNoLet v) {e : KExpr} (he : ExprNoLet e) :
    ∀ j, ExprNoLet (e.instantiate1Lift v j) := by
  induction e with
  | bvar i =>
    intro j
    simp only [Ix.Kernel.Expr.instantiate1Lift]
    split
    · exact exprNoLet_liftLooseBVars hv j 0
    · split <;> trivial
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _; trivial
  | app _ _ ihf iha => intro j; exact ⟨ihf he.1 j, iha he.2 j⟩
  | lam _ _ _ iht ihb => intro j; exact ⟨iht he.1 j, ihb he.2 (j + 1)⟩
  | forallE _ _ _ iht ihb => intro j; exact ⟨iht he.1 j, ihb he.2 (j + 1)⟩
  | letE _ _ _ _ => cases he
  | proj _ _ _ ihe => intro j; exact ihe he j

/-- Every `Tm`-represented expression is `let`-free (`Tm.letE` represents the ζ-reduct
`instShift V 0 B`). -/
theorem tm_noLet {κ : _root_.Address → KKey} {d : Nat} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F} (rep : Tm κ d Γ h k E p) :
    ExprNoLet E := by
  induction rep with
  | bvarLocal _ _ _ | bvarFree _ _ _ _ | sort _ _ _ | const _ _ _ _
  | litNat _ _ _ | litStr _ _ _ => trivial
  | app _ _ _ ihf iha => exact ⟨ihf, iha⟩
  | lam _ _ _ _ iht ihb => exact ⟨iht, ihb⟩
  | forallE _ _ _ _ iht ihb => exact ⟨iht, ihb⟩
  | letE _ _ _ _ _ ihv ihb => exact exprNoLet_instantiate1Lift ihv ihb 0
  | proj _ _ _ ihe => exact ihe

/-- Strict structural semantic equality on `let`-free kernel expressions: like `ExprSemEq`,
except `fvar` types agree identically and `.letE` is absent. Coincides with `ExprSemEq` on
closed `let`-free terms (at depth `0`), and implies `DefEq` directly. -/
inductive ExprSemEqStrict : KExpr → KExpr → Prop
  | bvar (i : Nat) : ExprSemEqStrict (.bvar i) (.bvar i)
  | fvar (i : Nat) (t : KExpr) : ExprSemEqStrict (.fvar i t) (.fvar i t)
  | sort {u u' : KLevel} : LvEq u u' → ExprSemEqStrict (.sort u) (.sort u')
  | const {n : KKey} {us us' : List KLevel} :
      LvEqList us us' → ExprSemEqStrict (.const n us) (.const n us')
  | lit (l : Ix.Kernel.Literal) : ExprSemEqStrict (.lit l) (.lit l)
  | app {f a f' a' : KExpr} :
      ExprSemEqStrict f f' → ExprSemEqStrict a a' → ExprSemEqStrict (.app f a) (.app f' a')
  | lam {t b t' b' : KExpr} {m m' : Ix.Kernel.BinderMeta} :
      m.pw = m'.pw → ExprSemEqStrict t t' → ExprSemEqStrict b b' →
      ExprSemEqStrict (.lam t b m) (.lam t' b' m')
  | forallE {t b t' b' : KExpr} {m m' : Ix.Kernel.BinderMeta} :
      m.pw = m'.pw → ExprSemEqStrict t t' → ExprSemEqStrict b b' →
      ExprSemEqStrict (.forallE t b m) (.forallE t' b' m')
  | proj {s : KKey} {i : Nat} {e e' : KExpr} :
      ExprSemEqStrict e e' → ExprSemEqStrict (.proj s i e) (.proj s i e')

theorem ExprSemEqStrict.refl {e : KExpr} (hnl : ExprNoLet e) : ExprSemEqStrict e e := by
  induction e with
  | bvar i => exact .bvar i
  | fvar i t => exact .fvar i t
  | sort u => exact .sort (LvEq.refl u)
  | const _ us => exact .const (LvEqList.refl us)
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app (ihf hnl.1) (iha hnl.2)
  | lam _ _ _ iht ihb => exact .lam rfl (iht hnl.1) (ihb hnl.2)
  | forallE _ _ _ iht ihb => exact .forallE rfl (iht hnl.1) (ihb hnl.2)
  | letE _ _ _ _ => cases hnl
  | proj _ _ _ ihe => exact .proj (ihe hnl)

/-- On closed (`hasFvar = false`) and `let`-free expressions, `ExprSemEq` implies
`ExprSemEqStrict`. -/
theorem exprSemEqStrict_of_closed {e₁ e₂ : KExpr} (hfv : e₁.hasFvar = false)
    (hnl : ExprNoLet e₁) (h : ExprSemEq e₁ e₂) : ExprSemEqStrict e₁ e₂ := by
  induction h with
  | bvar i => exact .bvar i
  | fvar _ _ => simp [Ix.Kernel.Expr.hasFvar] at hfv
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | lit l => exact .lit l
  | app _ _ ihf iha =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .app (ihf hfv.1 hnl.1) (iha hfv.2 hnl.2)
  | lam hpw _ _ iht ihb =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .lam hpw (iht hfv.1 hnl.1) (ihb hfv.2 hnl.2)
  | forallE hpw _ _ iht ihb =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .forallE hpw (iht hfv.1 hnl.1) (ihb hfv.2 hnl.2)
  | letE _ _ _ _ _ _ => cases hnl
  | proj _ ihe => exact .proj (ihe hfv hnl)

/-- Substituting the same free variable into `ExprSemEqStrict`-related bodies preserves
`ExprSemEqStrict`. -/
theorem ExprSemEqStrict.instantiate1_fvar {e₁ e₂ : KExpr} (h : ExprSemEqStrict e₁ e₂)
    (idx : Nat) (ty : KExpr) :
    ∀ k, ExprSemEqStrict (e₁.instantiate1 (.fvar idx ty) k) (e₂.instantiate1 (.fvar idx ty) k) := by
  induction h with
  | bvar i =>
    intro k
    simp only [Ix.Kernel.Expr.instantiate1]
    split
    · exact .fvar idx ty
    · split <;> exact .bvar _
  | fvar i t => intro _; exact .fvar i t
  | sort hu => intro _; exact .sort hu
  | const hus => intro _; exact .const hus
  | lit l => intro _; exact .lit l
  | app _ _ ihf iha => intro k; exact .app (ihf k) (iha k)
  | lam hpw _ _ iht ihb => intro k; exact .lam hpw (iht k) (ihb (k + 1))
  | forallE hpw _ _ iht ihb => intro k; exact .forallE hpw (iht k) (ihb (k + 1))
  | proj _ ihe => intro k; exact .proj (ihe k)

/-- Spine size that counts `bvar` and `fvar` as `0`, so instantiating a `bvar` with an
`fvar` leaves the measure strictly unchanged. -/
def exprSpineSize : KExpr → Nat
  | .bvar _ => 0
  | .fvar _ _ => 0
  | .sort _ => 0
  | .const _ _ => 0
  | .lit _ => 0
  | .app f a => 1 + exprSpineSize f + exprSpineSize a
  | .lam t b _ => 1 + exprSpineSize t + exprSpineSize b
  | .forallE t b _ => 1 + exprSpineSize t + exprSpineSize b
  | .letE t v b _ => 1 + exprSpineSize t + exprSpineSize v + exprSpineSize b
  | .proj _ _ e => 1 + exprSpineSize e

theorem exprSpineSize_instantiate1_fvar (e : KExpr) (idx : Nat) (ty : KExpr) :
    ∀ k, exprSpineSize (e.instantiate1 (.fvar idx ty) k) = exprSpineSize e := by
  induction e with
  | bvar i =>
    intro k
    simp only [Ix.Kernel.Expr.instantiate1]
    split
    · rfl
    · split <;> rfl
  | fvar _ _ | sort _ | const _ _ | lit _ => intro _; rfl
  | app _ _ ihf iha => intro k; simp [Ix.Kernel.Expr.instantiate1, exprSpineSize, ihf, iha]
  | lam _ _ _ iht ihb => intro k; simp [Ix.Kernel.Expr.instantiate1, exprSpineSize, iht, ihb]
  | forallE _ _ _ iht ihb => intro k; simp [Ix.Kernel.Expr.instantiate1, exprSpineSize, iht, ihb]
  | letE _ _ _ _ iht ihv ihb =>
    intro k; simp [Ix.Kernel.Expr.instantiate1, exprSpineSize, iht, ihv, ihb]
  | proj _ _ _ ihe => intro k; simp [Ix.Kernel.Expr.instantiate1, exprSpineSize, ihe]

private theorem defEq_of_exprSemEqStrict_aux (env : Ix.Kernel.Env .anon) :
    ∀ (n : Nat) (d : Nat) (e₁ e₂ : KExpr),
      exprSpineSize e₁ ≤ n → ExprSemEqStrict e₁ e₂ → DefEq env d e₁ e₂
  | n, d, e₁, e₂, hsz, h => by
    cases h with
    | bvar i => exact .refl
    | fvar i t => exact .fvar
    | sort hu => exact .sort hu
    | const hus => exact .const hus
    | lit l => exact .refl
    | app hf ha =>
      cases n with
      | zero => simp [exprSpineSize] at hsz
      | succ m =>
        simp only [exprSpineSize] at hsz
        exact .app
          (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) hf)
          (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) ha)
    | @lam t b t' b' m₁ m₂ hpw ht hb =>
      cases n with
      | zero => simp [exprSpineSize] at hsz
      | succ m =>
        simp only [exprSpineSize] at hsz
        refine .lam
          (defEq_of_exprSemEqStrict_aux env m d t t' (by omega) ht)
          (defEq_of_exprSemEqStrict_aux env m (d + 1) _ _ ?_ (hb.instantiate1_fvar d t' 0))
          hpw
        rw [exprSpineSize_instantiate1_fvar]
        omega
    | @forallE t b t' b' m₁ m₂ hpw ht hb =>
      cases n with
      | zero => simp [exprSpineSize] at hsz
      | succ m =>
        simp only [exprSpineSize] at hsz
        refine .forallE
          (defEq_of_exprSemEqStrict_aux env m d t t' (by omega) ht)
          (defEq_of_exprSemEqStrict_aux env m (d + 1) _ _ ?_ (hb.instantiate1_fvar d t' 0))
          hpw
        rw [exprSpineSize_instantiate1_fvar]
        omega
    | proj he =>
      cases n with
      | zero => simp [exprSpineSize] at hsz
      | succ m =>
        simp only [exprSpineSize] at hsz
        exact .proj (defEq_of_exprSemEqStrict_aux env m d _ _ (by omega) he)

/-- Strict structural semantic equality implies kernel definitional equality at any depth. -/
theorem defEq_of_exprSemEqStrict {env : Ix.Kernel.Env .anon} {d : Nat} {e₁ e₂ : KExpr}
    (h : ExprSemEqStrict e₁ e₂) : DefEq env d e₁ e₂ :=
  defEq_of_exprSemEqStrict_aux env (exprSpineSize e₁) d e₁ e₂ (Nat.le_refl _) h

/-- Every depth-`0` `Tm` term has `hasFvar = false`. -/
theorem tm_depth_zero_hasFvar {κ : _root_.Address → KKey} {Γ : Nat → KExpr} {h : Heap F}
    {k : Nat} {E : KExpr} {p : SourceValue F} (rep : Tm κ 0 Γ h k E p) :
    E.hasFvar = false := by
  induction rep with
  | bvarLocal _ _ _ | sort _ _ _ | const _ _ _ _ | litNat _ _ _ | litStr _ _ _ => rfl
  | bvarFree _ _ _ hd => omega
  | app _ _ _ ihf iha => simp [Ix.Kernel.Expr.hasFvar, ihf, iha]
  | lam _ _ _ _ iht ihb => simp [Ix.Kernel.Expr.hasFvar, iht, ihb]
  | forallE _ _ _ _ iht ihb => simp [Ix.Kernel.Expr.hasFvar, iht, ihb]
  | letE _ _ _ _ _ ihv ihb => exact exprHasFvar_instantiate1Lift ihv ihb 0
  | proj _ _ _ ihe => simp [Ix.Kernel.Expr.hasFvar, ihe]

/-! ## Section 2: `eval_nf_sound` and `eval_nf_spine_sound` -/

/-- Auxiliary mutual strong induction proving both `KernelEval::eval_nf` and
`KernelEval::eval_nf_spine` soundness simultaneously. -/
private theorem eval_nf_mutual (c : ScopedCtx) (hc : ScopedCoreFacts c) :
    ∀ (fname : String) (args : List (SourceValue F)) (h : Heap F) (r : SourceValue F)
      (h' : Heap F) (calls : List (Call F)),
      ObsFn Obs.W fname args h r h' calls →
      (fname = "KernelEval::eval_nf" ∨ fname = "KernelEval::eval_nf_spine") →
      ∀ (rc e types : SourceValue F), args = [rc, e, types] →
        CoreGood c calls → c.rc h rc →
        ∀ (d : Nat) (Γ : Nat → KExpr), c.types Γ h d types →
        ∀ (E : KExpr), c.tm d Γ h E e →
          Heap.Extends h h' ∧
          ∃ E', c.tm d Γ h' E' r ∧
            ∀ E₂, ExprSemEqStrict E' E₂ → DefEq c.env d E E₂ :=
  ObsFn.strong_induction (world := Obs.W)
    (fun fname args h r h' calls =>
      (fname = "KernelEval::eval_nf" ∨ fname = "KernelEval::eval_nf_spine") →
      ∀ (rc e types : SourceValue F), args = [rc, e, types] →
        CoreGood c calls → c.rc h rc →
        ∀ (d : Nat) (Γ : Nat → KExpr), c.types Γ h d types →
        ∀ (E : KExpr), c.tm d Γ h E e →
          Heap.Extends h h' ∧
          ∃ E', c.tm d Γ h' E' r ∧
            ∀ E₂, ExprSemEqStrict E' E₂ → DefEq c.env d E E₂)
    (fun fname args h r h' calls ev ih hfn rc e types hargs hgood hrc d Γ htypes E he => by
      subst hargs
      rcases hfn with rfl | rfl
      · -- Case 1: `KernelEval::eval_nf`
        cases Obs.«KernelEval::eval_nf».obs ev with
        | Lam v1 m2 cs12 x_t x_b x_bl v73 m74 cs84 v120 m130 cs138 m159
            ev_whnf ld_lam ev_t hr hh' hm159 ev_b hcalls =>
          have hsub_whnf : ∀ cl ∈ cs12, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_t : ∀ cl ∈ cs84, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_b : ∀ cl ∈ cs138, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hlen_t : cs84.length < calls.length := by
            rw [hcalls]; simp; omega
          have hlen_b : cs138.length < calls.length := by
            rw [hcalls]; simp; omega
          have hwhnf := Registry.induction c (scoped_steps c hc) (.whnf .whnf)
            [rc, e, types] h v1 m2 cs12 ev_whnf rc e types rfl (hgood.sub hsub_whnf) hrc d Γ
            htypes E he
          obtain ⟨W, hW, hred⟩ := hwhnf
          have ext1 : Heap.Extends h m2 := ev_whnf.heap_extends
          obtain ⟨T, B, ℓ, rfl, hT, hB, hL⟩ := Tm.lam_of_load hW ld_lam
          have hrc2 : c.rc m2 rc := hrc.mono ext1
          have htypes2 : c.types Γ m2 d types := ⟨htypes.1.mono ext1, htypes.2⟩
          obtain ⟨ext2, T', hT', hdefT⟩ :=
            ih "KernelEval::eval_nf" [rc, x_t, types] m2 v73 m74 cs84 hlen_t ev_t (Or.inl rfl)
              rc x_t types rfl (hgood.sub hsub_t) hrc2 d Γ htypes2 T hT
          have ext_cons : Heap.Extends m74 m159 := by
            rw [hm159]; exact Heap.Extends.snoc m74 _
          have ext123 : Heap.Extends h m159 := ext1.trans (ext2.trans ext_cons)
          have hT_sc : T.wscopedB d = true := Tm.wscopedB htypes.2 hT
          let Γ' := Ghost.extend Γ d T
          have hΓ'd : Γ' d = T := Ghost.extend_at Γ d T
          have hΓ'lt : ∀ j, j < d → Γ' j = Γ j := Ghost.extend_below Γ d T
          have hgs' : GhostScoped Γ' (d + 1) := htypes.2.extend hT_sc
          have hT_m159 : Tm c.κ d Γ' m159 0 (Γ' d) x_t := by
            rw [hΓ'd]
            exact (hT.mono (ext2.trans ext_cons)).congr_ghost (fun j hj => hΓ'lt j hj)
          have htypes_m159 : TypesRep c.κ Γ' m159 d types :=
            typesRep_congr_ghost (htypes2.1.mono (ext2.trans ext_cons)) (fun j hj => (hΓ'lt j hj).symm)
          have hcell_cons : m159[m74.length]? =
              some (.construct kexprListEnum "Cons" [x_t, types]) := by
            rw [hm159]
            simp [kexprListEnum, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>»]
          have htypes' : c.types Γ' m159 (d + 1)
              (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m74.length) :=
            ⟨TypesRep.cons hcell_cons hT_m159 htypes_m159, hgs'⟩
          have hB_open : c.tm (d + 1) Γ' m159 (B.instantiate1 (.fvar d T)) x_b :=
            (hB.mono (ext2.trans ext_cons)).open_body hΓ'd hΓ'lt
          obtain ⟨ext3, B'open, hB'open, hdefB⟩ :=
            ih "KernelEval::eval_nf"
              [rc, x_b, .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m74.length]
              m159 v120 m130 cs138 hlen_b ev_b (Or.inl rfl)
              rc x_b _ rfl (hgood.sub hsub_b) (hrc.mono ext123) (d + 1) Γ' htypes'
              (B.instantiate1 (.fvar d T)) hB_open
          obtain ⟨B', hB', hB'inst⟩ := tm_close_body hΓ'd hΓ'lt hB'open
          have ext_res : Heap.Extends m130 h' := by
            rw [hh']; exact Heap.Extends.snoc m130 _
          have ext_all : Heap.Extends h h' := ext123.trans (ext3.trans ext_res)
          have hcell_lam : h'[m130.length]? =
              some (.construct kexprEnum "Lam" [v73, v120, x_bl]) := by
            rw [hh']; simp [kexprEnum]
          refine ⟨ext_all, .lam T' B' (bmeta ℓ), ?_, ?_⟩
          · rw [hr]
            exact Tm.lam hcell_lam
              (hT'.mono (ext_cons.trans (ext3.trans ext_res)))
              (hB'.mono ext_res)
              (hL.mono (ext2.trans (ext_cons.trans (ext3.trans ext_res))))
          · intro E₂ hsem
            cases hsem with
            | @lam _ _ T₂ B₂ _ m₂ hpw hsemT hsemB =>
              have hDT : DefEq c.env d T T₂ := hdefT T₂ hsemT
              have hsemB_open : ExprSemEqStrict B'open (B₂.instantiate1 (.fvar d T)) := by
                rw [← hB'inst]
                exact hsemB.instantiate1_fvar d T 0
              have hDB : DefEq c.env (d + 1) (B.instantiate1 (.fvar d T))
                  (B₂.instantiate1 (.fvar d T)) := hdefB _ hsemB_open
              exact DefEq.redL hred (DefEq.symm (DefEq.lam hDT.symm hDB.symm hpw.symm))
        | Forall v1 m2 cs12 x_t x_b x_bl v217 m218 cs228 v264 m274 cs282 m303
            ev_whnf ld_all ev_t hr hh' hm303 ev_b hcalls =>
          have hsub_whnf : ∀ cl ∈ cs12, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_t : ∀ cl ∈ cs228, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_b : ∀ cl ∈ cs282, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hlen_t : cs228.length < calls.length := by
            rw [hcalls]; simp; omega
          have hlen_b : cs282.length < calls.length := by
            rw [hcalls]; simp; omega
          have hwhnf := Registry.induction c (scoped_steps c hc) (.whnf .whnf)
            [rc, e, types] h v1 m2 cs12 ev_whnf rc e types rfl (hgood.sub hsub_whnf) hrc d Γ
            htypes E he
          obtain ⟨W, hW, hred⟩ := hwhnf
          have ext1 : Heap.Extends h m2 := ev_whnf.heap_extends
          obtain ⟨T, B, ℓ, rfl, hT, hB, hL⟩ := Tm.forallE_of_load hW ld_all
          have hrc2 : c.rc m2 rc := hrc.mono ext1
          have htypes2 : c.types Γ m2 d types := ⟨htypes.1.mono ext1, htypes.2⟩
          obtain ⟨ext2, T', hT', hdefT⟩ :=
            ih "KernelEval::eval_nf" [rc, x_t, types] m2 v217 m218 cs228 hlen_t ev_t (Or.inl rfl)
              rc x_t types rfl (hgood.sub hsub_t) hrc2 d Γ htypes2 T hT
          have ext_cons : Heap.Extends m218 m303 := by
            rw [hm303]; exact Heap.Extends.snoc m218 _
          have ext123 : Heap.Extends h m303 := ext1.trans (ext2.trans ext_cons)
          have hT_sc : T.wscopedB d = true := Tm.wscopedB htypes.2 hT
          let Γ' := Ghost.extend Γ d T
          have hΓ'd : Γ' d = T := Ghost.extend_at Γ d T
          have hΓ'lt : ∀ j, j < d → Γ' j = Γ j := Ghost.extend_below Γ d T
          have hgs' : GhostScoped Γ' (d + 1) := htypes.2.extend hT_sc
          have hT_m303 : Tm c.κ d Γ' m303 0 (Γ' d) x_t := by
            rw [hΓ'd]
            exact (hT.mono (ext2.trans ext_cons)).congr_ghost (fun j hj => hΓ'lt j hj)
          have htypes_m303 : TypesRep c.κ Γ' m303 d types :=
            typesRep_congr_ghost (htypes2.1.mono (ext2.trans ext_cons)) (fun j hj => (hΓ'lt j hj).symm)
          have hcell_cons : m303[m218.length]? =
              some (.construct kexprListEnum "Cons" [x_t, types]) := by
            rw [hm303]
            simp [kexprListEnum, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>»]
          have htypes' : c.types Γ' m303 (d + 1)
              (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m218.length) :=
            ⟨TypesRep.cons hcell_cons hT_m303 htypes_m303, hgs'⟩
          have hB_open : c.tm (d + 1) Γ' m303 (B.instantiate1 (.fvar d T)) x_b :=
            (hB.mono (ext2.trans ext_cons)).open_body hΓ'd hΓ'lt
          obtain ⟨ext3, B'open, hB'open, hdefB⟩ :=
            ih "KernelEval::eval_nf"
              [rc, x_b, .ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m218.length]
              m303 v264 m274 cs282 hlen_b ev_b (Or.inl rfl)
              rc x_b _ rfl (hgood.sub hsub_b) (hrc.mono ext123) (d + 1) Γ' htypes'
              (B.instantiate1 (.fvar d T)) hB_open
          obtain ⟨B', hB', hB'inst⟩ := tm_close_body hΓ'd hΓ'lt hB'open
          have ext_res : Heap.Extends m274 h' := by
            rw [hh']; exact Heap.Extends.snoc m274 _
          have ext_all : Heap.Extends h h' := ext123.trans (ext3.trans ext_res)
          have hcell_all : h'[m274.length]? =
              some (.construct kexprEnum "Forall" [v217, v264, x_bl]) := by
            rw [hh']; simp [kexprEnum]
          refine ⟨ext_all, .forallE T' B' (bmeta ℓ), ?_, ?_⟩
          · rw [hr]
            exact Tm.forallE hcell_all
              (hT'.mono (ext_cons.trans (ext3.trans ext_res)))
              (hB'.mono ext_res)
              (hL.mono (ext2.trans (ext_cons.trans (ext3.trans ext_res))))
          · intro E₂ hsem
            cases hsem with
            | @forallE _ _ T₂ B₂ _ m₂ hpw hsemT hsemB =>
              have hDT : DefEq c.env d T T₂ := hdefT T₂ hsemT
              have hsemB_open : ExprSemEqStrict B'open (B₂.instantiate1 (.fvar d T)) := by
                rw [← hB'inst]
                exact hsemB.instantiate1_fvar d T 0
              have hDB : DefEq c.env (d + 1) (B.instantiate1 (.fvar d T))
                  (B₂.instantiate1 (.fvar d T)) := hdefB _ hsemB_open
              exact DefEq.redL hred (DefEq.symm (DefEq.forallE hDT.symm hDB.symm hpw.symm))
        | other v1 m2 cs12 v39 cs346 ev_whnf _ _ _ ev_sp hcalls =>
          have hsub_whnf : ∀ cl ∈ cs12, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_sp : ∀ cl ∈ cs346, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hlen_sp : cs346.length < calls.length := by
            rw [hcalls]; simp; omega
          have hwhnf := Registry.induction c (scoped_steps c hc) (.whnf .whnf)
            [rc, e, types] h v1 m2 cs12 ev_whnf rc e types rfl (hgood.sub hsub_whnf) hrc d Γ
            htypes E he
          obtain ⟨W, hW, hred⟩ := hwhnf
          have ext1 : Heap.Extends h m2 := ev_whnf.heap_extends
          obtain ⟨ext2, E', hE', hdefSp⟩ :=
            ih "KernelEval::eval_nf_spine" [rc, v1, types] m2 r h' cs346 hlen_sp ev_sp (Or.inr rfl)
              rc v1 types rfl (hgood.sub hsub_sp) (hrc.mono ext1) d Γ
              ⟨htypes.1.mono ext1, htypes.2⟩ W hW
          exact ⟨ext1.trans ext2, E', hE', fun E₂ hsem => DefEq.redL hred (hdefSp E₂ hsem)⟩
      · -- Case 2: `KernelEval::eval_nf_spine`
        cases Obs.«KernelEval::eval_nf_spine».obs ev with
        | App x_f x_a v38 v39 m41 cs49 m77 cs85 ld_app hr hh' ev_f ev_a hcalls =>
          have hsub_f : ∀ cl ∈ cs49, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hsub_a : ∀ cl ∈ cs85, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hlen_f : cs49.length < calls.length := by
            rw [hcalls]; simp
          have hlen_a : cs85.length < calls.length := by
            rw [hcalls]; simp; omega
          obtain ⟨Ef, Ea, rfl, hEf, hEa⟩ := Tm.app_of_load he ld_app
          obtain ⟨ext1, Ef', hEf', hdefF⟩ :=
            ih "KernelEval::eval_nf_spine" [rc, x_f, types] h v38 m41 cs49 hlen_f ev_f (Or.inr rfl)
              rc x_f types rfl (hgood.sub hsub_f) hrc d Γ htypes Ef hEf
          obtain ⟨ext2, Ea', hEa', hdefA⟩ :=
            ih "KernelEval::eval_nf" [rc, x_a, types] m41 v39 m77 cs85 hlen_a ev_a (Or.inl rfl)
              rc x_a types rfl (hgood.sub hsub_a) (hrc.mono ext1) d Γ
              ⟨htypes.1.mono ext1, htypes.2⟩ Ea (hEa.mono ext1)
          have ext3 : Heap.Extends m77 h' := by
            rw [hh']; exact Heap.Extends.snoc m77 _
          refine ⟨ext1.trans (ext2.trans ext3), .app Ef' Ea', ?_, ?_⟩
          · rw [hr, hh']
            exact Tm.store_app (hEf'.mono ext2) hEa'
          · intro E₂ hsem
            cases hsem with
            | app hsemF hsemA =>
              exact DefEq.app (hdefF _ hsemF) (hdefA _ hsemA)
        | Proj x_addr x_i x_e_120 v146 m162 cs170 ld_proj hr hh' ev_e hcalls =>
          have hsub_e : ∀ cl ∈ cs170, cl ∈ calls := by
            intro cl hcl; rw [hcalls]; simp [hcl]
          have hlen_e : cs170.length < calls.length := by
            rw [hcalls]; simp
          obtain ⟨a, i, E₀, rfl, rfl, ha, hE₀⟩ := Tm.proj_of_load he ld_proj
          have hres : Resolved (c.κ (ixAddr a)) := ⟨Tm.proj_key_ne he⟩
          have hperm : ProjPermitted c.κ (ixAddr a) := Tm.proj_permitted he ld_proj ha
          obtain ⟨ext1, E₀', hE₀', hdefE⟩ :=
            ih "KernelEval::eval_nf" [rc, x_e_120, types] h v146 m162 cs170 hlen_e ev_e (Or.inl rfl)
              rc x_e_120 types rfl (hgood.sub hsub_e) hrc d Γ htypes E₀ hE₀
          have ext2 : Heap.Extends m162 h' := by
            rw [hh']; exact Heap.Extends.snoc m162 _
          have hcell_proj : h'[m162.length]? =
              some (.construct kexprEnum "Proj" [x_addr, .field i, v146]) := by
            rw [hh']; simp [kexprEnum]
          refine ⟨ext1.trans ext2, .proj (c.κ (ixAddr a)) (ZMod.val i) E₀', ?_, ?_⟩
          · rw [hr]
            exact @Tm.proj c.κ d Γ h' 0 m162.length x_addr v146 a i E₀' hres hperm hcell_proj
              (Bytes.repAddressRef_heapMono₂ addrTy (ext1.trans ext2) ha) (hE₀'.mono ext2)
          · intro E₂ hsem
            cases hsem with
            | proj hsemE =>
              exact DefEq.proj (hdefE _ hsemE)
        | other v1 _ _ _ hr hh' _ =>
          subst hr hh'
          exact ⟨Heap.Extends.refl _, E, he, fun E₂ hsem => defEq_of_exprSemEqStrict hsem⟩)

/-- **Soundness of `KernelEval::eval_nf`**: if `eval_nf(rc, e, types)` returns `r` under a
valid scoped core context `c`, then `r` represents a kernel expression `E'` such that
`DefEq c.env d E E'`, and moreover `DefEq c.env d E E₂` for every `E₂` strictly
semantically structurally equal to `E'`. -/
theorem eval_nf_sound (c : ScopedCtx) (hc : ScopedCoreFacts c)
    {rc e types r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {d : Nat} {Γ : Nat → KExpr} {E : KExpr}
    (ev : ObsFn Obs.W "KernelEval::eval_nf" [rc, e, types] h r h' calls)
    (hgood : CoreGood c calls) (hrc : c.rc h rc)
    (htypes : c.types Γ h d types) (he : c.tm d Γ h E e) :
    Heap.Extends h h' ∧
    ∃ E', c.tm d Γ h' E' r ∧
      DefEq c.env d E E' ∧
      ∀ E₂, ExprSemEqStrict E' E₂ → DefEq c.env d E E₂ := by
  obtain ⟨ext, E', hE', hdefAll⟩ :=
    eval_nf_mutual c hc "KernelEval::eval_nf" [rc, e, types] h r h' calls ev (Or.inl rfl)
      rc e types rfl hgood hrc d Γ htypes E he
  exact ⟨ext, E', hE', hdefAll E' (ExprSemEqStrict.refl (tm_noLet hE')), hdefAll⟩

/-- **Soundness of `KernelEval::eval_nf_spine`**: if `eval_nf_spine(rc, e, types)` returns `r`
under a valid scoped core context `c`, then `r` represents a kernel expression `E'` such that
`DefEq c.env d E E'`, and moreover `DefEq c.env d E E₂` for every `E₂` strictly
semantically structurally equal to `E'`. -/
theorem eval_nf_spine_sound (c : ScopedCtx) (hc : ScopedCoreFacts c)
    {rc e types r : SourceValue F} {h h' : Heap F} {calls : List (Call F)}
    {d : Nat} {Γ : Nat → KExpr} {E : KExpr}
    (ev : ObsFn Obs.W "KernelEval::eval_nf_spine" [rc, e, types] h r h' calls)
    (hgood : CoreGood c calls) (hrc : c.rc h rc)
    (htypes : c.types Γ h d types) (he : c.tm d Γ h E e) :
    Heap.Extends h h' ∧
    ∃ E', c.tm d Γ h' E' r ∧
      DefEq c.env d E E' ∧
      ∀ E₂, ExprSemEqStrict E' E₂ → DefEq c.env d E E₂ := by
  obtain ⟨ext, E', hE', hdefAll⟩ :=
    eval_nf_mutual c hc "KernelEval::eval_nf_spine" [rc, e, types] h r h' calls ev (Or.inr rfl)
      rc e types rfl hgood hrc d Γ htypes E he
  exact ⟨ext, E', hE', hdefAll E' (ExprSemEqStrict.refl (tm_noLet hE')), hdefAll⟩

/-! ## Section 3: Semantic bridges (`GroundedEval` and `Ix.Kernel.Model`) -/

theorem ExprSemEqStrict.symm {e₁ e₂ : KExpr} (h : ExprSemEqStrict e₁ e₂) :
    ExprSemEqStrict e₂ e₁ := by
  induction h with
  | bvar i => exact .bvar i
  | fvar i t => exact .fvar i t
  | sort hu => exact .sort hu.symm
  | const hus => exact .const hus.symm
  | lit l => exact .lit l
  | app _ _ ihf iha => exact .app ihf iha
  | lam hpw _ _ iht ihb => exact .lam hpw.symm iht ihb
  | forallE hpw _ _ iht ihb => exact .forallE hpw.symm iht ihb
  | proj _ ihe => exact .proj ihe

theorem ExprSemEqStrict.trans {e₁ e₂ e₃ : KExpr}
    (h₁ : ExprSemEqStrict e₁ e₂) (h₂ : ExprSemEqStrict e₂ e₃) :
    ExprSemEqStrict e₁ e₃ := by
  induction h₁ generalizing e₃ with
  | bvar _ => exact h₂
  | fvar _ _ => exact h₂
  | sort hu => cases h₂ with | sort hv => exact .sort (hu.trans hv)
  | const hus => cases h₂ with | const hvs => exact .const (hus.trans hvs)
  | lit _ => exact h₂
  | app _ _ ihf iha => cases h₂ with | app hf ha => exact .app (ihf hf) (iha ha)
  | lam hpw _ _ iht ihb =>
    cases h₂ with | lam hpw' ht hb => exact .lam (hpw.trans hpw') (iht ht) (ihb hb)
  | forallE hpw _ _ iht ihb =>
    cases h₂ with | forallE hpw' ht hb => exact .forallE (hpw.trans hpw') (iht ht) (ihb hb)
  | proj _ ihe => cases h₂ with | proj he => exact .proj (ihe he)

/-- On closed `let`-free expressions, `Core.ExprLvEq` (produced by `Tm.det`) implies
`ExprSemEqStrict`. -/
theorem exprSemEqStrict_of_exprLvEq {e₁ e₂ : KExpr} (hfv : e₁.hasFvar = false)
    (hnl : ExprNoLet e₁) (h : Core.ExprLvEq e₁ e₂) : ExprSemEqStrict e₁ e₂ := by
  induction h with
  | bvar => exact .bvar _
  | fvar _ _ => simp [Ix.Kernel.Expr.hasFvar] at hfv
  | sort hu => exact .sort hu
  | const hus => exact .const hus
  | app _ _ ihf iha =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .app (ihf hfv.1 hnl.1) (iha hfv.2 hnl.2)
  | lam _ _ iht ihb =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .lam rfl (iht hfv.1 hnl.1) (ihb hfv.2 hnl.2)
  | forallE _ _ iht ihb =>
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at hfv
    exact .forallE rfl (iht hfv.1 hnl.1) (ihb hfv.2 hnl.2)
  | letE _ _ _ _ _ _ => cases hnl
  | lit => exact .lit _
  | proj _ ihe => exact .proj (ihe hfv hnl)

/-- No pinned basis constant is a definition or theorem, and any pinned basis axiom
(`Quot.sound`) has positional level parameters `List.range 1`. -/
theorem pinnedBasis_not_defn_thm {ci : Ix.Kernel.ConstantInfo .anon} (h : PinnedBasis ci) :
    (∀ cv v hn, ci ≠ .defnInfo cv v hn) ∧
    (∀ cv v, ci ≠ .thmInfo cv v) ∧
    (∀ cv, ci = .axiomInfo cv → cv.levelParams = List.range cv.levelParams.length) := by
  obtain ⟨kind, hmem⟩ := h
  cases kind <;>
    simp only [Ix.Kernel.BasisKind.declsA, List.mem_cons, List.not_mem_nil, or_false] at hmem
  · rcases hmem with rfl | rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.eqA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.eqReflA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.eqRecA at h; cases h)
  · rcases hmem with rfl | rfl | rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.natA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.natZeroA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.natSuccA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.natRecA at h; cases h)
  · rcases hmem with rfl | rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.punitA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.punitUnitA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.punitRecA at h; cases h)
  · rcases hmem with rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.emptyA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.emptyRecA at h; cases h)
  · rcases hmem with rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.falseA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.falseRecA at h; cases h)
  · rcases hmem with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.quotA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.quotMkA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.quotLiftA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩ <;>
        (unfold Ix.Kernel.quotIndA at h; cases h)
    · refine ⟨fun _ _ _ h => ?_, fun _ _ h => ?_, fun _ h => ?_⟩
      · unfold Ix.Kernel.quotSoundA at h; cases h
      · unfold Ix.Kernel.quotSoundA at h; cases h
      · unfold Ix.Kernel.quotSoundA at h; cases h; rfl

/-- Empty level-parameter instantiation is the identity on kernel expressions. -/
private theorem instantiateLevelParams_nil (e : KExpr) :
    e.instantiateLevelParams [] [] = e :=
  Decl.posOf_range 0 e

/-- **Monomorphic `Defn` → `GroundedEval`**: if `kIn` and `kOut` are monomorphic stored
definitions with strictly semantically equal types and `DefEq env 0 vIn vOut`, then
`DefEq env 0 (.const kIn []) (.const kOut [])` and `GroundedEval` hold. -/
theorem groundedEval_of_eval_defn {env : Ix.Kernel.Env .anon} {kIn kOut : KKey}
    {cvIn cvOut : Ix.Kernel.ConstantVal .anon} {vIn vOut : KExpr}
    {hintIn hintOut : Ix.Kernel.ReducibilityHint}
    (hfIn : env.find? kIn = some (.defnInfo cvIn vIn hintIn))
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hlpsIn : cvIn.levelParams = []) (hlpsOut : cvOut.levelParams = [])
    (hty : ExprSemEqStrict cvOut.type cvIn.type)
    (hdef : DefEq env 0 vIn vOut) :
    DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type := by
  have hunfIn : Ix.Kernel.unfoldDefinition env (.const kIn []) = some vIn := by
    simp [Ix.Kernel.unfoldDefinition, Ix.Kernel.Expr.getAppFn, Ix.Kernel.Expr.getAppArgs,
      Ix.Kernel.Expr.mkAppN, hfIn, hlpsIn, instantiateLevelParams_nil]
  have hunfOut : Ix.Kernel.unfoldDefinition env (.const kOut []) = some vOut := by
    simp [Ix.Kernel.unfoldDefinition, Ix.Kernel.Expr.getAppFn, Ix.Kernel.Expr.getAppArgs,
      Ix.Kernel.Expr.mkAppN, hfOut, hlpsOut, instantiateLevelParams_nil]
  have hdefC : DefEq env 0 (.const kIn []) (.const kOut []) :=
    DefEq.redL (Red.delta hunfIn) (DefEq.symm (DefEq.redL (Red.delta hunfOut) hdef.symm))
  have hinfIn : Infer env .full 0 (.const kIn []) cvIn.type := by
    have h := Infer.const (env := env) (g := .full) (d := 0) (us := []) hfIn rfl
      (by simp [Ix.Kernel.ConstantInfo.toConstantVal, hlpsIn])
    simpa [Ix.Kernel.ConstantInfo.toConstantVal, hlpsIn, instantiateLevelParams_nil] using h
  have hinfOut : Infer env .full 0 (.const kOut []) cvOut.type := by
    have h := Infer.const (env := env) (g := .full) (d := 0) (us := []) hfOut rfl
      (by simp [Ix.Kernel.ConstantInfo.toConstantVal, hlpsOut])
    simpa [Ix.Kernel.ConstantInfo.toConstantVal, hlpsOut, instantiateLevelParams_nil] using h
  refine ⟨hdefC, Ix.DynamicLink.groundedEval_of_closedDefEq
    rfl rfl rfl rfl rfl rfl rfl rfl
    hinfIn DefEq.refl hinfOut (defEq_of_exprSemEqStrict hty) hdefC⟩

/-- **Monomorphic `Thm` → `GroundedEval`**: if `kIn` is a monomorphic stored theorem (carrying
its check from `FoldStoreInv.thmTyped`) and `kOut` is a monomorphic stored definition with
strictly semantically equal type and `DefEq env 0 vIn vOut`, then
`DefEq env 0 (.const kIn []) (.const kOut [])` and `GroundedEval` hold. -/
theorem groundedEval_of_eval_thm {env : Ix.Kernel.Env .anon} {kIn kOut : KKey}
    {cvIn cvOut : Ix.Kernel.ConstantVal .anon} {vIn vOut : KExpr}
    {hintOut : Ix.Kernel.ReducibilityHint}
    (hfIn : env.find? kIn = some (.thmInfo cvIn vIn))
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hlpsIn : cvIn.levelParams = []) (hlpsOut : cvOut.levelParams = [])
    (hthm : vIn.hasFvar = false ∧ vIn.looseBVarsBounded 0 = true ∧
      ∃ vt s u, Infer env .full 0 vIn vt ∧ DefEq env 0 vt cvIn.type ∧
        Infer env .full 0 cvIn.type s ∧ Red env 0 s (.sort u) ∧
        ∀ φ, Ix.Kernel.Level.eval φ u = 0)
    (hty : ExprSemEqStrict cvOut.type cvIn.type)
    (hdef : DefEq env 0 vIn vOut) :
    DefEq env 0 (.const kIn []) (.const kOut []) ∧
    Ix.DynamicLink.GroundedEval env (.const kIn []) (.const kOut []) cvIn.type := by
  obtain ⟨hvf, hvb, vt, s, u, hinfV, hdeV, hinfT, hredT, hu0⟩ := hthm
  have hredIn : Red env 0 (.const kIn []) vIn := by
    have h := Red.deltaThm (env := env) (d := 0) (us := []) hfIn (by simp [hlpsIn])
      hvf hvb hinfV hdeV hinfT hredT hu0
    simpa [hlpsIn, instantiateLevelParams_nil] using h
  have hunfOut : Ix.Kernel.unfoldDefinition env (.const kOut []) = some vOut := by
    simp [Ix.Kernel.unfoldDefinition, Ix.Kernel.Expr.getAppFn, Ix.Kernel.Expr.getAppArgs,
      Ix.Kernel.Expr.mkAppN, hfOut, hlpsOut, instantiateLevelParams_nil]
  have hdefC : DefEq env 0 (.const kIn []) (.const kOut []) :=
    DefEq.redL hredIn (DefEq.symm (DefEq.redL (Red.delta hunfOut) hdef.symm))
  have hinfIn : Infer env .full 0 (.const kIn []) cvIn.type := by
    have h := Infer.const (env := env) (g := .full) (d := 0) (us := []) hfIn rfl
      (by simp [Ix.Kernel.ConstantInfo.toConstantVal, hlpsIn])
    simpa [Ix.Kernel.ConstantInfo.toConstantVal, hlpsIn, instantiateLevelParams_nil] using h
  have hinfOut : Infer env .full 0 (.const kOut []) cvOut.type := by
    have h := Infer.const (env := env) (g := .full) (d := 0) (us := []) hfOut rfl
      (by simp [Ix.Kernel.ConstantInfo.toConstantVal, hlpsOut])
    simpa [Ix.Kernel.ConstantInfo.toConstantVal, hlpsOut, instantiateLevelParams_nil] using h
  refine ⟨hdefC, Ix.DynamicLink.groundedEval_of_closedDefEq
    rfl rfl rfl rfl rfl rfl rfl rfl
    hinfIn DefEq.refl hinfOut (defEq_of_exprSemEqStrict hty) hdefC⟩

private theorem fvarLeaves_of_hasFvar_false :
    ∀ {e : KExpr}, e.hasFvar = false → e.fvarLeaves = [] := by
  intro e
  induction e with
  | bvar _ => intro _; simp [Ix.Kernel.Expr.fvarLeaves]
  | fvar _ _ _ => intro h; simp [Ix.Kernel.Expr.hasFvar] at h
  | sort _ => intro _; simp [Ix.Kernel.Expr.fvarLeaves]
  | const _ _ => intro _; simp [Ix.Kernel.Expr.fvarLeaves]
  | lit _ => intro _; simp [Ix.Kernel.Expr.fvarLeaves]
  | app f a ihf iha =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.fvarLeaves, ihf h.1, iha h.2]
  | lam t b _ iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.fvarLeaves, iht h.1, ihb h.2]
  | forallE t b _ iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.fvarLeaves, iht h.1, ihb h.2]
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp [Ix.Kernel.Expr.fvarLeaves, iht h.1.1, ihv h.1.2, ihb h.2]
  | proj _ _ e ihe =>
    intro h
    simp [Ix.Kernel.Expr.fvarLeaves, ihe h]

private theorem wscoped_zero_of_hasFvar_false :
    ∀ {e : KExpr}, e.hasFvar = false → Ix.Kernel.Expr.WScoped 0 e := by
  intro e
  induction e with
  | bvar _ => intro _; simp [Ix.Kernel.Expr.WScoped]
  | fvar _ _ _ => intro h; simp [Ix.Kernel.Expr.hasFvar] at h
  | sort _ => intro _; simp [Ix.Kernel.Expr.WScoped]
  | const _ _ => intro _; simp [Ix.Kernel.Expr.WScoped]
  | lit _ => intro _; simp [Ix.Kernel.Expr.WScoped]
  | app f a ihf iha =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Ix.Kernel.Expr.WScoped]
    exact ⟨ihf h.1, iha h.2⟩
  | lam t b _ iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Ix.Kernel.Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | forallE t b _ iht ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Ix.Kernel.Expr.WScoped]
    exact ⟨iht h.1, ihb h.2⟩
  | letE t v b _ iht ihv ihb =>
    intro h
    simp only [Ix.Kernel.Expr.hasFvar, Bool.or_eq_false_iff] at h
    simp only [Ix.Kernel.Expr.WScoped]
    exact ⟨iht h.1.1, ihv h.1.2, ihb h.2⟩
  | proj _ _ e ihe =>
    intro h
    simp only [Ix.Kernel.Expr.WScoped]
    exact ihe h

private theorem annotates_eraseMeta_eq {a b x : KExpr}
    (ha : Annotates a x) (hb : Annotates b x) : a.eraseMeta = b.eraseMeta := by
  induction ha generalizing b with
  | bvar => cases hb; rfl
  | fvar _ ih =>
    cases hb with
    | fvar h2 => simp [Ix.Kernel.Expr.eraseMeta, ih h2]
  | sort => cases hb; rfl
  | const => cases hb; rfl
  | lit => cases hb; rfl
  | app _ _ ihf iha =>
    cases hb with
    | app hf ha => simp [Ix.Kernel.Expr.eraseMeta, ihf hf, iha ha]
  | lam _ _ iht ihb =>
    cases hb with
    | lam ht hb' => simp [Ix.Kernel.Expr.eraseMeta, iht ht, ihb hb']
  | forallE _ _ iht ihb =>
    cases hb with
    | forallE ht hb' => simp [Ix.Kernel.Expr.eraseMeta, iht ht, ihb hb']
  | proj _ ih =>
    cases hb with
    | proj h2 => simp [Ix.Kernel.Expr.eraseMeta, ih h2]
  | letE _ ih =>
    cases hb with
    | letE h2 => exact ih h2

private theorem frame_zero_of_closed {e : KExpr}
    (hf : e.hasFvar = false) (hlb : e.looseBVarsBounded 0 = true) :
    Ix.Kernel.Model.Rules.Frame 0 e := by
  have hleaves : e.fvarLeaves = [] := fvarLeaves_of_hasFvar_false hf
  refine ⟨wscoped_zero_of_hasFvar_false hf, hlb, ?_⟩
  intro l hl; rw [hleaves] at hl; cases hl

private theorem ctxOk_zero_of_closed {W : Type u} [Ix.Kernel.SetTheory W]
    {env : Ix.Kernel.Env .anon} {m : Ix.Kernel.Model.EnvModel W env}
    {φ : Ix.Kernel.LevelParam → Nat} {e : KExpr} (hf : e.hasFvar = false) :
    Ix.Kernel.Model.CtxOk m φ 0 [] e :=
  ⟨rfl, fun _ hl => by rw [fvarLeaves_of_hasFvar_false hf] at hl; cases hl⟩

/-- **Semantic equality in `Ix.Kernel.Model W (claimedEnv env)` from `UniformEnvInv` + `DefEq`**:
for every set-theory universe `W`, `hinv.uniform W` and `hinv.clean.claimed : claimedEnv env = env`
construct a direct model of `claimedEnv env` (with zero `.model` companions) assigning the exact
same set to `kIn` and `kOut` at every level assignment `φ` (and when `kIn` is a definition, both
`vIn` and `vOut` denote that shared set in `claimedEnv env`). -/
theorem model_eval_eq_of_uniformInv {t : Ix.Kernel.RoleTable}
    {env : Ix.Kernel.Env .anon}
    (hinv : IxVM_A.Ordinary.UniformEnvInv.{u} t env)
    {kIn kOut : KKey}
    {cvIn cvOut : Ix.Kernel.ConstantVal .anon} {vIn vOut : KExpr}
    {hintOut : Ix.Kernel.ReducibilityHint}
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hty : ExprSemEqStrict cvOut.type cvIn.type)
    (hdef : DefEq env 0 vIn vOut) :
    ∀ (W : Type u) [Ix.Kernel.SetTheory W],
      ∃ M : Ix.Kernel.Model W (claimedEnv env),
        (∀ hintIn, env.find? kIn = some (.defnInfo cvIn vIn hintIn) →
          ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
            M.cval kIn φ = M.cval kOut φ ∧
            Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vIn (M.cval kIn φ) ∧
            Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vOut (M.cval kIn φ)) ∧
        (env.find? kIn = some (.thmInfo cvIn vIn) →
          ∀ φ : Ix.Kernel.LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) := by
  intro W _
  have hu := hinv.uniform W
  obtain ⟨⟨⟨mp⟩, -⟩, -⟩ := hu.strong
  rw [hinv.clean.claimed]
  let M : Ix.Kernel.Model W env := Ix.Kernel.Model.Model.ofEnvModelM mp
  have hM_cval : M.cval = Ix.Kernel.Model.cvalOf mp.base2.acval := rfl
  have hnameOut : cvOut.name = kOut := WhnfAux.name_of_find hfOut
  have hmemOut : Ix.Kernel.ConstantInfo.defnInfo cvOut vOut hintOut ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hfOut
  refine ⟨M, ?_, ?_⟩
  · -- `Defn` input
    intro hintIn hfIn φ ρ
    have hnameIn : cvIn.name = kIn := WhnfAux.name_of_find hfIn
    have hmemIn : Ix.Kernel.ConstantInfo.defnInfo cvIn vIn hintIn ∈ env.consts :=
      Ix.Kernel.Semantics.Env.find?_mem hfIn
    have hwfIn := mp.base2.wf _ hmemIn
    have hwfOut := mp.base2.wf _ hmemOut
    have hwfInV := hwfIn.2.2.2.2.1 cvIn vIn hintIn rfl
    have hwfOutV := hwfOut.2.2.2.2.1 cvOut vOut hintOut rfl
    have hfrIn : Ix.Kernel.Model.Rules.Frame 0 vIn := frame_zero_of_closed hwfInV.1 hwfInV.2.2.2
    have hfrOut : Ix.Kernel.Model.Rules.Frame 0 vOut := frame_zero_of_closed hwfOutV.1 hwfOutV.2.2.2
    have hdenIn := mp.defn_reads φ cvIn vIn ⟨hintIn, hmemIn⟩
    have hdenOut := mp.defn_reads φ cvOut vOut ⟨hintOut, hmemOut⟩
    have hgrIn : Ix.Kernel.Model.Rules.Graded W [] (mp.base2.acval cvIn.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvIn.name φ ρ', mp.acval_validV cvIn.name φ ρ'⟩
    have hgrOut : Ix.Kernel.Model.Rules.Graded W [] (mp.base2.acval cvOut.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvOut.name φ ρ', mp.acval_validV cvOut.name φ ρ'⟩
    have hsem := Ix.Kernel.Model.Rules.defeq_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hdef
      hfrIn hfrOut (ctxOk_zero_of_closed hwfInV.1) (ctxOk_zero_of_closed hwfOutV.1)
      hdenIn hdenOut hgrIn hgrOut (fun _ => Ix.Kernel.SetTheory.empty)
      (Ix.Kernel.Semantics.Sat_nil W _)
    have hcvalEq : M.cval kIn φ = M.cval kOut φ := by
      rw [hM_cval, ← hnameIn, ← hnameOut]
      show Ix.Kernel.Model.cvalOf mp.base2.acval cvIn.name φ =
        Ix.Kernel.Model.cvalOf mp.base2.acval cvOut.name φ
      simpa only [Ix.Kernel.Model.cvalOf] using hsem
    refine ⟨hcvalEq, ?_, ?_⟩
    · have h1 := M.defn_value cvIn vIn hintIn hmemIn φ ρ
      rwa [hnameIn] at h1
    · have h2 := M.defn_value cvOut vOut hintOut hmemOut φ ρ
      rw [hnameOut, ← hcvalEq] at h2
      exact h2
  · -- `Thm` input
    open Ix.Kernel.SetTheory in
    intro hfIn φ
    have hnameIn : cvIn.name = kIn := WhnfAux.name_of_find hfIn
    have hmemIn : Ix.Kernel.ConstantInfo.thmInfo cvIn vIn ∈ env.consts :=
      Ix.Kernel.Semantics.Env.find?_mem hfIn
    have hwfIn := mp.base2.wf _ hmemIn
    have hwfOut := mp.base2.wf _ hmemOut
    have hfrTyIn : Ix.Kernel.Model.Rules.Frame 0 cvIn.type :=
      frame_zero_of_closed hwfIn.1 hwfIn.2.2.2.1
    have hfrTyOut : Ix.Kernel.Model.Rules.Frame 0 cvOut.type :=
      frame_zero_of_closed hwfOut.1 hwfOut.2.2.2.1
    obtain ⟨taIn, htaIn⟩ := mp.type_reads _ hmemIn φ
    obtain ⟨taOut, htaOut⟩ := mp.type_reads _ hmemOut φ
    have hgrTyIn : Ix.Kernel.Model.Rules.Graded W [] taIn :=
      fun ρ' _ => mp.type_wellDenotedV _ hmemIn φ taIn htaIn ρ'
    have hgrTyOut : Ix.Kernel.Model.Rules.Graded W [] taOut :=
      fun ρ' _ => mp.type_wellDenotedV _ hmemOut φ taOut htaOut ρ'
    have htyDef : DefEq env 0 cvOut.type cvIn.type := defEq_of_exprSemEqStrict hty
    have htyEq := Ix.Kernel.Model.Rules.defeq_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) htyDef
      hfrTyOut hfrTyIn (ctxOk_zero_of_closed hwfOut.1) (ctxOk_zero_of_closed hwfIn.1)
      htaOut htaIn hgrTyOut hgrTyIn (fun _ => Ix.Kernel.SetTheory.empty)
      (Ix.Kernel.Semantics.Sat_nil W _)
    obtain ⟨_, _, _, s, u, _, _, hinfT, hredT, hu0⟩ := hinv.storeInv.thmTyped kIn cvIn vIn hfIn
    have hinfSem := Ix.Kernel.Model.Rules.infer_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hinfT
      hfrTyIn (ctxOk_zero_of_closed hwfIn.1) htaIn
    obtain ⟨hfrS, hsubS, sa, hsa, _, hgrS, hmemS⟩ := hinfSem
    have hctxS : Ix.Kernel.Model.CtxOk mp.base2 φ 0 [] s :=
      ⟨rfl, fun l hl => (ctxOk_zero_of_closed hwfIn.1).2 l (hsubS l hl)⟩
    have hredSem := Ix.Kernel.Model.Rules.red_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hredT
      hfrS hctxS hsa hgrS
    obtain ⟨_, _, ua, hua, _, hsuEq⟩ := hredSem
    have hua_eq : ua = Ix.Kernel.Semantics.AnnotTerm.sort (Ix.Kernel.Level.eval φ u) := by
      simp [Ix.Kernel.Model.denoteMeta] at hua
      exact hua.symm
    have htaIn_prop :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn ∈ˢ
          Ix.Kernel.SetTheory.univ 0 := by
      have h1 := hmemS (fun _ => Ix.Kernel.SetTheory.empty) (Ix.Kernel.Semantics.Sat_nil W _)
      rw [hsuEq (fun _ => Ix.Kernel.SetTheory.empty) (Ix.Kernel.Semantics.Sat_nil W _), hua_eq] at h1
      simpa [Ix.Kernel.Semantics.interp, hu0 φ] using h1
    have hmem_in :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) (mp.base2.acval cvIn.name φ) ∈ˢ
          Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn :=
      mp.mem_type _ hmemIn φ taIn htaIn (fun _ => Ix.Kernel.SetTheory.empty)
    have hmem_out :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) (mp.base2.acval cvOut.name φ) ∈ˢ
          Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn := by
      rw [← htyEq]
      exact mp.mem_type _ hmemOut φ taOut htaOut (fun _ => Ix.Kernel.SetTheory.empty)
    rw [hM_cval, ← hnameIn, ← hnameOut]
    exact (Ix.Kernel.SetTheory.mem_univ_zero htaIn_prop hmem_in).trans
      (Ix.Kernel.SetTheory.mem_univ_zero htaIn_prop hmem_out).symm

/-- **Semantic equality in `Ix.Kernel.Model W (claimedEnv env)` from `PrefixInv` + `DefEq`**:
for every set-theory universe `W`, the claimed-environment model constructed from `hinv.decl W`
assigns the exact same set to `kIn` and `kOut` at every level assignment `φ` (and when `kIn`
is a definition, both `vIn` and `vOut` denote that shared set in `claimedEnv env`). -/
theorem model_eval_eq_of_prefixInv {E : Ixon.Env} {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {store : Ix.Kernel.Reader.Store} {blob : _root_.Address → Option ByteArray}
    {env : Ix.Kernel.Env .anon}
    (hinv : Decl.PrefixInv.{u} E t lim env)
    (hnd : (env.consts.map (·.name)).Nodup)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨ ∃ a, KeptIn t store blob a ci)
    {kIn kOut : KKey}
    {cvIn cvOut : Ix.Kernel.ConstantVal .anon} {vIn vOut : KExpr}
    {hintOut : Ix.Kernel.ReducibilityHint}
    (hfOut : env.find? kOut = some (.defnInfo cvOut vOut hintOut))
    (hkIn_nonAux : Assembly.NonAuxKey kIn) (hkOut_nonAux : Assembly.NonAuxKey kOut)
    (hty : ExprSemEqStrict cvOut.type cvIn.type)
    (hdef : DefEq env 0 vIn vOut) :
    ∀ (W : Type u) [Ix.Kernel.SetTheory W],
      ∃ M : Ix.Kernel.Model W (claimedEnv env),
        (∀ hintIn, env.find? kIn = some (.defnInfo cvIn vIn hintIn) →
          ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
            M.cval kIn φ = M.cval kOut φ ∧
            Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vIn (M.cval kIn φ) ∧
            Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vOut (M.cval kIn φ)) ∧
        (env.find? kIn = some (.thmInfo cvIn vIn) →
          ∀ φ : Ix.Kernel.LevelParam → Nat, M.cval kIn φ = M.cval kOut φ) := by
  intro W _
  obtain ⟨⟨⟨mp⟩, -⟩, htables, hprojCtor⟩ := Decl.FullDeclInv.ok W env (hinv.decl W)
  have hnaProv : ∀ c ∈ (claimedEnv env).consts,
      (∃ tbl, c = .projInfo tbl) ∨ Assembly.ConstantInfoNonAux c := by
    intro c hc
    rcases hprov c hc with h | ⟨kind, hk⟩ | ⟨a, -, ci₀, hr, hst⟩
    · exact Or.inl h
    · exact Or.inr (Assembly.basisDeclsA_nonAux kind c hk)
    · exact Or.inr (Typing.storedAs_nonAux hst (Typing.readsIn_nonAux hr))
  have hmono : ∀ {e : Ix.Kernel.Expr .anon},
      e.RefsIn Assembly.NonAuxKey → e.RefsIn (KeptKey env) :=
    fun hr => Assembly.refsIn_mono (fun _ hk => keptKey_of_not_aux hk) hr
  have htype : ∀ c ∈ (claimedEnv env).consts, c.toConstantVal.type.RefsIn (KeptKey env) := by
    intro c hc
    rcases hnaProv c hc with ⟨tbl, rfl⟩ | hna
    · trivial
    · exact hmono hna.2.1
  have hvalue : ∀ cv value hint,
      Ix.Kernel.ConstantInfo.defnInfo cv value hint ∈ (claimedEnv env).consts →
      value.RefsIn (KeptKey env) := by
    intro cv value hint hc
    rcases hnaProv _ hc with ⟨_, heq⟩ | hna
    · cases heq
    · exact hmono hna.2.2
  have hrhs : ∀ cv mI rP rules,
      Ix.Kernel.ConstantInfo.recInfo cv mI rP rules ∈ (claimedEnv env).consts →
      ∀ rl ∈ rules, rl.rhs.RefsIn (KeptKey env) := by
    intro cv mI rP rules hc rl hrl
    rcases hnaProv _ hc with ⟨_, heq⟩ | hna
    · cases heq
    · exact hmono (hna.2.2 rl hrl).2
  have hctor : ∀ T i entry, (claimedEnv env).findProj? T i = some entry →
      KeptKey env T → KeptKey env entry.ctor := by
    intro T i entry hfp hKT
    rw [claimedEnv_findProj? hnd T i] at hfp
    obtain ⟨tbl, hfind_tbl, hT_eq, -, -, hctor_eq⟩ := Assembly.findProj?_some_inv hfp
    rw [hctor_eq]
    rcases hprojCtor (Ix.Kernel.projTableName T) tbl hfind_tbl with hna_ctor | hnk
    · exact keptKey_of_not_aux hna_ctor
    · rw [hT_eq] at hnk; exact (hnk hKT).elim
  have hbody : ∀ T i entry, (claimedEnv env).findProj? T i = some entry →
      KeptKey env T → entry.body.RefsIn (KeptKey env) := by
    intro T i entry hfp hKT
    have hK_ctor := hctor T i entry hfp hKT
    rw [claimedEnv_findProj? hnd T i] at hfp
    obtain ⟨tbl, hfind_tbl, -, hi_lt, rfl, hctor_eq⟩ := Assembly.findProj?_some_inv hfp
    rw [hctor_eq] at hK_ctor
    obtain ⟨cvC, hfind_ctor, hbodies, -⟩ := htables (Ix.Kernel.projTableName T) tbl hfind_tbl
    have hfind_claimed :
        (claimedEnv env).find? tbl.ctor = some (.ctorInfo cvC tbl.numParams tbl.numFields) := by
      rwa [claimedEnv_find? hK_ctor]
    have hcty_refs : cvC.type.RefsIn (KeptKey env) :=
      htype (.ctorInfo cvC tbl.numParams tbl.numFields)
        (Ix.Kernel.Semantics.Env.find?_mem hfind_claimed)
    obtain ⟨_, hall⟩ :=
      Assembly.structProjBodies_spec tbl.structName tbl.numParams tbl.numFields hcty_refs hbodies
    have hi_sz : i < tbl.bodies.size := by omega
    change (tbl.bodies.getD i default).RefsIn (KeptKey env)
    have hgetD_eq : tbl.bodies.getD i default = tbl.bodies[i] := by
      unfold Array.getD; simp only [hi_sz, ↓reduceDIte]; rfl
    rw [hgetD_eq]
    refine hall tbl.bodies[i] ?_
    rw [← Array.getElem_toList]
    exact List.getElem_mem _
  let Mfull : Ix.Kernel.Model W env := Ix.Kernel.Model.Model.ofEnvModelM mp
  let M : Ix.Kernel.Model W (claimedEnv env) :=
    claimedModel Mfull hnd htype hvalue hrhs hctor hbody
  have hM_cval : M.cval = Ix.Kernel.Model.cvalOf mp.base2.acval := rfl
  have hnameOut : cvOut.name = kOut := WhnfAux.name_of_find hfOut
  have hmemOut : Ix.Kernel.ConstantInfo.defnInfo cvOut vOut hintOut ∈ env.consts :=
    Ix.Kernel.Semantics.Env.find?_mem hfOut
  have hmemOut_cl : Ix.Kernel.ConstantInfo.defnInfo cvOut vOut hintOut ∈ (claimedEnv env).consts := by
    have hfOut_cl : (claimedEnv env).find? kOut = some (.defnInfo cvOut vOut hintOut) := by
      rw [claimedEnv_find? (keptKey_of_not_aux hkOut_nonAux)]; exact hfOut
    exact Ix.Kernel.Semantics.Env.find?_mem hfOut_cl
  refine ⟨M, ?_, ?_⟩
  · -- `Defn` input
    intro hintIn hfIn φ ρ
    have hnameIn : cvIn.name = kIn := WhnfAux.name_of_find hfIn
    have hmemIn : Ix.Kernel.ConstantInfo.defnInfo cvIn vIn hintIn ∈ env.consts :=
      Ix.Kernel.Semantics.Env.find?_mem hfIn
    have hmemIn_cl : Ix.Kernel.ConstantInfo.defnInfo cvIn vIn hintIn ∈ (claimedEnv env).consts := by
      have hfIn_cl : (claimedEnv env).find? kIn = some (.defnInfo cvIn vIn hintIn) := by
        rw [claimedEnv_find? (keptKey_of_not_aux hkIn_nonAux)]; exact hfIn
      exact Ix.Kernel.Semantics.Env.find?_mem hfIn_cl
    have hwfIn := mp.base2.wf _ hmemIn
    have hwfOut := mp.base2.wf _ hmemOut
    have hwfInV := hwfIn.2.2.2.2.1 cvIn vIn hintIn rfl
    have hwfOutV := hwfOut.2.2.2.2.1 cvOut vOut hintOut rfl
    have hfrIn : Ix.Kernel.Model.Rules.Frame 0 vIn := frame_zero_of_closed hwfInV.1 hwfInV.2.2.2
    have hfrOut : Ix.Kernel.Model.Rules.Frame 0 vOut := frame_zero_of_closed hwfOutV.1 hwfOutV.2.2.2
    have hdenIn := mp.defn_reads φ cvIn vIn ⟨hintIn, hmemIn⟩
    have hdenOut := mp.defn_reads φ cvOut vOut ⟨hintOut, hmemOut⟩
    have hgrIn : Ix.Kernel.Model.Rules.Graded W [] (mp.base2.acval cvIn.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvIn.name φ ρ', mp.acval_validV cvIn.name φ ρ'⟩
    have hgrOut : Ix.Kernel.Model.Rules.Graded W [] (mp.base2.acval cvOut.name φ) :=
      fun ρ' _ => ⟨mp.base2.acval_wellDenoted cvOut.name φ ρ', mp.acval_validV cvOut.name φ ρ'⟩
    have hsem := Ix.Kernel.Model.Rules.defeq_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hdef
      hfrIn hfrOut (ctxOk_zero_of_closed hwfInV.1) (ctxOk_zero_of_closed hwfOutV.1)
      hdenIn hdenOut hgrIn hgrOut (fun _ => Ix.Kernel.SetTheory.empty)
      (Ix.Kernel.Semantics.Sat_nil W _)
    have hcvalEq : M.cval kIn φ = M.cval kOut φ := by
      rw [hM_cval, ← hnameIn, ← hnameOut]
      show Ix.Kernel.Model.cvalOf mp.base2.acval cvIn.name φ =
        Ix.Kernel.Model.cvalOf mp.base2.acval cvOut.name φ
      simpa only [Ix.Kernel.Model.cvalOf] using hsem
    refine ⟨hcvalEq, ?_, ?_⟩
    · have h1 := M.defn_value cvIn vIn hintIn hmemIn_cl φ ρ
      rwa [hnameIn] at h1
    · have h2 := M.defn_value cvOut vOut hintOut hmemOut_cl φ ρ
      rw [hnameOut, ← hcvalEq] at h2
      exact h2
  · -- `Thm` input
    open Ix.Kernel.SetTheory in
    intro hfIn φ
    have hnameIn : cvIn.name = kIn := WhnfAux.name_of_find hfIn
    have hmemIn : Ix.Kernel.ConstantInfo.thmInfo cvIn vIn ∈ env.consts :=
      Ix.Kernel.Semantics.Env.find?_mem hfIn
    have hwfIn := mp.base2.wf _ hmemIn
    have hwfOut := mp.base2.wf _ hmemOut
    have hfrTyIn : Ix.Kernel.Model.Rules.Frame 0 cvIn.type :=
      frame_zero_of_closed hwfIn.1 hwfIn.2.2.2.1
    have hfrTyOut : Ix.Kernel.Model.Rules.Frame 0 cvOut.type :=
      frame_zero_of_closed hwfOut.1 hwfOut.2.2.2.1
    obtain ⟨taIn, htaIn⟩ := mp.type_reads _ hmemIn φ
    obtain ⟨taOut, htaOut⟩ := mp.type_reads _ hmemOut φ
    have hgrTyIn : Ix.Kernel.Model.Rules.Graded W [] taIn :=
      fun ρ' _ => mp.type_wellDenotedV _ hmemIn φ taIn htaIn ρ'
    have hgrTyOut : Ix.Kernel.Model.Rules.Graded W [] taOut :=
      fun ρ' _ => mp.type_wellDenotedV _ hmemOut φ taOut htaOut ρ'
    have htyDef : DefEq env 0 cvOut.type cvIn.type := defEq_of_exprSemEqStrict hty
    have htyEq := Ix.Kernel.Model.Rules.defeq_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) htyDef
      hfrTyOut hfrTyIn (ctxOk_zero_of_closed hwfOut.1) (ctxOk_zero_of_closed hwfIn.1)
      htaOut htaIn hgrTyOut hgrTyIn (fun _ => Ix.Kernel.SetTheory.empty)
      (Ix.Kernel.Semantics.Sat_nil W _)
    obtain ⟨_, _, _, s, u, _, _, hinfT, hredT, hu0⟩ := hinv.store.thmTyped kIn cvIn vIn hfIn
    have hinfSem := Ix.Kernel.Model.Rules.infer_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hinfT
      hfrTyIn (ctxOk_zero_of_closed hwfIn.1) htaIn
    obtain ⟨hfrS, hsubS, sa, hsa, _, hgrS, hmemS⟩ := hinfSem
    have hctxS : Ix.Kernel.Model.CtxOk mp.base2 φ 0 [] s :=
      ⟨rfl, fun l hl => (ctxOk_zero_of_closed hwfIn.1).2 l (hsubS l hl)⟩
    have hredSem := Ix.Kernel.Model.Rules.red_sound
      (fun ψ => Ix.Kernel.Model.Rules.RulesInputs.ofSem mp ψ) (φ := φ) hredT
      hfrS hctxS hsa hgrS
    obtain ⟨_, _, ua, hua, _, hsuEq⟩ := hredSem
    have hua_eq : ua = Ix.Kernel.Semantics.AnnotTerm.sort (Ix.Kernel.Level.eval φ u) := by
      simp [Ix.Kernel.Model.denoteMeta] at hua
      exact hua.symm
    have htaIn_prop :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn ∈ˢ
          Ix.Kernel.SetTheory.univ 0 := by
      have h1 := hmemS (fun _ => Ix.Kernel.SetTheory.empty) (Ix.Kernel.Semantics.Sat_nil W _)
      rw [hsuEq (fun _ => Ix.Kernel.SetTheory.empty) (Ix.Kernel.Semantics.Sat_nil W _), hua_eq] at h1
      simpa [Ix.Kernel.Semantics.interp, hu0 φ] using h1
    have hmem_in :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) (mp.base2.acval cvIn.name φ) ∈ˢ
          Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn :=
      mp.mem_type _ hmemIn φ taIn htaIn (fun _ => Ix.Kernel.SetTheory.empty)
    have hmem_out :
        Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) (mp.base2.acval cvOut.name φ) ∈ˢ
          Ix.Kernel.Semantics.interp W (fun _ => Ix.Kernel.SetTheory.empty) taIn := by
      rw [← htyEq]
      exact mp.mem_type _ hmemOut φ taOut htaOut (fun _ => Ix.Kernel.SetTheory.empty)
    rw [hM_cval, ← hnameIn, ← hnameOut]
    exact (Ix.Kernel.SetTheory.mem_univ_zero htaIn_prop hmem_in).trans
      (Ix.Kernel.SetTheory.mem_univ_zero htaIn_prop hmem_out).symm

/-! ## Section 4: `eval_body`, `eval_output`, and `run_eval` soundness -/

/-- The tag of a `KConstantInfo` value accepted by `KernelEval::eval_body` is one of
`"Defn"`, `"Thm"`, or `"Opaque"`. -/
private def IsEvalBodyTag (tag : String) : Prop :=
  tag = "Defn" ∨ tag = "Thm" ∨ tag = "Opaque"

private theorem isEvalBodyTag_ne {tag : String} (h : IsEvalBodyTag tag) :
    tag ≠ "Axiom" ∧ tag ≠ "Quot" ∧ tag ≠ "Induct" ∧ tag ≠ "Ctor" ∧ tag ≠ "Rec" := by
  rcases h with rfl | rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩

/-- Converse of `is_unsafe_ci_defnValShape_safe`: if `KernelCheck::is_unsafe_ci` returns `0` on
`Ingress.defnValShape d`, then `Ix.Kernel.Reader.safetyDecline d = none`. -/
private theorem safetyDecline_none_of_unsafe_ci_zero {d : Ixon.Definition}
    {tyPtr valPtr hint : SourceValue F} {h m2 : Heap F} {cs : List (Call F)}
    (ev : ObsFn Obs.W "KernelCheck::is_unsafe_ci"
      [Ingress.defnValShape d tyPtr valPtr hint] h (.field 0) m2 cs) :
    Ix.Kernel.Reader.safetyDecline d = none := by
  cases hk : d.kind with
  | defn =>
    simp only [Ingress.defnValShape, hk] at ev
    cases Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | Defn_Safe _ _ _ _ _ hv _ _ _ =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hv
      rcases hv with ⟨_, _, _, _, _, hs_eq, _⟩
      have hs : d.safety = .safe := by
        cases hds : d.safety <;> simp [Ingress.repDefSafetyVal, hds] at hs_eq
        rfl
      simp only [Ix.Kernel.Reader.safetyDecline, Ix.Kernel.Reader.safetyDeclineOf, hk, hs]
      rfl
    | Defn_other _ _ _ _ _ _ _ _ he _ _ =>
      exact absurd (Value.field.inj he) (by decide)
    | Axiom _ _ _ hv | Thm _ _ _ _ _ hv | Opaque _ _ _ _ _ _ _ hv | Quot _ _ _ _ _ _ _ hv
    | Induct _ _ _ _ _ _ _ _ _ _ _ _ _ hv | Ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv
    | Rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv =>
      simp [Core.kciEnum] at hv
  | opaq =>
    simp only [Ingress.defnValShape, hk] at ev
    cases Obs.«KernelCheck::is_unsafe_ci».obs ev with
    | Opaque _ _ _ _ _ _ _ hv he _ _ =>
      simp only [Value.construct.injEq, List.cons.injEq, and_true] at hv
      rcases hv with ⟨_, _, _, _, _, hu_eq⟩
      rw [← hu_eq] at he
      have hns : (d.safety == .unsaf) = false := by
        cases hbu : (d.safety == .unsaf)
        · rfl
        · rw [hbu] at he; simp [Ingress.repBoolField] at he
      simp only [Ix.Kernel.Reader.safetyDecline, Ix.Kernel.Reader.safetyDeclineOf, hk, hns]
      rfl
    | Axiom _ _ _ hv | Defn_Safe _ _ _ _ _ hv | Defn_other _ _ _ _ _ _ hv
    | Thm _ _ _ _ _ hv | Quot _ _ _ _ _ _ _ hv
    | Induct _ _ _ _ _ _ _ _ _ _ _ _ _ hv | Ctor _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv
    | Rec _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hv =>
      simp [Core.kciEnum] at hv
  | thm =>
    rw [Ix.Kernel.Reader.safetyDecline, hk]; rfl

/-- `KernelCheck::check_block_member_kinds` always starts by loading the verified constant at
`x_block_addr`, yielding bounded hashed bytes decoding to its record. -/
private theorem check_block_member_kinds_load {blk : _root_.Address}
    {x_blk r : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    (ha : BaseSeams.addr h x_blk blk)
    (ev : ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x_blk] h r h' cs) :
    ∃ (rawBytes : ByteArray) (cb : Ixon.Constant),
      rawBytes.size < 4294967296 ∧
      Hashed cs rawBytes ∧
      Address.blake3Pure rawBytes = blk ∧
      Ixon.deConstant rawBytes = .ok cb ∧
      Ixon.deConstantExact rawBytes = .ok cb := by
  cases Obs.«KernelCheck::check_block_member_kinds».obs ev with
  | other m2 cs12 _ _ _ _ _ ev14 _ _ _ hc =>
    obtain ⟨_, raw, cb, hsz, hh, hba, hde, hex, _, _⟩ := Claim.load_verified_constant_de ha ev14
    exact ⟨raw, cb, hsz, Claim.hashed_mono (fun cl hcl => by rw [hc]; simp [hcl]) hh, hba, hde, hex⟩
  | Muts m2 cs12 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      ev14 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hc =>
    obtain ⟨_, raw, cb, hsz, hh, hba, hde, hex, _, _⟩ := Claim.load_verified_constant_de ha ev14
    exact ⟨raw, cb, hsz, Claim.hashed_mono (fun cl hcl => by rw [hc]; simp [hcl]) hh, hba, hde, hex⟩

/-- `Ingress::get_ci` returning a `Defn`, `Thm`, or `Opaque` value can only have loaded a
standalone `.defn` record or a definition-projection `.dPrj` record (and in the `.dPrj` case,
ran `KernelCheck::check_block_member_kinds` on the parent block). -/
private theorem get_ci_evalBody_record_shape
    {a : Bytes.Address} {x_addr ptr : SourceValue F} {h h' : Heap F} {cs : List (Call F)}
    {tag : String} {vs : List (SourceValue F)}
    (ha : Bytes.RepAddressRef Core.addrTy h a x_addr)
    (ev : ObsFn Obs.W "Ingress::get_ci" [x_addr] h ptr h' cs)
    (hld : loadValue h' ptr = .ok (.construct kciEnum tag vs))
    (htag : IsEvalBodyTag tag) :
    ∃ (rawBytes : ByteArray) (c : Ixon.Constant),
      rawBytes.size < 4294967296 ∧
      Hashed cs rawBytes ∧
      Address.blake3Pure rawBytes = ixAddr a ∧
      Ixon.deConstant rawBytes = .ok c ∧
      Ixon.deConstantExact rawBytes = .ok c ∧
      ((∃ d : Ixon.Definition, c.info = .defn d) ∨
       (∃ (p : Ixon.DefinitionProj) (x_blk r_mk : SourceValue F) (h₁ h₂ : Heap F)
          (cs_mk : List (Call F)),
          c.info = .dPrj p ∧
          BaseSeams.addr h₁ x_blk p.block ∧
          ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x_blk] h₁ r_mk h₂ cs_mk ∧
          (∀ cl ∈ cs_mk, cl ∈ cs))) := by
  have hne := isEvalBodyTag_ne htag
  match Obs.«Ingress::get_ci».obs ev with
  | .Defn_n0 (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (ev14 := ev14) (hc423 := hc) .. =>
    obtain ⟨_, raw, c, hsz, hh, hba, hde, hex, hrep, _⟩ :=
      Claim.load_verified_constant_de ⟨a, ha, rfl⟩ ev14
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    cases hcinfo : c.info <;> rw [hcinfo] at hinfo_r
    case defn d =>
      exact ⟨raw, c, hsz, Claim.hashed_mono (fun cl hcl => by rw [hc]; simp [hcl]) hh,
        hba, hde, hex, Or.inl ⟨d, hcinfo⟩⟩
    all_goals (obtain ⟨_, hv_bad, _⟩ := hinfo_r; simp at hv_bad)
  | .DPrj (m2 := m2) (x_block_addr := x_blk) (cs648 := cs648)
      (ev14 := ev14) (ev650 := ev650) (hc675 := hc) .. =>
    obtain ⟨_, raw, c, hsz, hh, hba, hde, hex, hrep, _⟩ :=
      Claim.load_verified_constant_de ⟨a, ha, rfl⟩ ev14
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1] at hinfo_r
    cases hcinfo : c.info <;> rw [hcinfo] at hinfo_r
    case dPrj p =>
      obtain ⟨pv, hpv, blkPtr, hdp, hblk_addr⟩ := hinfo_r
      injection hpv with _ _ hpv_args
      simp only [List.cons.injEq, and_true] at hpv_args
      rw [← hpv_args] at hdp
      injection hdp with _ _ hdp_args
      simp only [List.cons.injEq, and_true] at hdp_args
      rcases hdp_args with ⟨_, hblk_eq⟩
      rw [← hblk_eq] at hblk_addr
      match Obs.«Ingress::get_ci_dprj».obs ev650 with
      | .run (v1 := v1) (m2 := m2') (cs12 := cs12') (ev14 := ev_mk) (hc348 := hc348) .. =>
        refine ⟨raw, c, hsz, Claim.hashed_mono (fun cl hcl => by rw [hc]; simp [hcl]) hh,
          hba, hde, hex, Or.inr ⟨p, x_blk, v1, m2, m2', cs12', hcinfo, hblk_addr, ev_mk,
            fun cl hcl => by
              have h1 : cl ∈ cs648 := by rw [hc348]; simp [hcl]
              rw [hc]; simp [h1]⟩⟩
    all_goals (obtain ⟨_, hv_bad, _⟩ := hinfo_r; simp at hv_bad)
  | .Axio (he441 := hr) (hm440 := hh) (ev447 := conv) .. =>
    rw [hr, hh, Claim.loadValue_snoc_self] at hld
    match Obs.«Convert::convert_axiom».obs conv with
    | .run (he107 := he) .. =>
      rw [Except.ok.inj hld] at he
      injection he with _ htag_eq _
      exact absurd htag_eq hne.1
  | .Quot (he532 := hr) (hm531 := hh) (ev538 := conv) .. =>
    rw [hr, hh, Claim.loadValue_snoc_self] at hld
    match Obs.«Convert::convert_quotient».obs conv with
    | .run (he107 := he) .. =>
      rw [Except.ok.inj hld] at he
      injection he with _ htag_eq _
      exact absurd htag_eq hne.2.1
  | .IPrj (ev720 := ev720) .. =>
    match Obs.«Ingress::get_ci_iprj».obs ev720 with
    | .run (he170 := hr) (hm169 := hh) (ev176 := conv) .. =>
      rw [hr, hh, Claim.loadValue_snoc_self] at hld
      match Obs.«Convert::convert_inductive».obs conv with
      | .run (he128 := he) .. =>
        rw [Except.ok.inj hld] at he
        injection he with _ htag_eq _
        exact absurd htag_eq hne.2.2.1
  | .CPrj (ev800 := ev800) .. =>
    match Obs.«Ingress::get_ci_cprj».obs ev800 with
    | .run (he251 := hr) (hm250 := hh) (ev257 := conv) .. =>
      rw [hr, hh, Claim.loadValue_snoc_self] at hld
      match Obs.«Convert::convert_constructor».obs conv with
      | .run (he134 := he) .. =>
        rw [Except.ok.inj hld] at he
        injection he with _ htag_eq _
        exact absurd htag_eq hne.2.2.2.1
  | .RPrj (ev896 := ev896) .. =>
    match Obs.«Ingress::get_ci_rprj».obs ev896 with
    | .run (he170 := hr) (hm169 := hh) (ev176 := conv) .. =>
      rw [hr, hh, Claim.loadValue_snoc_self] at hld
      match Obs.«Convert::convert_recursor».obs conv with
      | .run (he237 := he) .. =>
        rw [Except.ok.inj hld] at he
        injection he with _ htag_eq _
        exact absurd htag_eq hne.2.2.2.2
  | .Recr (he981 := hr) (hm980 := hh) (ev987 := conv) .. =>
    rw [hr, hh, Claim.loadValue_snoc_self] at hld
    match Obs.«Convert::convert_recursor».obs conv with
    | .run (he237 := he) .. =>
      rw [Except.ok.inj hld] at he
      injection he with _ htag_eq _
      exact absurd htag_eq hne.2.2.2.2

/-- **Observed facts of `KernelEval::eval_body(input)`**:
* returns `(x_nlvls, x_ty, x_body)` from an observed `Ingress::get_ci(x_input)` call whose loaded
  value is `Defn`, `Thm`, or `Opaque` and passes `KernelCheck::is_unsafe_ci = 0`;
* the record at `input` is a safe standalone `.defn` or a safe member `.dPrj` of a block checked
  by `KernelCheck::check_block_member_kinds` (hence never `.axio`, and satisfying both
  `InLogic` and `InLogic` of its owner block under any `RunStore`). -/
theorem eval_body_seed_facts {calls cs_body : List (Call F)} {E₀ : Ixon.Env}
    {input : _root_.Address} {x_input r : SourceValue F} {h h' : Heap F}
    (hS : LoadedReads.RunStore calls E₀)
    (hH : LoadedReads.HashedRecordsStored calls E₀)
    (hsub : ∀ cl ∈ cs_body, cl ∈ calls)
    (ha : BaseSeams.addr h x_input input)
    (ev : ObsFn Obs.W "KernelEval::eval_body" [x_input] h r h' cs_body) :
    Heap.Extends h h' ∧
    ∃ (x_nlvls x_ty x_body p9 v_ci : SourceValue F) (m2 : Heap F) (cs_get : List (Call F)),
      r = .tuple [x_nlvls, x_ty, x_body] ∧
      ObsFn Obs.W "Ingress::get_ci" [x_input] h p9 m2 cs_get ∧
      Heap.Extends m2 h' ∧
      (∀ cl ∈ cs_get, cl ∈ cs_body) ∧
      loadValue m2 p9 = .ok v_ci ∧
      ((∃ w82 w83, v_ci = .construct kciEnum "Defn" [x_nlvls, x_ty, x_body, w82, w83]) ∨
       v_ci = .construct kciEnum "Thm" [x_nlvls, x_ty, x_body] ∨
       ∃ w196, v_ci = .construct kciEnum "Opaque" [x_nlvls, x_ty, x_body, w196]) ∧
      ∃ (rawBytes : ByteArray) (c_in : Ixon.Constant),
        rawBytes.size < 4294967296 ∧
        Hashed cs_body rawBytes ∧
        Address.blake3Pure rawBytes = input ∧
        Ixon.deConstant rawBytes = .ok c_in ∧
        Ixon.deConstantExact rawBytes = .ok c_in ∧
        (∀ ax, c_in.info ≠ .axio ax) ∧
        InLogic c_in ∧
        (Ix.Cert.ownerOf input c_in = input ∨
          ∃ (rawB : ByteArray) (cb : Ixon.Constant),
            rawB.size < 4294967296 ∧
            Hashed cs_body rawB ∧
            Address.blake3Pure rawB = Ix.Cert.ownerOf input c_in ∧
            Ixon.deConstant rawB = .ok cb ∧
            Ixon.deConstantExact rawB = .ok cb ∧
            InLogic cb) := by
  obtain ⟨a_in, ha_in, rfl⟩ := ha
  have handle : ∀ (m2 : Heap F) (p9 : SourceValue F) (cs15 : List (Call F))
      (v37 : SourceValue F) (m40 : Heap F) (cs48 : List (Call F))
      (tag : String) (vs : List (SourceValue F)) (x_n x_ty x_val : SourceValue F),
      ObsFn Obs.W "Ingress::get_ci" [x_input] h p9 m2 cs15 →
      loadValue m2 p9 = .ok (.construct kciEnum tag vs) →
      ObsFn Obs.W "KernelCheck::is_unsafe_ci" [.construct kciEnum tag vs] m2 v37 m40 cs48 →
      v37 = .field 0 →
      r = .tuple [x_n, x_ty, x_val] →
      h' = m40 →
      cs_body = (⟨"Ingress::get_ci", [x_input], h⟩ : Call F) ::
        (cs15 ++ (⟨"KernelCheck::is_unsafe_ci", [.construct kciEnum tag vs], m2⟩ : Call F) :: cs48) →
      IsEvalBodyTag tag →
      ((∃ w82 w83, Value.construct kciEnum tag vs =
          .construct kciEnum "Defn" [x_n, x_ty, x_val, w82, w83]) ∨
       Value.construct kciEnum tag vs = .construct kciEnum "Thm" [x_n, x_ty, x_val] ∨
       ∃ w196, Value.construct kciEnum tag vs =
          .construct kciEnum "Opaque" [x_n, x_ty, x_val, w196]) →
      Heap.Extends h h' ∧
      ∃ (x_nlvls x_ty' x_body p9' v_ci : SourceValue F) (m2' : Heap F) (cs_get : List (Call F)),
        r = .tuple [x_nlvls, x_ty', x_body] ∧
        ObsFn Obs.W "Ingress::get_ci" [x_input] h p9' m2' cs_get ∧
        Heap.Extends m2' h' ∧
        (∀ cl ∈ cs_get, cl ∈ cs_body) ∧
        loadValue m2' p9' = .ok v_ci ∧
        ((∃ w82 w83, v_ci = .construct kciEnum "Defn" [x_nlvls, x_ty', x_body, w82, w83]) ∨
         v_ci = .construct kciEnum "Thm" [x_nlvls, x_ty', x_body] ∨
         ∃ w196, v_ci = .construct kciEnum "Opaque" [x_nlvls, x_ty', x_body, w196]) ∧
        ∃ (rawBytes : ByteArray) (c_in : Ixon.Constant),
          rawBytes.size < 4294967296 ∧
          Hashed cs_body rawBytes ∧
          Address.blake3Pure rawBytes = ixAddr a_in ∧
          Ixon.deConstant rawBytes = .ok c_in ∧
          Ixon.deConstantExact rawBytes = .ok c_in ∧
          (∀ ax, c_in.info ≠ .axio ax) ∧
          InLogic c_in ∧
          (Ix.Cert.ownerOf (ixAddr a_in) c_in = ixAddr a_in ∨
            ∃ (rawB : ByteArray) (cb : Ixon.Constant),
              rawB.size < 4294967296 ∧
              Hashed cs_body rawB ∧
              Address.blake3Pure rawB = Ix.Cert.ownerOf (ixAddr a_in) c_in ∧
              Ixon.deConstant rawB = .ok cb ∧
              Ixon.deConstantExact rawB = .ok cb ∧
              InLogic cb) := by
    intro m2 p9 cs15 v37 m40 cs48 tag vs x_n x_ty x_val ev15 hld ev48 hv37 hr hh' hcs htag hshape
    subst hv37 hh'
    have hsub15 : ∀ cl ∈ cs15, cl ∈ cs_body := fun cl hcl => by rw [hcs]; simp [hcl]
    have hsub15_all : ∀ cl ∈ cs15, cl ∈ calls := fun cl hcl => hsub cl (hsub15 cl hcl)
    obtain ⟨raw1, c1, hsz1, hh1, hba1, hde1, hex1, hinfo1⟩ :=
      get_ci_evalBody_record_shape ha_in ev15 hld htag
    obtain ⟨raw2, c2, hh2, hba2, hex2, htr2⟩ := Ingress.get_ci_trace_spec ha_in ev15
    have hraw_eq : raw1 = raw2 :=
      hS.hashed_inj (Claim.hashed_mono hsub15_all hh1) (Claim.hashed_mono hsub15_all hh2)
        (hba1.trans hba2.symm)
    have hc_eq : c1 = c2 := by
      rw [hraw_eq, hex2] at hex1
      exact (Except.ok.inj hex1).symm
    subst hc_eq
    refine ⟨ev15.heap_extends.trans ev48.heap_extends,
      x_n, x_ty, x_val, p9, .construct kciEnum tag vs, m2, cs15,
      hr, ev15, ev48.heap_extends, hsub15, hld, hshape,
      raw1, c1, hsz1, Claim.hashed_mono hsub15 hh1, hba1, hde1, hex1, ?_, ?_, ?_⟩
    · rcases hinfo1 with ⟨d, hd⟩ | ⟨p, _, _, _, _, _, hp, _⟩
      · intro ax hax; rw [hd] at hax; cases hax
      · intro ax hax; rw [hp] at hax; cases hax
    · rcases hinfo1 with ⟨d, hd⟩ | ⟨p, _, _, _, _, _, hp, _⟩
      · unfold Ingress.GetCITraceResult at htr2
        rw [hd] at htr2
        obtain ⟨_, _, v', _, _, hld', _, _, _, _, _, _, hv', _⟩ := htr2
        rw [hld] at hld'
        have hveq := Except.ok.inj hld'
        rw [hveq, hv'] at ev48
        have hsd := safetyDecline_none_of_unsafe_ci_zero ev48
        simpa [InLogic, hd] using hsd
      · simp [InLogic, hp]
    · rcases hinfo1 with ⟨d, hd⟩ | ⟨p, x_blk, r_mk, h₁, h₂, cs_mk, hp, hblk_a, ev_mk, hsub_mk⟩
      · exact Or.inl (by simp [Ix.Cert.ownerOf, hd])
      · unfold Ingress.GetCITraceResult at htr2
        rw [hp] at htr2
        obtain ⟨_, blkBytes, cb, ms, d, _, _, v', hh_blk, hba_blk, hex_blk, hmuts, hget_d,
          _, _, hld', _, _, _, _, _, _, hv', _⟩ := htr2
        rw [hld] at hld'
        have hveq := Except.ok.inj hld'
        rw [hveq, hv'] at ev48
        have hsd := safetyDecline_none_of_unsafe_ci_zero ev48
        obtain ⟨blkRaw, cb', hsz_blk, hh_blk', hba_blk', hde_blk', hex_blk'⟩ :=
          check_block_member_kinds_load hblk_a ev_mk
        have hblk_raw_eq : blkRaw = blkBytes :=
          hS.hashed_inj
            (Claim.hashed_mono (fun cl hcl => hsub15_all cl (hsub_mk cl hcl)) hh_blk')
            (Claim.hashed_mono hsub15_all hh_blk)
            (hba_blk'.trans hba_blk.symm)
        have hcb_eq : cb' = cb := by
          rw [hblk_raw_eq, hex_blk] at hex_blk'
          exact (Except.ok.inj hex_blk').symm
        subst hblk_raw_eq hcb_eq
        have hrec_blk : Ix.Cert.recordAt E₀ p.block = some cb' := by
          have hr_at := Claim.recordOf_hashed hS hH
            (Claim.hashed_mono hsub15_all hh_blk) hsz_blk hde_blk' hex_blk
          rw [hba_blk] at hr_at
          exact (hS.recordOf_eq_recordAt p.block).symm.trans hr_at
        have hmem_d : Ixon.MutConst.defn d ∈ ms.toList := List.mem_of_getElem? hget_d
        have hlog_cb : InLogic cb' :=
          Assembly.block_inLogic_of_member_kinds hS hblk_a ev_mk
            (fun cl hcl => hsub15_all cl (hsub_mk cl hcl)) hrec_blk hmuts
            ⟨.defn d, hmem_d, hsd⟩
        exact Or.inr ⟨blkRaw, cb', hsz_blk, Claim.hashed_mono hsub15 hh_blk,
          by simpa [Ix.Cert.ownerOf, hp] using hba_blk, hde_blk', hex_blk, hlog_cb⟩
  cases Obs.«KernelEval::eval_body».obs ev with
  | Defn m2 p9 cs15 v37 m40 cs48 x_n x_ty x_val w82 w83 ev15 hld ev48 hv37 hr hh' hcs =>
    exact handle m2 p9 cs15 v37 m40 cs48 "Defn" [x_n, x_ty, x_val, w82, w83] x_n x_ty x_val
      ev15 hld ev48 hv37 hr hh' hcs (Or.inl rfl) (Or.inl ⟨w82, w83, rfl⟩)
  | Thm m2 p9 cs15 v37 m40 cs48 x_n x_ty x_val ev15 hld ev48 hv37 hr hh' hcs =>
    exact handle m2 p9 cs15 v37 m40 cs48 "Thm" [x_n, x_ty, x_val] x_n x_ty x_val
      ev15 hld ev48 hv37 hr hh' hcs (Or.inr (Or.inl rfl)) (Or.inr (Or.inl rfl))
  | Opaque m2 p9 cs15 v37 m40 cs48 x_n x_ty x_val w196 ev15 hld ev48 hv37 hr hh' hcs =>
    exact handle m2 p9 cs15 v37 m40 cs48 "Opaque" [x_n, x_ty, x_val, w196] x_n x_ty x_val
      ev15 hld ev48 hv37 hr hh' hcs (Or.inr (Or.inr rfl)) (Or.inr (Or.inr ⟨w196, rfl⟩))

/-- **Observed facts of `KernelEval::eval_output(output, nlvls, input_type)`**:
the record at `output` is a safe standalone definition (`d_out.kind = .defn`,
`d_out.safety = .safe`, hence `InLogic c_out`, `ownerOf output c_out = output`, never `.axio`),
its universe count matches `x_nlvls`, its type converts at root `0` to `v249` with
`kexpr_struct_eq(v249, x_input_type) = 1`, and its value converts at root `1` to `r`. -/
theorem eval_output_seed_facts {output : _root_.Address}
    {x_output x_nlvls x_ty r : SourceValue F} {h h' : Heap F} {cs_out : List (Call F)}
    (ha : BaseSeams.addr h x_output output)
    (ev : ObsFn Obs.W "KernelEval::eval_output" [x_output, x_nlvls, x_ty] h r h' cs_out) :
    Heap.Extends h h' ∧
    ∃ (rawBytes : ByteArray) (c_out : Ixon.Constant) (d_out : Ixon.Definition),
      rawBytes.size < 4294967296 ∧
      Hashed cs_out rawBytes ∧
      Address.blake3Pure rawBytes = output ∧
      Ixon.deConstant rawBytes = .ok c_out ∧
      Ixon.deConstantExact rawBytes = .ok c_out ∧
      c_out.info = .defn d_out ∧
      d_out.kind = .defn ∧
      d_out.safety = .safe ∧
      InLogic c_out ∧
      Ix.Cert.ownerOf output c_out = output ∧
      (∀ ax, c_out.info ≠ .axio ax) ∧
      d_out.lvls.toNat < 4294967296 ∧
      x_nlvls = .field (d_out.lvls.toNat : F) ∧
      ∃ (blobs_ty blobs_val : List (_root_.Address × ByteArray))
        (tree : Ingress.BinderTreeData)
        (v249 : SourceValue F) (m250 m332 : Heap F) (cs340 : List (Call F))
        (planT planV : List Core.KLevel),
        Ingress.HashedPairs cs_out blobs_ty ∧
        Ingress.HashedPairs cs_out blobs_val ∧
        Ingress.BinderTreeBuilt (Ingress.binderLeavesData c_out.binders.toList) tree ∧
        Heap.Extends h m250 ∧
        Heap.Extends m250 m332 ∧
        Heap.Extends m332 h' ∧
        Ingress.RawConvExpr c_out.refs.toList [] c_out.univs.toList c_out.sharing.toList
          blobs_ty m250 4294967295 d_out.typ v249 ∧
        Ingress.binderRootPlan tree c_out.sharing.toList 0 d_out.typ = some planT ∧
        Ingress.HeapBinderLevels m250 v249 planT ∧
        ObsFn Obs.W "KernelCheck::kexpr_struct_eq" [v249, x_ty] m250 (.field 1) m332 cs340 ∧
        Ingress.RawConvExpr c_out.refs.toList [] c_out.univs.toList c_out.sharing.toList
          blobs_val h' 4294967295 d_out.value r ∧
        Ingress.binderRootPlan tree c_out.sharing.toList (0 + 1) d_out.value = some planV ∧
        Ingress.HeapBinderLevels h' r planV := by
  obtain ⟨a_out, ha_out, rfl⟩ := ha
  cases Obs.«KernelEval::eval_output».obs ev with
  | run m2 cs12 x_sh x_rf x_un x_bd x_kind x_saf w80 x_lvls x_ty_out x_val_out v182 m185 cs193
      m213 v227 m228 cs238 v249 m250 cs260 v329 m332 cs340 cs369
      ev14 hkind hsaf ev193 hv182 hm213 ev238 ev260 ev340 hv329 ev369 hcs =>
    subst hv182 hv329
    obtain ⟨ext1, rawList, c_out, hsz_raw, hhash, haddr, hexact, hde, _, _, _, hbd32, _, cRep⟩ :=
      Ingress.load_verified_constant_decode_bounded ha_out ev14
    obtain ⟨infoVal, shPtr, rfPtr, unPtr, bdPtr, hc_eq, hinfo, hsh, hrf, hun, hbd⟩ := cRep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hc_eq
    rcases hc_eq with ⟨_, _, hinfo_eq, hsh_eq, hrf_eq, hun_eq, hbd_eq⟩
    subst infoVal shPtr rfPtr unPtr bdPtr
    obtain ⟨d_out, hc_info, hd_rep⟩ := Ingress.repConstantInfo_defn_inv hinfo
    obtain ⟨typPtr, valPtr, hd_mk, htyp_rep, hval_rep⟩ := hd_rep
    simp only [Value.construct.injEq, List.cons.injEq, and_true] at hd_mk
    rcases hd_mk with ⟨_, _, hk_eq, hs_eq, _, hlvls_eq, htyp_eq, hval_eq⟩
    subst hlvls_eq htyp_eq hval_eq
    have hdk : d_out.kind = .defn := by
      rw [hkind] at hk_eq
      cases hk : d_out.kind <;> simp [Ingress.repDefKindVal, hk] at hk_eq
      rfl
    have hds : d_out.safety = .safe := by
      rw [hsaf] at hs_eq
      cases hs : d_out.safety <;> simp [Ingress.repDefSafetyVal, hs] at hs_eq
      rfl
    have hlog : InLogic c_out := by
      simp only [InLogic, hc_info, Ix.Kernel.Reader.safetyDecline,
        Ix.Kernel.Reader.safetyDeclineOf, hdk, hds]
      rfl
    obtain ⟨hlvls32, hv182_eq, hm185_eq⟩ := Ingress.lvls_to_field_spec d_out.lvls.toNat_lt ev193
    subst m185
    have ext_nil : Heap.Extends m2 m213 := by rw [hm213]; exact Heap.Extends.snoc m2 _
    have hrecs : List.RepList Deserialize.addressListEnum Ingress.RepIxonAddressRef m213 []
        (.ptr (.enum Obs.Names.«Lists::Node<&[Field; 32]>») m2.length) := by
      rw [Ingress.addressListEnum_eq, hm213]
      exact Lib.rep_store_nil (en := Obs.Names.«Lists::Node<&[Field; 32]>») m2
    obtain ⟨ext_tbl, tree, built, represented, _, htbl⟩ :=
      Ingress.binder_table_data_bounded_spec
        (hbd.mono Deserialize.repBinderBlock_heapMono₂ ext_nil) hbd32 ev238
    have ext_m2_228 : Heap.Extends m2 m228 := ext_nil.trans ext_tbl
    obtain ⟨ext_ty, blobs_ty, hhp_ty, hraw_ty, planT, plannedT, levelsT⟩ :=
      Ingress.convert_root_trace_spec
        (htyp_rep.mono ext_m2_228)
        (Deserialize.RepShareVec.mono ext_m2_228 hsh)
        (hrf.mono Ingress.repIxonAddressRef_heapMono₂ ext_m2_228)
        (hrecs.mono Ingress.repIxonAddressRef_heapMono₂ ext_tbl)
        (hun.mono Deserialize.repUnivPtr_heapMono₂ ext_m2_228)
        represented htbl ev260
    have ext_eq : Heap.Extends m250 m332 := ev340.heap_extends
    have ext_228_332 : Heap.Extends m228 m332 := ext_ty.trans ext_eq
    have ext_m2_332 : Heap.Extends m2 m332 := ext_m2_228.trans ext_228_332
    obtain ⟨ext_val, blobs_val, hhp_val, hraw_val, planV, plannedV, levelsV⟩ :=
      Ingress.convert_root_trace_spec
        (hval_rep.mono ext_m2_332)
        (Deserialize.RepShareVec.mono ext_m2_332 hsh)
        (hrf.mono Ingress.repIxonAddressRef_heapMono₂ ext_m2_332)
        (hrecs.mono Ingress.repIxonAddressRef_heapMono₂ (ext_tbl.trans ext_228_332))
        (hun.mono Deserialize.repUnivPtr_heapMono₂ ext_m2_332)
        (Ingress.RepBinderTreeData.mono ext_228_332 represented)
        (htbl.mono ext_228_332)
        (by simpa using ev369)
    have hsub12 : ∀ cl ∈ cs12, cl ∈ cs_out := fun cl hcl => by rw [hcs]; simp [hcl]
    have hsub260 : ∀ cl ∈ cs260, cl ∈ cs_out := fun cl hcl => by rw [hcs]; simp [hcl]
    have hsub369 : ∀ cl ∈ cs369, cl ∈ cs_out := fun cl hcl => by rw [hcs]; simp [hcl]
    have hno_ax : ∀ ax, c_out.info ≠ .axio ax := fun ax hax => by rw [hc_info] at hax; cases hax
    have hown_out : Ix.Cert.ownerOf (ixAddr a_out) c_out = ixAddr a_out := by
      simp [Ix.Cert.ownerOf, hc_info]
    have hsz_ba : (ByteArray.mk rawList.toArray).size < 4294967296 := by
      simpa only [ByteArray.size, List.size_toArray] using hsz_raw
    exact ⟨ext1.trans (ext_m2_228.trans (ext_ty.trans (ext_eq.trans ext_val))),
      ⟨rawList.toArray⟩, c_out, d_out, hsz_ba,
      Claim.hashed_mono hsub12 hhash, haddr, hde, hexact, hc_info, hdk, hds, hlog,
      hown_out, hno_ax, hlvls32, hv182_eq,
      blobs_ty, blobs_val, tree, v249, m250, m332, cs340, planT, planV,
      hhp_ty.sub hsub260, hhp_val.sub hsub369, built,
      ext1.trans (ext_m2_228.trans ext_ty), ext_eq, ext_val,
      hraw_ty, plannedT, levelsT, ev340, hraw_val, by simpa using plannedV, levelsV⟩

/-- **The semantic conclusion established by an accepted native IxVM `Claim.eval`**
(`validator = 3`, `axioms = none`, `asm = none`) over a valid role table `t` with
witness `(R, envT)`:
* `consistent`: the claimed environment extends `envT`, covers `[input, output]`, and
  has a model in every set theory (`ConsistentReadOver`);
* `outputSafe`: the run loaded a safe standalone `.defn` record at `output`;
* `evalEq`: the stored constants at `input` and `output` agree in level parameters and
  erased/semantically-equal types, satisfy kernel `DefEq env 0 vIn vOut`, yield
  `Ix.DynamicLink.GroundedEval` when monomorphic (`Defn`/`Thm`), and agree semantically
  in the constructed `Ix.Kernel.Model W (claimedEnv env)` for every `SetTheory W`. -/
def EvalSoundConclusion (callsA : List (Call F)) (t : Ix.Kernel.RoleTable)
    (R : Ixon.Env) (envT : Ix.Kernel.Env .anon) (input output : _root_.Address) : Prop :=
  ∃ (E₀ : Ixon.Env) (env : Ix.Kernel.Env .anon),
    LoadedBy callsA E₀ ∧
    (env.consts.map (·.name)).Nodup ∧
    (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
    (∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci) ∧
    (∀ a ∈ [input, output], ∀ a', SeedConstant E₀ a a' →
      ∃ ci, env.find? (Core.keyOf t a') = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci)) ∧
    (∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env))) ∧
    (∃ c_out d_out, recordOf E₀ output = some c_out ∧ c_out.info = .defn d_out ∧
      d_out.kind = .defn ∧ d_out.safety = .safe) ∧
    ∃ (cvIn cvOut : Ix.Kernel.ConstantVal .anon) (vIn vOut : KExpr)
      (hintOut : Ix.Kernel.ReducibilityHint),
      env.find? (Core.keyOf t output) = some (.defnInfo cvOut vOut hintOut) ∧
      ((∃ hintIn, env.find? (Core.keyOf t input) = some (.defnInfo cvIn vIn hintIn)) ∨
        env.find? (Core.keyOf t input) = some (.thmInfo cvIn vIn) ∨
        env.find? (Core.keyOf t input) = some (.axiomInfo cvIn)) ∧
      cvOut.levelParams = cvIn.levelParams ∧
      cvOut.type.eraseMeta = cvIn.type.eraseMeta ∧
      ExprSemEqStrict cvOut.type cvIn.type ∧
      DefEq env 0 vIn vOut ∧
      (cvIn.levelParams = [] →
        ((∃ hintIn, env.find? (Core.keyOf t input) = some (.defnInfo cvIn vIn hintIn)) ∨
          env.find? (Core.keyOf t input) = some (.thmInfo cvIn vIn)) →
        DefEq env 0 (.const (Core.keyOf t input) []) (.const (Core.keyOf t output) []) ∧
        Ix.DynamicLink.GroundedEval env (.const (Core.keyOf t input) [])
          (.const (Core.keyOf t output) []) cvIn.type) ∧
      ∀ (W : Type u) [Ix.Kernel.SetTheory W],
        ∃ M : Ix.Kernel.Model W (claimedEnv env),
          (∀ hintIn, env.find? (Core.keyOf t input) = some (.defnInfo cvIn vIn hintIn) →
            ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
              M.cval (Core.keyOf t input) φ = M.cval (Core.keyOf t output) φ ∧
              Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vIn (M.cval (Core.keyOf t input) φ) ∧
              Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vOut (M.cval (Core.keyOf t input) φ)) ∧
          (env.find? (Core.keyOf t input) = some (.thmInfo cvIn vIn) →
            ∀ φ : Ix.Kernel.LevelParam → Nat,
              M.cval (Core.keyOf t input) φ = M.cval (Core.keyOf t output) φ)

/-- `EvalSoundConclusion` immediately projects to `ConsistentReadOver` on `[input, output]`. -/
theorem EvalSoundConclusion.toConsistentReadOver {callsA : List (Call F)} {t : Ix.Kernel.RoleTable}
    {R : Ixon.Env} {envT : Ix.Kernel.Env .anon} {input output : _root_.Address}
    (h : EvalSoundConclusion.{u} callsA t R envT input output) :
    ConsistentReadOver.{u} callsA t R envT [input, output] := by
  obtain ⟨E₀, env, hload, hnd, hext, hprov, hseeds, hmod, -⟩ := h
  exact ⟨E₀, env, hload, hnd, hext, hprov, hseeds, hmod⟩

/-- Core soundness of `KernelEval::run_eval(rc, input, output, None)` parameterized by
`ScopedCoreFacts` and semantic model witnesses for `claimedEnv env`. -/
private theorem run_eval_sound_core
    {callsA cs_re : List (Call F)} {bAddr input output : _root_.Address}
    {t : Ix.Kernel.RoleTable} {R E₀ E : Ixon.Env} {envT env : Ix.Kernel.Env .anon}
    {x_rc x_in x_out r : SourceValue F} {h h' : Heap F}
    (ht : t.check = .ok ())
    (hb : Bounded callsA)
    (hS : LoadedReads.RunStore callsA E₀)
    (hH : LoadedReads.HashedRecordsStored callsA E₀)
    (hsub_re : ∀ cl ∈ cs_re, cl ∈ callsA)
    (hrun_rec : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c)
    (hrun_blob : ∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs)
    (hgood : Good ⟨E, env, t, some 80⟩ callsA)
    (hc : Core.ScopedCoreFacts (Ctx.stored ⟨E, env, t, some 80⟩))
    (hmod_all : ∀ (W : Type u) [Ix.Kernel.SetTheory W], Nonempty (Ix.Kernel.Model W (claimedEnv env)))
    (hmod_eq : ∀ {kIn kOut : KKey} {cvIn cvOut : Ix.Kernel.ConstantVal .anon} {vIn vOut : KExpr}
      {hintOut : Ix.Kernel.ReducibilityHint},
      env.find? kOut = some (.defnInfo cvOut vOut hintOut) →
      Assembly.NonAuxKey kIn → Assembly.NonAuxKey kOut →
      ExprSemEqStrict cvOut.type cvIn.type → DefEq env 0 vIn vOut →
      ∀ (W : Type u) [Ix.Kernel.SetTheory W],
        ∃ M : Ix.Kernel.Model W (claimedEnv env),
          (∀ hintIn, env.find? kIn = some (.defnInfo cvIn vIn hintIn) →
            ∀ (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → W),
              M.cval kIn φ = M.cval kOut φ ∧
              Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vIn (M.cval kIn φ) ∧
              Ix.Kernel.Denotes M.cval (claimedEnv env) φ ρ vOut (M.cval kIn φ)) ∧
          (env.find? kIn = some (.thmInfo cvIn vIn) →
            ∀ φ : Ix.Kernel.LevelParam → Nat, M.cval kIn φ = M.cval kOut φ))
    (hnd : (env.consts.map (·.name)).Nodup)
    (hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci)
    (hseeds : ∀ a ∈ [input, output], ∀ a', SeedConstant E₀ a a' →
      ∃ ci, env.find? (Core.keyOf t a') = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci))
    (hchk_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Claim.CheckedAtFull callsA bAddr t input) ∧
      (∀ p cb ms k d, c.info = .dPrj p → recordOf E₀ p.block = some cb → cb.info = .muts ms →
        p.idx.toNat = k → ms[k]? = some (.defn d) →
        Claim.MutsMemberCheckedAtFull callsA bAddr t p.block ms k))
    (hchk_out : Claim.CheckedAtFull callsA bAddr t output)
    (hused_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Decl.UsedRefsStored t env c) ∧
      (∀ p cb, c.info = .dPrj p → recordOf E₀ p.block = some cb → Decl.UsedRefsStored t env cb))
    (hused_out : ∀ c, recordOf E₀ output = some c → Decl.UsedRefsStored t env c)
    (hnot_pin_in : ∀ ci, env.find? (Core.keyOf t input) = some ci → ¬ PinnedBasis ci)
    (hrc : Claim.RCLimRep t bAddr (some 80) h x_rc)
    (hin : BaseSeams.addr h x_in input)
    (hout : BaseSeams.addr h x_out output)
    (ev : ObsFn Obs.W "KernelEval::run_eval"
      [x_rc, x_in, x_out, .construct Obs.Names.«Options::Option<&[Field; 32]>» "None" []]
      h r h' cs_re) :
    EvalSoundConclusion.{u} callsA t R envT input output := by
  cases Obs.«KernelEval::run_eval».obs ev with
  | run v1 m2 cs12 v224 m225 cs227 m234 cs244 x_nlvls x_ty x_body v273 m274 cs284
      v311 m312 cs322 m343 v366 m369 cs377 cs406
      ev_rc1 sg1 ev_body ev_out hm343 ev_nf ev_eq hv366 ev_chk_out hcs =>
    subst hv366
    have ext_rc1 : Heap.Extends h m2 := ev_rc1.heap_extends
    have ext_sg1 : Heap.Extends m2 m225 := by
      cases sg1 with
      | None _ _ ev_rct _ => exact ev_rct.heap_extends
      | Some _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ => exact absurd rfl (hne [] rfl)
    have ext_0_225 : Heap.Extends h m225 := ext_rc1.trans ext_sg1
    have hsub_body : ∀ cl ∈ cs244, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_out : ∀ cl ∈ cs284, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_nf : ∀ cl ∈ cs322, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_eq : ∀ cl ∈ cs377, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    -- 1. Extract `eval_body` facts at `input`
    obtain ⟨ext_body, x_nl', x_ty', x_bd', p9, v_ci, m2_b, cs_get, htup_b, ev_get, ext_get_b,
      hsub_get_b, hld_ci, hv_ci_shape, raw_in, c_in, hsz_in, hh_in, hba_in, hde_in, hex_in,
      hnax_in, hlog_in, hown_in⟩ :=
      eval_body_seed_facts hS hH hsub_body (BaseSeams.addr_mono ext_0_225 hin) ev_body
    simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_b
    obtain ⟨rfl, rfl, rfl⟩ := htup_b
    have hsub_get : ∀ cl ∈ cs_get, cl ∈ callsA := fun cl hcl => hsub_body cl (hsub_get_b cl hcl)
    have hrec_in_E0 : recordOf E₀ input = some c_in := by
      have h1 := Claim.recordOf_hashed hS hH (Claim.hashed_mono hsub_body hh_in) hsz_in hde_in hex_in
      rwa [hba_in] at h1
    obtain ⟨a_in, ha_in, hix_in⟩ := BaseSeams.addr_mono ext_0_225 hin
    have hshape_in :
        (∃ d : Ixon.Definition, c_in.info = .defn d) ∨
        (∃ (p : Ixon.DefinitionProj) (x_blk r_mk : SourceValue F) (h₁ h₂ : Heap F)
            (cs_mk : List (Call F)),
            c_in.info = .dPrj p ∧
            BaseSeams.addr h₁ x_blk p.block ∧
            ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x_blk] h₁ r_mk h₂ cs_mk ∧
            (∀ cl ∈ cs_mk, cl ∈ cs_get)) := by
      have hraw_shape : ∃ (raw' : ByteArray) (c' : Ixon.Constant),
          raw'.size < 4294967296 ∧ Hashed cs_get raw' ∧ Address.blake3Pure raw' = ixAddr a_in ∧
          Ixon.deConstant raw' = .ok c' ∧ Ixon.deConstantExact raw' = .ok c' ∧
          ((∃ d : Ixon.Definition, c'.info = .defn d) ∨
           (∃ (p : Ixon.DefinitionProj) (x_blk r_mk : SourceValue F) (h₁ h₂ : Heap F)
              (cs_mk : List (Call F)),
              c'.info = .dPrj p ∧
              BaseSeams.addr h₁ x_blk p.block ∧
              ObsFn Obs.W "KernelCheck::check_block_member_kinds" [x_blk] h₁ r_mk h₂ cs_mk ∧
              (∀ cl ∈ cs_mk, cl ∈ cs_get))) := by
        rcases hv_ci_shape with ⟨w82, w83, hv_eq⟩ | hv_eq | ⟨w196, hv_eq⟩
        · exact get_ci_evalBody_record_shape ha_in ev_get (by rwa [hv_eq] at hld_ci) (Or.inl rfl)
        · exact get_ci_evalBody_record_shape ha_in ev_get (by rwa [hv_eq] at hld_ci) (Or.inr (Or.inl rfl))
        · exact get_ci_evalBody_record_shape ha_in ev_get (by rwa [hv_eq] at hld_ci) (Or.inr (Or.inr rfl))
      obtain ⟨raw', c', _, hh', hba', hde', _, hsh'⟩ := hraw_shape
      have hraw_e := hS.hashed_inj
        (Claim.hashed_mono hsub_body hh_in) (Claim.hashed_mono hsub_get hh')
        (hba_in.trans (hix_in.symm.trans hba'.symm))
      have hc_e : c_in = c' := by
        rw [hraw_e] at hde_in; exact Except.ok.inj (hde_in.symm.trans hde')
      rwa [hc_e]
    -- 2. Extract `eval_output` facts at `output`
    have ext_0_234 : Heap.Extends h m234 := ext_0_225.trans ext_body
    obtain ⟨ext_out, raw_out, c_out, d_out, hsz_out, hh_out, hba_out, hde_out, hex_out,
      hc_out_info, hd_out_kind, hd_out_safe, hlog_out, hown_out, hnax_out,
      hlvls_out_lt, hnlvls_eq,
      blobs_ty, blobs_val, tree_out, v249, m250, m332, cs340, planT_out, planV_out,
      hhp_ty_out, hhp_val_out, hbuilt_out, ext_234_250, ext_250_332, ext_332_274,
      hraw_ty_out, hplanT_out, hlevT_out, ev_ty_eq,
      hraw_val_out, hplanV_out, hlevV_out⟩ :=
      eval_output_seed_facts (BaseSeams.addr_mono ext_0_234 hout) ev_out
    have hrec_out_E0 : recordOf E₀ output = some c_out := by
      have h1 := Claim.recordOf_hashed hS hH (Claim.hashed_mono hsub_out hh_out) hsz_out hde_out hex_out
      rwa [hba_out] at h1
    -- 3. Stored constants in `env` at `input` and `output`
    have hsc_out : SeedConstant E₀ output output :=
      Or.inl ⟨rfl, fun c ms hc hms => by
        rw [hrec_out_E0] at hc; cases Option.some.inj hc; rw [hc_out_info] at hms; cases hms⟩
    obtain ⟨ciOut, hfOut_raw, hprov_out⟩ := hseeds output (by simp) output hsc_out
    have hsc_in : SeedConstant E₀ input input :=
      Or.inl ⟨rfl, fun c ms hc hms => by
        rw [hrec_in_E0] at hc; cases Option.some.inj hc
        rcases hshape_in with ⟨d, hd⟩ | ⟨p, _, _, _, _, _, hp, _⟩
        · rw [hd] at hms; cases hms
        · rw [hp] at hms; cases hms⟩
    obtain ⟨ciIn, hfIn_raw, hprov_in⟩ := hseeds input (by simp) input hsc_in
    -- 4. Context `c := Ctx.stored ⟨E, env, t, some 80⟩`
    let c : ScopedCtx := Ctx.stored ⟨E, env, t, some 80⟩
    have hk_in : c.κ input = Core.keyOf t input :=
      Ctx.stored_key_of_find (c := ⟨E, env, t, some 80⟩) hfIn_raw
    have hk_out : c.κ output = Core.keyOf t output :=
      Ctx.stored_key_of_find (c := ⟨E, env, t, some 80⟩) hfOut_raw
    have hused_c_out : Decl.UsedRefsStored t env c_out := hused_out c_out hrec_out_E0
    -- 5. Canonical readings and annotations for `output` via `checkedAtFull_defn_canon`
    have hrec_out_E0_at : Ix.Cert.recordAt E₀ output = some c_out :=
      (hS.recordOf_eq_recordAt output).symm.trans hrec_out_E0
    obtain ⟨lim_o, tyOut₀, valOut₀, tyOut_c, valOut_c, hty_o_rd, hval_o_rd,
      hty_o_lbb, hty_o_def, hval_o_lbb, hval_o_def, hcan_ty_o, hcan_val_o, _⟩ :=
      LoadedReads.checkedAtFull_defn_canon (order_role := []) ht hb hS hrec_out_E0_at
        hc_out_info hlog_out (by simp) hchk_out hused_c_out
    let zeroGhost : Nat → KExpr := fun _ => .sort .zero
    -- Link `v249` (`output_type`) and `v273` (`expected`) to `tyOut_c` and `valOut_c`
    have hagree_ty_out : Ingress.BlobReadAgreement (readCtx t (fun x => E₀.blobs.get? x)).blob blobs_ty :=
      Ingress.BlobReadAgreement.of_mem fun x bs hm => by
        obtain ⟨hhx, hxa⟩ := hhp_ty_out (x, bs) hm
        have hrun := hS.blobs bs (Claim.hashed_mono hsub_out hhx)
        rwa [hxa] at hrun
    have hagree_val_out : Ingress.BlobReadAgreement (readCtx t (fun x => E₀.blobs.get? x)).blob blobs_val :=
      Ingress.BlobReadAgreement.of_mem fun x bs hm => by
        obtain ⟨hhx, hxa⟩ := hhp_val_out (x, bs) hm
        have hrun := hS.blobs bs (Claim.hashed_mono hsub_out hhx)
        rwa [hxa] at hrun
    have hread_ty_o' : (Ix.Kernel.Reader.MemberReader.mk'
        (readCtx t (fun x => E₀.blobs.get? x)) c_out
        (Ix.Kernel.Reader.recParam (List.range d_out.lvls.toNat))
        (soloSelf t output)).read d_out.typ = .ok tyOut₀ := by
      rw [Assembly.recParam_range]; exact hty_o_rd
    have hread_val_o' : (Ix.Kernel.Reader.MemberReader.mk'
        (readCtx t (fun x => E₀.blobs.get? x)) c_out
        (Ix.Kernel.Reader.recParam (List.range d_out.lvls.toNat))
        (soloSelf t output)).read d_out.value = .ok valOut₀ := by
      rw [Assembly.recParam_range]; exact hval_o_rd
    obtain ⟨tyOut', hann_ty_o', htmExact_ty_o, htr_ty_o⟩ :=
      hraw_ty_out.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
        (ps := List.range d_out.lvls.toNat) (by simp) (by simpa using hlvls_out_lt)
        (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
        hagree_ty_out hread_ty_o' hty_o_lbb hty_o_def
    have htyOut'_eq : tyOut' = tyOut_c := by
      have hap := htr_ty_o planT_out hlevT_out []
      rw [List.append_nil] at hap
      unfold LoadedReads.canonAnn at hcan_ty_o
      rw [LoadedReads.canonTree_eq hbuilt_out, hplanT_out] at hcan_ty_o
      change (Ingress.applyBinderTrace
        (fun level => bmeta (Ingress.invPosLevel (List.range d_out.lvls.toNat) level))
        tyOut₀ planT_out).map Prod.fst = some tyOut_c at hcan_ty_o
      rw [hap] at hcan_ty_o
      exact Option.some.inj hcan_ty_o
    subst tyOut'
    obtain ⟨valOut', hann_val_o', htmExact_val_o, htr_val_o⟩ :=
      hraw_val_out.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
        (ps := List.range d_out.lvls.toNat) (by simp) (by simpa using hlvls_out_lt)
        (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
        hagree_val_out hread_val_o' hval_o_lbb hval_o_def
    have hvalOut'_eq : valOut' = valOut_c := by
      have hap := htr_val_o planV_out hlevV_out []
      rw [List.append_nil] at hap
      unfold LoadedReads.canonAnn at hcan_val_o
      rw [LoadedReads.canonTree_eq hbuilt_out, hplanV_out] at hcan_val_o
      change (Ingress.applyBinderTrace
        (fun level => bmeta (Ingress.invPosLevel (List.range d_out.lvls.toNat) level))
        valOut₀ planV_out).map Prod.fst = some valOut_c at hcan_val_o
      rw [hap] at hcan_val_o
      exact Option.some.inj hcan_val_o
    subst valOut'
    have heT_out : ∀ i, i ∈ exprRefIdxs d_out.typ → i ∈ usedRefIdxs c_out := fun i hi => by
      unfold usedRefIdxs; rw [hc_out_info]; exact List.mem_append_right _ (List.mem_append_left _ hi)
    have heV_out : ∀ i, i ∈ exprRefIdxs d_out.value → i ∈ usedRefIdxs c_out := fun i hi => by
      unfold usedRefIdxs; rw [hc_out_info]; exact List.mem_append_right _ (List.mem_append_right _ hi)
    have htmC_ty_out : TmC c.κ m250 tyOut_c v249 := by
      have h1 := Decl.tmC_stored_of_usedRefs (E₀ := E) (lim := some 80) hraw_ty_out heT_out
        hused_c_out htmExact_ty_o.toTmC
      rwa [Decl.posOf_range] at h1
    have htmC_val_out : TmC c.κ m274 valOut_c v273 := by
      have h1 := Decl.tmC_stored_of_usedRefs (E₀ := E) (lim := some 80) hraw_val_out heV_out
        hused_c_out htmExact_val_o.toTmC
      rwa [Decl.posOf_range] at h1
    -- 6. Connect `tyOut_c` and `valOut_c` to the stored `ciOut` in `env` via `hchk_out` + `hinv.loads.getCI`
    obtain ⟨lim_chk_o, h_pre_o, m_chk_o, _, _, ap_o, ptr_o, v_o, _, cs_ld_o, _,
      _, _, ha_pre_o, _, ev_ld_o, _, hsub_ld_o, hld_o, _, _, _⟩ := hchk_out
    obtain ⟨a_o', ha_o', hix_o'⟩ := ha_pre_o
    have hciOut_ptr : CIPtrRep c.κ m_chk_o ptr_o ciOut := by
      have hkey_o : c.κ (ixAddr a_o') = Core.keyOf t output := by rw [hix_o']; exact hk_out
      have hres_o : c.κ (ixAddr a_o') ≠ unresolvedKey := by rw [hkey_o]; exact Resolved.ne
      have hfind_o : env.find? (c.κ (ixAddr a_o')) = some ciOut := by rw [hkey_o]; exact hfOut_raw
      obtain ⟨ci', hfind', hptr'⟩ := hc.loads.getCI ap_o ptr_o h_pre_o m_chk_o cs_ld_o a_o'
        ev_ld_o trivial hres_o (CoreGood.ofRaw (hgood.sub hsub_ld_o) (fun _ _ => trivial)) ha_o'
      change env.find? (c.κ (ixAddr a_o')) = some ci' at hfind'
      rw [hfind_o] at hfind'
      exact Option.some.inj hfind' ▸ hptr'
    have hciOut_canon : CIPtrRep c.κ m_chk_o ptr_o
        (LoadedReads.defnConst d_out.kind ⟨Core.keyOf t output, List.range d_out.lvls.toNat, tyOut_c⟩
          valOut_c .opaque) := by
      have hnc_ld : ¬ View.HashedCollision { env := E } [] cs_ld_o := (hgood.sub hsub_ld_o).1
      have hrec_out_E : recordOf E (ixAddr a_o') = some c_out := by
        rw [hix_o']
        exact hrun_rec output c_out hrec_out_E0
      have hty_o_E : (exprReader t (fun x => E.blobs.get? x) c_out id
          (soloSelf t (ixAddr a_o'))).read d_out.typ = .ok tyOut₀ := by
        rw [hix_o']
        exact ReaderReads.exprReader_mono hrun_blob hty_o_rd
      have hval_o_E : (exprReader t (fun x => E.blobs.get? x) c_out id
          (soloSelf t (ixAddr a_o'))).read d_out.value = .ok valOut₀ := by
        rw [hix_o']
        exact ReaderReads.exprReader_mono hrun_blob hval_o_rd
      obtain ⟨ty2, val2, hcT2, hcV2, _, _, _, hstored2⟩ :=
        LoadedReads.get_ci_defn_canon ht hnc_ld ha_o' ev_ld_o hrec_out_E hc_out_info hlog_out
          hty_o_E hval_o_E hty_o_lbb hty_o_def hval_o_lbb hval_o_def
      have ht2 : ty2 = tyOut_c := Option.some.inj (hcT2.symm.trans hcan_ty_o)
      have hv2 : val2 = valOut_c := Option.some.inj (hcV2.symm.trans hcan_val_o)
      subst ht2 hv2
      have hres2 := hstored2 env (some 80) hused_c_out .opaque
      rwa [hix_o'] at hres2
    obtain ⟨v_o1, hld_o1, hci_o1⟩ := hciOut_ptr
    obtain ⟨v_o2, hld_o2, hci_o2⟩ := hciOut_canon
    rw [hld_o1] at hld_o2
    have hvo_eq : v_o2 = v_o1 := (Except.ok.inj hld_o2).symm
    simp only [LoadedReads.defnConst, hd_out_kind] at hci_o2
    have hOutDecomp : ∃ (cvOut : Ix.Kernel.ConstantVal .anon) (vOut : KExpr)
        (hintOut : Ix.Kernel.ReducibilityHint) (x_nl_o x_ty_o x_val_o : SourceValue F),
        ciOut = .defnInfo cvOut vOut hintOut ∧
        ValRep c.κ m_chk_o x_nl_o x_ty_o ⟨Core.keyOf t output, List.range d_out.lvls.toNat, tyOut_c⟩ ∧
        TmC c.κ m_chk_o (posOf (List.range d_out.lvls.toNat) valOut_c) x_val_o ∧
        ValRep c.κ m_chk_o x_nl_o x_ty_o cvOut ∧
        TmC c.κ m_chk_o (posOf cvOut.levelParams vOut) x_val_o := by
      cases hci_o2 with
      | defn hv_oc hV_oc =>
        cases hci_o1 with
        | defn hv_o1 hV_o1 =>
          simp only [Value.construct.injEq, List.cons.injEq, and_true] at hvo_eq
          rcases hvo_eq with ⟨_, _, rfl, rfl, rfl, _, _⟩
          exact ⟨_, _, _, _, _, _, rfl, hv_oc, hV_oc, hv_o1, hV_o1⟩
        | axio _ | thm _ _ | opaq _ | quot _ | induct _ | ctor _ | recr _ =>
          simp [kciEnum] at hvo_eq
      | quot _ hk => simp [QuotKindRep] at hk
    obtain ⟨cvOut, vOut, hintOut, x_nl_o, x_ty_o, x_val_o, rfl, hv_oc, hV_oc, hv_o1, hV_o1⟩ :=
      hOutDecomp
    have hlvls_out_eq : cvOut.levelParams = List.range d_out.lvls.toNat := by
      rcases hprov_out with hpin | hkept
      · exact absurd rfl ((pinnedBasis_not_defn_thm hpin).1 cvOut vOut hintOut)
      · obtain ⟨-, ci₀, hr₀, hst₀⟩ := hkept
        obtain ⟨c₀, hc₀, hr₀'⟩ := hr₀
        have hc₀_eq : c₀ = c_out := by
          have hs := ReaderReads.storeOver_left (R := R) hrec_out_E0
          rw [hs] at hc₀; exact (Option.some.inj hc₀).symm
        subst c₀
        rw [hc_out_info] at hr₀'
        obtain ⟨-, ty₀', val₀', _, _, hsh₀⟩ := hr₀'
        simp only [DefnShape, hd_out_kind] at hsh₀
        obtain ⟨_, rfl⟩ := hsh₀
        exact hst₀.1.2.1
    have hty_out_det : ExprSemEqStrict tyOut_c cvOut.type := by
      have h1 := hv_oc.2.2.2 0 zeroGhost
      have h2 := hv_o1.2.2.2 0 zeroGhost
      rw [Decl.posOf_range] at h1
      rw [hlvls_out_eq, Decl.posOf_range] at h2
      exact exprSemEqStrict_of_exprLvEq (tm_depth_zero_hasFvar h1) (tm_noLet h1) (Tm.det h1 h2)
    have hval_out_det : ExprSemEqStrict valOut_c vOut := by
      have h1 := hV_oc 0 zeroGhost
      have h2 := hV_o1 0 zeroGhost
      rw [Decl.posOf_range] at h1
      rw [hlvls_out_eq, Decl.posOf_range] at h2
      exact exprSemEqStrict_of_exprLvEq (tm_depth_zero_hasFvar h1) (tm_noLet h1) (Tm.det h1 h2)
    -- 7. Connect `eval_body` at `input` to `ciIn` in `env` via `hinv.loads.getCI`
    have hciIn_ptr : CIPtrRep c.κ m2_b p9 ciIn := by
      have hkey_i : c.κ (ixAddr a_in) = Core.keyOf t input := by rw [hix_in]; exact hk_in
      have hres_i : c.κ (ixAddr a_in) ≠ unresolvedKey := by rw [hkey_i]; exact Resolved.ne
      have hfind_i : env.find? (c.κ (ixAddr a_in)) = some ciIn := by rw [hkey_i]; exact hfIn_raw
      obtain ⟨ci', hfind', hptr'⟩ := hc.loads.getCI x_in p9 m225 m2_b cs_get a_in ev_get trivial
        hres_i (CoreGood.ofRaw (hgood.sub hsub_get) (fun _ _ => trivial)) ha_in
      change env.find? (c.κ (ixAddr a_in)) = some ci' at hfind'
      rw [hfind_i] at hfind'
      exact Option.some.inj hfind' ▸ hptr'
    obtain ⟨v_i1, hld_i1, hci_i1⟩ := hciIn_ptr
    rw [hld_ci] at hld_i1
    have hvi_eq := Except.ok.inj hld_i1
    subst hvi_eq
    -- Extract `cvIn`, `ValRep`, and `vIn` (with `TmC c.κ m2_b vIn x_body` and exact `tyIn` `TmExact`)
    have hInData : ∃ (cvIn : Ix.Kernel.ConstantVal .anon) (vIn : KExpr),
        ((∃ hintIn, ciIn = .defnInfo cvIn vIn hintIn) ∨
          ciIn = .thmInfo cvIn vIn ∨
          ciIn = .axiomInfo cvIn) ∧
        cvIn.levelParams = List.range d_out.lvls.toNat ∧
        ValRep c.κ m2_b x_nlvls x_ty cvIn ∧
        TmC c.κ m2_b vIn x_body ∧
        cvOut.type.eraseMeta = cvIn.type.eraseMeta := by
      -- First get `ValRep` and the `ciIn` constructor from `hci_i1` + `hv_ci_shape`
      have hvalRep_and_kind : ∃ (cvIn : Ix.Kernel.ConstantVal .anon),
          ValRep c.κ m2_b x_nlvls x_ty cvIn ∧
          ((∃ vIn hintIn, ciIn = .defnInfo cvIn vIn hintIn ∧
              TmC c.κ m2_b (posOf cvIn.levelParams vIn) x_body) ∨
           (∃ vIn, ciIn = .thmInfo cvIn vIn ∧
              TmC c.κ m2_b (posOf cvIn.levelParams vIn) x_body) ∨
           ciIn = .axiomInfo cvIn) := by
        cases hci_i1 with
        | defn hv hV =>
          rcases hv_ci_shape with ⟨_, _, h⟩ | h | ⟨_, h⟩
          · simp only [Value.construct.injEq, List.cons.injEq, and_true] at h
            rcases h with ⟨_, _, rfl, rfl, rfl, _, _⟩
            exact ⟨_, hv, Or.inl ⟨_, _, rfl, hV⟩⟩
          · simp [kciEnum] at h
          · simp [kciEnum] at h
        | thm hv hV =>
          rcases hv_ci_shape with ⟨_, _, h⟩ | h | ⟨_, h⟩
          · simp [kciEnum] at h
          · simp only [Value.construct.injEq, List.cons.injEq, and_true] at h
            rcases h with ⟨_, _, rfl, rfl, rfl⟩
            exact ⟨_, hv, Or.inr (Or.inl ⟨_, rfl, hV⟩)⟩
          · simp [kciEnum] at h
        | opaq hv =>
          rcases hv_ci_shape with ⟨_, _, h⟩ | h | ⟨_, h⟩
          · simp [kciEnum] at h
          · simp [kciEnum] at h
          · simp only [Value.construct.injEq, List.cons.injEq, and_true] at h
            rcases h with ⟨_, _, rfl, rfl, _, _⟩
            exact ⟨_, hv, Or.inr (Or.inr rfl)⟩
        | axio _ | quot _ | induct _ | ctor _ | recr _ =>
          rcases hv_ci_shape with ⟨_, _, h⟩ | h | ⟨_, h⟩ <;> simp [kciEnum] at h
      obtain ⟨cvIn, hvrIn, hkindIn⟩ := hvalRep_and_kind
      have hlen_in_eq : cvIn.levelParams.length = d_out.lvls.toNat := by
        have hfeq : (.field (cvIn.levelParams.length : F) : SourceValue F) =
            .field (d_out.lvls.toNat : F) := hvrIn.1.symm.trans hnlvls_eq
        exact nat_eq_of_field_eq_bounded
          (Nat.lt_trans hvrIn.2.1 (by decide)) (Nat.lt_trans hlvls_out_lt (by decide)) hfeq
      have hlps_in_eq : cvIn.levelParams = List.range d_out.lvls.toNat := by
        rw [← hlen_in_eq]
        rcases hprov_in with hpin | hkept
        · rcases hkindIn with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | rfl
          · exact absurd rfl ((pinnedBasis_not_defn_thm hpin).1 _ _ _)
          · exact absurd rfl ((pinnedBasis_not_defn_thm hpin).2.1 _ _)
          · exact (pinnedBasis_not_defn_thm hpin).2.2 cvIn rfl
        · obtain ⟨-, ci₀, hr₀, hst₀⟩ := hkept
          obtain ⟨c₀, hc₀, hr₀'⟩ := hr₀
          have hc₀_eq : c₀ = c_in := by
            have hs := ReaderReads.storeOver_left (R := R) hrec_in_E0
            rw [hs] at hc₀; exact (Option.some.inj hc₀).symm
          subst c₀
          have hciIn_name : ciIn.toConstantVal = cvIn := by
            rcases hkindIn with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | rfl <;> rfl
          have hlps_ci : ciIn.toConstantVal.levelParams = ci₀.toConstantVal.levelParams :=
            hst₀.1.2.1
          rw [hciIn_name] at hlps_ci
          rcases hshape_in with ⟨d_i, hd_i⟩ | ⟨p_i, _, _, _, _, _, hp_i, _⟩
          · rw [hd_i] at hr₀'
            obtain ⟨-, ty₀', val₀', _, _, hsh₀⟩ := hr₀'
            cases hdk : d_i.kind <;> simp only [DefnShape, hdk] at hsh₀
            · obtain ⟨_, rfl⟩ := hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
            · subst hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
            · subst hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
          · rw [hp_i] at hr₀'
            obtain ⟨cb, ms, d_i, -, ty₀', val₀', _, _, hsh₀⟩ := hr₀'
            cases hdk : d_i.kind <;> simp only [DefnShape, hdk] at hsh₀
            · obtain ⟨_, rfl⟩ := hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
            · subst hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
            · subst hsh₀; rw [hlps_ci]; simp [Ix.Kernel.ConstantInfo.toConstantVal]
      -- Get erased-type equality + `vIn` (including for `Opaque`) from `get_ci_trace_spec` + `checkedAtFull_defn_canon`/`mutsMember_defn_canon`
      obtain ⟨raw_t, c_t, hh_t, hba_t, hex_t, htr_t⟩ := Ingress.get_ci_trace_spec ha_in ev_get
      have hraw_teq := hS.hashed_inj
        (Claim.hashed_mono hsub_body hh_in) (Claim.hashed_mono hsub_get hh_t)
        (hba_in.trans (hix_in.symm.trans hba_t.symm))
      have hc_teq : c_in = c_t := by
        rw [hraw_teq] at hex_in; exact Except.ok.inj (hex_in.symm.trans hex_t)
      subst c_t
      have hty_erase_and_opaq :
          cvOut.type.eraseMeta = cvIn.type.eraseMeta ∧
          (ciIn = .axiomInfo cvIn → ∃ vIn, TmC c.κ m2_b vIn x_body) := by
        have htyOut_er : cvOut.type.eraseMeta = tyOut_c.eraseMeta := by
          rcases hprov_out with hpin | hkept
          · exact absurd rfl ((pinnedBasis_not_defn_thm hpin).1 cvOut vOut hintOut)
          · obtain ⟨-, ci₀, hr₀, hst₀⟩ := hkept
            obtain ⟨c₀, hc₀, hr₀'⟩ := hr₀
            have hc₀_eq : c₀ = c_out := by
              have hs := ReaderReads.storeOver_left (R := R) hrec_out_E0
              rw [hs] at hc₀; exact (Option.some.inj hc₀).symm
            subst c₀
            rw [hc_out_info] at hr₀'
            obtain ⟨-, ty₀', val₀', hty₀', _, hsh₀⟩ := hr₀'
            simp only [DefnShape, hd_out_kind] at hsh₀
            obtain ⟨_, rfl⟩ := hsh₀
            have hty₀_over : (exprReader t (blobOver E₀ R) c_out id
                (soloSelf t output)).read d_out.typ = .ok tyOut₀ :=
              ReaderReads.exprReader_mono (fun a bs hb => ReaderReads.blobOver_left hb) hty_o_rd
            have hty_eq0 : ty₀' = tyOut₀ := by
              rw [hty₀_over] at hty₀'; exact (Except.ok.inj hty₀').symm
            subst ty₀'
            exact annotates_eraseMeta_eq hst₀.1.2.2 hann_ty_o'
        -- Split on standalone `.defn d_in` vs block member `.dPrj p_in`
        rcases hshape_in with ⟨d_in, hd_in⟩ | ⟨p_in, x_blk_i, r_mk_i, h₁_i, h₂_i, cs_mk_i, hp_in, hblk_a_i, ev_mk_i, hsub_mk_i⟩
        · unfold Ingress.GetCITraceResult at htr_t
          rw [hd_in] at htr_t
          obtain ⟨blobs_i, tree_i, v_i', hhp_i, hbuilt_i, hld_i', htr_i⟩ := htr_t
          have hsafe_i : Ix.Kernel.Reader.safetyDecline d_in = none := by
            simpa [InLogic, hd_in] using hlog_in
          have hrecur_i : Ingress.defnRecurAddrs d_in (ixAddr a_in) = [] := by
            have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d_in).mpr hsafe_i
            simp [Ingress.defnRecurAddrs, hf]
          rw [hrecur_i] at htr_i
          obtain ⟨hlvls_i_lt, tyPtr_i, valPtr_i, hint_i, planT_i, planV_i, hv_i_eq,
            rty_i, rval_i, hpT_i, hpV_i, hlT_i, hlV_i⟩ := htr_i
          rw [hld_ci] at hld_i'
          have hv_eq_i := Except.ok.inj hld_i'
          rw [hv_i_eq] at hv_eq_i
          have hptrs_i : tyPtr_i = x_ty ∧ valPtr_i = x_body := by
            cases hk_di : d_in.kind <;> simp only [Ingress.defnValShape, hk_di] at hv_eq_i <;>
              rcases hv_ci_shape with ⟨_, _, hsh⟩ | hsh | ⟨_, hsh⟩ <;>
              rw [hsh] at hv_eq_i <;> simp [kciEnum] at hv_eq_i
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.1.symm⟩
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.1.symm⟩
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hptrs_i
          have hrec_in_at : Ix.Cert.recordAt E₀ input = some c_in :=
            (hS.recordOf_eq_recordAt input).symm.trans hrec_in_E0
          have hchk_i := (hchk_in c_in hrec_in_E0).1 d_in hd_in
          have hused_i := (hused_in c_in hrec_in_E0).1 d_in hd_in
          obtain ⟨_, tyIn₀, valIn₀, tyIn_c, valIn_c, hty_i_rd, hval_i_rd,
            hty_i_lbb, hty_i_def, hval_i_lbb, hval_i_def, _, _, _⟩ :=
            LoadedReads.checkedAtFull_defn_canon (order_role := []) ht hb hS hrec_in_at
              hd_in hlog_in (by simp) hchk_i hused_i
          have hagree_i : Ingress.BlobReadAgreement
              (readCtx t (fun x => E₀.blobs.get? x)).blob blobs_i :=
            Ingress.BlobReadAgreement.of_mem fun x bs hm => by
              obtain ⟨hhx, hxa⟩ := hhp_i (x, bs) hm
              have hrun := hS.blobs bs (Claim.hashed_mono hsub_get hhx)
              rwa [hxa] at hrun
          have hread_ty_i' : (Ix.Kernel.Reader.MemberReader.mk'
              (readCtx t (fun x => E₀.blobs.get? x)) c_in
              (Ix.Kernel.Reader.recParam (List.range d_in.lvls.toNat))
              (soloSelf t input)).read d_in.typ = .ok tyIn₀ := by
            rw [Assembly.recParam_range]; exact hty_i_rd
          have hread_val_i' : (Ix.Kernel.Reader.MemberReader.mk'
              (readCtx t (fun x => E₀.blobs.get? x)) c_in
              (Ix.Kernel.Reader.recParam (List.range d_in.lvls.toNat))
              (soloSelf t input)).read d_in.value = .ok valIn₀ := by
            rw [Assembly.recParam_range]; exact hval_i_rd
          obtain ⟨tyIn', hann_ty_i', htmExact_ty_i, _⟩ :=
            rty_i.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
              (ps := List.range d_in.lvls.toNat) (by simp) (by simpa using hlvls_i_lt)
              (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
              hagree_i hread_ty_i' hty_i_lbb hty_i_def
          obtain ⟨valIn', _, htmExact_val_i, _⟩ :=
            rval_i.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
              (ps := List.range d_in.lvls.toNat) (by simp) (by simpa using hlvls_i_lt)
              (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
              hagree_i hread_val_i' hval_i_lbb hval_i_def
          have hty_exact_eq : tyOut_c = tyIn' := by
            have h1 := htmExact_ty_o 0 zeroGhost
            have h2 := (htmExact_ty_i 0 zeroGhost).mono (ext_get_b.trans ext_234_250)
            rw [Decl.posOf_range] at h1 h2
            exact Decl.kexpr_struct_eq_one h1 h2 ev_ty_eq
          have htyIn_er : cvIn.type.eraseMeta = tyIn'.eraseMeta := by
            rcases hprov_in with hpin | hkept
            · exact absurd hpin (hnot_pin_in ciIn hfIn_raw)
            · obtain ⟨-, ci₀, hr₀, hst₀⟩ := hkept
              obtain ⟨c₀, hc₀, hr₀'⟩ := hr₀
              have hc₀_eq : c₀ = c_in := by
                have hs := ReaderReads.storeOver_left (R := R) hrec_in_E0
                rw [hs] at hc₀; exact (Option.some.inj hc₀).symm
              subst c₀
              rw [hd_in] at hr₀'
              obtain ⟨-, ty₀', val₀', hty₀', _, hsh₀⟩ := hr₀'
              have hty₀_over : (exprReader t (blobOver E₀ R) c_in id
                  (soloSelf t input)).read d_in.typ = .ok tyIn₀ :=
                ReaderReads.exprReader_mono (fun a bs hb => ReaderReads.blobOver_left hb) hty_i_rd
              have hty_eq0 : ty₀' = tyIn₀ := by
                rw [hty₀_over] at hty₀'; exact (Except.ok.inj hty₀').symm
              subst ty₀'
              have ha1 : Annotates cvIn.type tyIn₀ := by
                have hci_ty : ciIn.toConstantVal.type = cvIn.type := by
                  rcases hkindIn with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | rfl <;> rfl
                have hci0_ty : ci₀.toConstantVal.type = tyIn₀ := by
                  cases hk_di : d_in.kind <;> simp only [DefnShape, hk_di] at hsh₀
                  · obtain ⟨_, rfl⟩ := hsh₀; rfl
                  · subst hsh₀; rfl
                  · subst hsh₀; rfl
                rw [← hci_ty, ← hci0_ty]; exact hst₀.1.2.2
              exact annotates_eraseMeta_eq ha1 hann_ty_i'
          refine ⟨by rw [htyOut_er, htyIn_er, hty_exact_eq], fun _ => ?_⟩
          have heV_i : ∀ i, i ∈ exprRefIdxs d_in.value → i ∈ usedRefIdxs c_in := fun i hi => by
            unfold usedRefIdxs; rw [hd_in]; exact List.mem_append_right _ (List.mem_append_right _ hi)
          have htmC_vi := Decl.tmC_stored_of_usedRefs (E₀ := E) (lim := some 80) rval_i heV_i
            hused_i htmExact_val_i.toTmC
          rw [Decl.posOf_range] at htmC_vi
          exact ⟨valIn', htmC_vi⟩
        · -- `.dPrj p_in` case (definition/theorem/opaque member of a mutual block)
          unfold Ingress.GetCITraceResult at htr_t
          rw [hp_in] at htr_t
          obtain ⟨_, blkBytes_i, cb_i, ms_i, d_in, blobs_i, tree_i, v_i',
            hh_blk_i, hba_blk_i, hex_blk_i, hmuts_i, hget_d_i, hhp_i, hbuilt_i,
            hld_i', htr_i⟩ := htr_t
          obtain ⟨blkRaw_i, cb_i', hsz_blk_i, hh_blk_i', hba_blk_i', hde_blk_i', hex_blk_i'⟩ :=
            check_block_member_kinds_load hblk_a_i ev_mk_i
          have hblk_raw_i_eq : blkRaw_i = blkBytes_i :=
            hS.hashed_inj
              (Claim.hashed_mono (fun cl hcl => hsub_get cl (hsub_mk_i cl hcl)) hh_blk_i')
              (Claim.hashed_mono hsub_get hh_blk_i)
              (hba_blk_i'.trans hba_blk_i.symm)
          have hcb_i_eq : cb_i' = cb_i := by
            rw [hblk_raw_i_eq, hex_blk_i] at hex_blk_i'
            exact (Except.ok.inj hex_blk_i').symm
          subst blkRaw_i cb_i
          have hrec_blk_E0 : recordOf E₀ p_in.block = some cb_i' := by
            have h1 := Claim.recordOf_hashed hS hH
              (Claim.hashed_mono hsub_get hh_blk_i) hsz_blk_i hde_blk_i' hex_blk_i
            rwa [hba_blk_i] at h1
          have hrec_blk_at : Ix.Cert.recordAt E₀ p_in.block = some cb_i' :=
            (hS.recordOf_eq_recordAt p_in.block).symm.trans hrec_blk_E0
          have hlog_cb_i : InLogic cb_i' := by
            rcases hown_in with hown_eq | ⟨rawB, cb', _, hhB, hbaB, hdeB, hexB, hlogB⟩
            · simp [Ix.Cert.ownerOf, hp_in] at hown_eq
              rw [hown_eq, hrec_in_E0] at hrec_blk_E0
              have hcc := Option.some.inj hrec_blk_E0
              subst hcc; exact hlog_in
            · simp [Ix.Cert.ownerOf, hp_in] at hbaB
              have hrawB_eq := hS.hashed_inj
                (Claim.hashed_mono hsub_get hh_blk_i) (Claim.hashed_mono hsub_body hhB)
                (hba_blk_i.trans hbaB.symm)
              rw [hrawB_eq, hexB] at hex_blk_i
              have hcc := Except.ok.inj hex_blk_i
              subst hcc; exact hlogB
          have hmem_d_i : Ixon.MutConst.defn d_in ∈ ms_i.toList := List.mem_of_getElem? hget_d_i
          have hsafe_i : Ix.Kernel.Reader.safetyDecline d_in = none := by
            have hl := hlog_cb_i
            unfold InLogic at hl; rw [hmuts_i] at hl
            exact hl (.defn d_in) hmem_d_i
          have hrecur_i : Ingress.defnMemberRecurAddrs d_in p_in.block ms_i.toList = [] := by
            have hf := (Ingress.defnIsUnsafeCI_eq_false_iff d_in).mpr hsafe_i
            simp [Ingress.defnMemberRecurAddrs, hf]
          rw [hrecur_i] at htr_i
          obtain ⟨hlvls_i_lt, tyPtr_i, valPtr_i, hint_i, planT_i, planV_i, hv_i_eq,
            rty_i, rval_i, hpT_i, hpV_i, hlT_i, hlV_i⟩ := htr_i
          rw [hld_ci] at hld_i'
          have hv_eq_i := Except.ok.inj hld_i'
          rw [hv_i_eq] at hv_eq_i
          have hptrs_i : tyPtr_i = x_ty ∧ valPtr_i = x_body := by
            cases hk_di : d_in.kind <;> simp only [Ingress.defnValShape, hk_di] at hv_eq_i <;>
              rcases hv_ci_shape with ⟨_, _, hsh⟩ | hsh | ⟨_, hsh⟩ <;>
              rw [hsh] at hv_eq_i <;> simp [kciEnum] at hv_eq_i
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.1.symm⟩
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.1.symm⟩
            · exact ⟨hv_eq_i.2.1.symm, hv_eq_i.2.2.symm⟩
          obtain ⟨rfl, rfl⟩ := hptrs_i
          have hk_arr : ms_i[p_in.idx.toNat]? = some (.defn d_in) := by
            rwa [← Array.getElem?_toList]
          have hchk_i := (hchk_in c_in hrec_in_E0).2 p_in cb_i' ms_i p_in.idx.toNat d_in
            hp_in hrec_blk_E0 hmuts_i rfl hk_arr
          have hused_i := (hused_in c_in hrec_in_E0).2 p_in cb_i' hp_in hrec_blk_E0
          obtain ⟨_, tyIn₀, valIn₀, tyIn_c, valIn_c, hty_i_rd, hval_i_rd,
            hty_i_lbb, hty_i_def, hval_i_lbb, hval_i_def, _, _, _⟩ :=
            LoadedReads.mutsMember_defn_canon (order_role := []) ht hb hS hH
              hrec_blk_at hmuts_i hk_arr hlog_cb_i (by simp) hchk_i hused_i
          have hagree_i : Ingress.BlobReadAgreement
              (readCtx t (fun x => E₀.blobs.get? x)).blob blobs_i :=
            Ingress.BlobReadAgreement.of_mem fun x bs hm => by
              obtain ⟨hhx, hxa⟩ := hhp_i (x, bs) hm
              have hrun := hS.blobs bs (Claim.hashed_mono hsub_get hhx)
              rwa [hxa] at hrun
          have hread_ty_i' : (Ix.Kernel.Reader.MemberReader.mk'
              (readCtx t (fun x => E₀.blobs.get? x)) cb_i'
              (Ix.Kernel.Reader.recParam (List.range d_in.lvls.toNat))
              (blockSelf t p_in.block ms_i)).read d_in.typ = .ok tyIn₀ := by
            rw [Assembly.recParam_range]; exact hty_i_rd
          have hread_val_i' : (Ix.Kernel.Reader.MemberReader.mk'
              (readCtx t (fun x => E₀.blobs.get? x)) cb_i'
              (Ix.Kernel.Reader.recParam (List.range d_in.lvls.toNat))
              (blockSelf t p_in.block ms_i)).read d_in.value = .ok valIn₀ := by
            rw [Assembly.recParam_range]; exact hval_i_rd
          obtain ⟨tyIn', hann_ty_i', htmExact_ty_i, _⟩ :=
            rty_i.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
              (ps := List.range d_in.lvls.toNat) (by simp) (by simpa using hlvls_i_lt)
              (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
              hagree_i hread_ty_i' hty_i_lbb hty_i_def
          obtain ⟨valIn', _, htmExact_val_i, _⟩ :=
            rval_i.toTmCExactTrace_of_blobAgreement (recurAddrs := []) (κ := Core.keyOf t)
              (ps := List.range d_in.lvls.toNat) (by simp) (by simpa using hlvls_i_lt)
              (LoadedReads.readCtx_keyAt_inv ht _) (fun _ _ _ _ hx => by simp at hx)
              hagree_i hread_val_i' hval_i_lbb hval_i_def
          have hty_exact_eq : tyOut_c = tyIn' := by
            have h1 := htmExact_ty_o 0 zeroGhost
            have h2 := (htmExact_ty_i 0 zeroGhost).mono (ext_get_b.trans ext_234_250)
            rw [Decl.posOf_range] at h1 h2
            exact Decl.kexpr_struct_eq_one h1 h2 ev_ty_eq
          have htyIn_er : cvIn.type.eraseMeta = tyIn'.eraseMeta := by
            rcases hprov_in with hpin | hkept
            · exact absurd hpin (hnot_pin_in ciIn hfIn_raw)
            · obtain ⟨-, ci₀, hr₀, hst₀⟩ := hkept
              obtain ⟨c₀, hc₀, hr₀'⟩ := hr₀
              have hc₀_eq : c₀ = c_in := by
                have hs := ReaderReads.storeOver_left (R := R) hrec_in_E0
                rw [hs] at hc₀; exact (Option.some.inj hc₀).symm
              subst c₀
              rw [hp_in] at hr₀'
              obtain ⟨cb', ms', d', ⟨hcb', hmuts', hget', _, _, _⟩, ty₀', val₀', hty₀', _, hsh₀⟩ := hr₀'
              have hcb_eq : cb' = cb_i' := by
                have hs := ReaderReads.storeOver_left (R := R) hrec_blk_E0
                rw [hs] at hcb'; exact (Option.some.inj hcb').symm
              subst cb'
              have hms_eq : ms' = ms_i := Ixon.ConstantInfo.muts.inj (hmuts'.symm.trans hmuts_i)
              subst ms'
              have hd_eq : d' = d_in :=
                Ixon.MutConst.defn.inj (Option.some.inj (hget'.symm.trans hk_arr))
              subst d'
              have hty₀_over : (exprReader t (blobOver E₀ R) cb_i' id
                  (blockSelf t p_in.block ms_i)).read d_in.typ = .ok tyIn₀ :=
                ReaderReads.exprReader_mono (fun a bs hb => ReaderReads.blobOver_left hb) hty_i_rd
              have hty_eq0 : ty₀' = tyIn₀ := by
                rw [hty₀_over] at hty₀'; exact (Except.ok.inj hty₀').symm
              subst ty₀'
              have ha1 : Annotates cvIn.type tyIn₀ := by
                have hci_ty : ciIn.toConstantVal.type = cvIn.type := by
                  rcases hkindIn with ⟨_, _, rfl, _⟩ | ⟨_, rfl, _⟩ | rfl <;> rfl
                have hci0_ty : ci₀.toConstantVal.type = tyIn₀ := by
                  cases hk_di : d_in.kind <;> simp only [DefnShape, hk_di] at hsh₀
                  · obtain ⟨_, rfl⟩ := hsh₀; rfl
                  · subst hsh₀; rfl
                  · subst hsh₀; rfl
                rw [← hci_ty, ← hci0_ty]; exact hst₀.1.2.2
              exact annotates_eraseMeta_eq ha1 hann_ty_i'
          refine ⟨by rw [htyOut_er, htyIn_er, hty_exact_eq], fun _ => ?_⟩
          have heV_i : ∀ i, i ∈ exprRefIdxs d_in.value → i ∈ usedRefIdxs cb_i' := fun i hi => by
            unfold usedRefIdxs; rw [hmuts_i]
            exact List.mem_append_right _
              (List.mem_flatMap.mpr ⟨.defn d_in, hmem_d_i, List.mem_append_right _ hi⟩)
          have htmC_vi := Decl.tmC_stored_of_usedRefs (E₀ := E) (lim := some 80) rval_i heV_i
            hused_i htmExact_val_i.toTmC
          rw [Decl.posOf_range] at htmC_vi
          exact ⟨valIn', htmC_vi⟩
      rcases hkindIn with ⟨vIn, hintIn, hci_eq, hV⟩ | ⟨vIn, hci_eq, hV⟩ | hci_eq
      · rw [hlps_in_eq, Decl.posOf_range] at hV
        exact ⟨cvIn, vIn, Or.inl ⟨hintIn, hci_eq⟩, hlps_in_eq, hvrIn, hV,
          hty_erase_and_opaq.1⟩
      · rw [hlps_in_eq, Decl.posOf_range] at hV
        exact ⟨cvIn, vIn, Or.inr (Or.inl hci_eq), hlps_in_eq, hvrIn, hV,
          hty_erase_and_opaq.1⟩
      · obtain ⟨vIn, hV⟩ := hty_erase_and_opaq.2 hci_eq
        exact ⟨cvIn, vIn, Or.inr (Or.inr hci_eq), hlps_in_eq, hvrIn, hV,
          hty_erase_and_opaq.1⟩
    obtain ⟨cvIn, vIn, hciIn_cases, hlps_in_eq, hvrIn, htmC_vIn, hty_erase_eq⟩ := hInData
    -- 8. Type semantic equality `ExprSemEqStrict cvOut.type cvIn.type`
    have hty_sem_eq : ExprSemEqStrict cvOut.type cvIn.type := by
      have h1 := htmC_ty_out 0 zeroGhost
      have h2 := (hvrIn.2.2.2 0 zeroGhost).mono (ext_get_b.trans ext_234_250)
      rw [hlps_in_eq, Decl.posOf_range] at h2
      have hsem_raw := Decl.kexpr_struct_eq_tm_one h1 h2 ev_ty_eq
      have hsem_strict := exprSemEqStrict_of_closed (tm_depth_zero_hasFvar h1) (tm_noLet h1) hsem_raw
      exact hty_out_det.symm.trans hsem_strict
    -- 9. Run `eval_nf_sound` on `ev_nf` and bridge to `vOut` via `kexpr_struct_eq` + `hval_out_det`!
    have ext_274_343 : Heap.Extends m274 m343 := by rw [hm343]; exact Heap.Extends.snoc m274 _
    have ext_m2_343 : Heap.Extends m2_b m343 := ext_get_b.trans (ext_out.trans ext_274_343)
    have ext_0_343 : Heap.Extends h m343 := ext_0_234.trans (ext_out.trans ext_274_343)
    have hrc_343 : c.rc m343 x_rc := (hrc.mono ext_0_343).toRCRep
    have hcell_nil : m343[m274.length]? =
        some (.construct kexprListEnum "Nil" []) := by
      rw [hm343]; simp [kexprListEnum, Obs.Names.«Lists::Node<&KernelTypes::KExprNode>»]
    have htypes_343 : c.types zeroGhost m343 0
        (.ptr (.enum Obs.Names.«Lists::Node<&KernelTypes::KExprNode>») m274.length) :=
      ⟨TypesRep.nil hcell_nil, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
    have hgood_nf : CoreGood c cs322 :=
      CoreGood.ofRaw (hgood.sub hsub_nf) (fun _ _ => trivial)
    obtain ⟨ext_nf, E_nf, hE_nf, _, hdefAll⟩ :=
      eval_nf_sound c hc ev_nf hgood_nf hrc_343 htypes_343
        ((htmC_vIn 0 zeroGhost).mono ext_m2_343)
    have htm_v273_312 : c.tm 0 zeroGhost m312 valOut_c v273 :=
      (htmC_val_out 0 zeroGhost).mono (ext_274_343.trans ext_nf)
    have hsem_nf_raw : ExprSemEq E_nf valOut_c :=
      Decl.kexpr_struct_eq_tm_one hE_nf htm_v273_312 ev_eq
    have hsem_nf_strict : ExprSemEqStrict E_nf valOut_c :=
      exprSemEqStrict_of_closed (tm_depth_zero_hasFvar hE_nf) (tm_noLet hE_nf) hsem_nf_raw
    have hdef_vIn_vOut : DefEq env 0 vIn vOut :=
      hdefAll vOut (hsem_nf_strict.trans hval_out_det)
    -- 10. Assemble `EvalSoundConclusion` (including `GroundedEval` and `Ix.Kernel.Model` equality!)
    have hfIn_cases : (∃ hintIn, env.find? (Core.keyOf t input) = some (.defnInfo cvIn vIn hintIn)) ∨
        env.find? (Core.keyOf t input) = some (.thmInfo cvIn vIn) ∨
        env.find? (Core.keyOf t input) = some (.axiomInfo cvIn) := by
      rcases hciIn_cases with ⟨hintIn, rfl⟩ | rfl | rfl
      · exact Or.inl ⟨hintIn, hfIn_raw⟩
      · exact Or.inr (Or.inl hfIn_raw)
      · exact Or.inr (Or.inr hfIn_raw)
    have hmod_eq' := hmod_eq hfOut_raw
      (Typing.keyOf_nonAux t input) (Typing.keyOf_nonAux t output) hty_sem_eq hdef_vIn_vOut
    refine ⟨E₀, env, hS.loaded, hnd, hextT, hprov, hseeds, hmod_all,
      ⟨c_out, d_out, hrec_out_E0, hc_out_info, hd_out_kind, hd_out_safe⟩,
      cvIn, cvOut, vIn, vOut, hintOut, hfOut_raw, hfIn_cases,
      hlvls_out_eq.trans hlps_in_eq.symm, hty_erase_eq, hty_sem_eq, hdef_vIn_vOut,
      ?_, hmod_eq'⟩
    · intro hlps0 hkind_dt
      have hlpsOut0 : cvOut.levelParams = [] := (hlvls_out_eq.trans hlps_in_eq.symm).trans hlps0
      rcases hkind_dt with ⟨hintIn, hfIn_d⟩ | hfIn_t
      · exact groundedEval_of_eval_defn hfIn_d hfOut_raw hlps0 hlpsOut0 hty_sem_eq hdef_vIn_vOut
      · exact groundedEval_of_eval_thm hfIn_t hfOut_raw hlps0 hlpsOut0
          (hc.env.thmTyped (Core.keyOf t input) cvIn vIn hfIn_t) hty_sem_eq hdef_vIn_vOut

/-- **Soundness of `KernelEval::run_eval(rc, input, output, None)`** in a folded environment
`env` carrying `UniformEnvInv` and `ScopedCoreFacts`: produces `EvalSoundConclusion` with
kernel `DefEq env 0 vIn vOut`, erased-type agreement, monomorphic `GroundedEval`, and
semantic model equality in every `SetTheory W`. -/
theorem run_eval_sound
    {callsA cs_re : List (Call F)} {bAddr input output : _root_.Address}
    {t : Ix.Kernel.RoleTable} {R E₀ E : Ixon.Env} {envT env : Ix.Kernel.Env .anon}
    {x_rc x_in x_out r : SourceValue F} {h h' : Heap F}
    (ht : t.check = .ok ())
    (hb : Bounded callsA)
    (hS : LoadedReads.RunStore callsA E₀)
    (hH : LoadedReads.HashedRecordsStored callsA E₀)
    (hsub_re : ∀ cl ∈ cs_re, cl ∈ callsA)
    (hrun_rec : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c)
    (hrun_blob : ∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs)
    (hgood : Good ⟨E, env, t, some 80⟩ callsA)
    (hinv : IxVM_A.Ordinary.UniformEnvInv.{u} t env)
    (hc : Core.ScopedCoreFacts (Ctx.stored ⟨E, env, t, some 80⟩))
    (hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts)
    (hprov : ∀ ci ∈ (claimedEnv env).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci)
    (hseeds : ∀ a ∈ [input, output], ∀ a', SeedConstant E₀ a a' →
      ∃ ci, env.find? (Core.keyOf t a') = some ci ∧
        (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci))
    (hchk_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Claim.CheckedAtFull callsA bAddr t input) ∧
      (∀ p cb ms k d, c.info = .dPrj p → recordOf E₀ p.block = some cb → cb.info = .muts ms →
        p.idx.toNat = k → ms[k]? = some (.defn d) →
        Claim.MutsMemberCheckedAtFull callsA bAddr t p.block ms k))
    (hchk_out : Claim.CheckedAtFull callsA bAddr t output)
    (hused_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Decl.UsedRefsStored t env c) ∧
      (∀ p cb, c.info = .dPrj p → recordOf E₀ p.block = some cb → Decl.UsedRefsStored t env cb))
    (hused_out : ∀ c, recordOf E₀ output = some c → Decl.UsedRefsStored t env c)
    (hnot_pin_in : ∀ ci, env.find? (Core.keyOf t input) = some ci → ¬ PinnedBasis ci)
    (hrc : Claim.RCLimRep t bAddr (some 80) h x_rc)
    (hin : BaseSeams.addr h x_in input)
    (hout : BaseSeams.addr h x_out output)
    (ev : ObsFn Obs.W "KernelEval::run_eval"
      [x_rc, x_in, x_out, .construct Obs.Names.«Options::Option<&[Field; 32]>» "None" []]
      h r h' cs_re) :
    EvalSoundConclusion.{u} callsA t R envT input output :=
  run_eval_sound_core ht hb hS hH hsub_re hrun_rec hrun_blob hgood hc hinv.model
    (fun hfOut _ _ hty hdef => model_eval_eq_of_uniformInv hinv hfOut hty hdef)
    hinv.nodup hextT hprov hseeds hchk_in hchk_out hused_in hused_out hnot_pin_in
    hrc hin hout ev

/-! ## Section 5: `IxVM::verify_claim` decoding, walk extraction, and family fold with `PrefixInv` -/

/-- An evaluation claim in scope for the native unconditional validator-3 soundness theorem:
`Claim.eval ctx input output none` with a validated binding (`bindingAssumed = false`),
non-class context (`literalClass = false`), no user axioms (`axioms = none`), and no
assumed dependencies (`assumptions = none`). -/
def InScopeEval : Ix.Claim → Prop
  | .eval ctx _ _ asm =>
    ctx.bindingAssumed = false ∧ ctx.literalClass = false ∧ ctx.axioms = none ∧ asm = none
  | _ => False

private theorem es_blake3Pure_hash_size (b : ByteArray) :
    (Address.blake3Pure b).hash.size = 32 := by
  cases b with
  | mk arr =>
    have h := Ingress.blake3Pure_eq arr.toList
    simp only [Array.toArray_toList] at h
    rw [h]
    exact (Blake3.Pure.digest arr.toList).size_toArray

set_option linter.unusedSimpArgs false in
private theorem es_getScope_ok_inv {variant : UInt64} {bs : List UInt8} {i : Nat}
    {fmt valByte : UInt8}
    (h1 : Ixon.getU8 { idx := i, bytes := ⟨bs.toArray⟩ } =
      .ok fmt { idx := i + 1, bytes := ⟨bs.toArray⟩ })
    (h2 : Ixon.getU8 { idx := i + 1, bytes := ⟨bs.toArray⟩ } =
      .ok valByte { idx := i + 2, bytes := ⟨bs.toArray⟩ })
    {w : UInt8} {st : Ixon.GetState}
    (hok : Ix.Claim.getScope variant { idx := i, bytes := ⟨bs.toArray⟩ } = .ok w st) :
    w = valByte ∧ st = { idx := i + 2, bytes := ⟨bs.toArray⟩ } := by
  unfold Ix.Claim.getScope at hok
  simp only [bind, EStateM.bind, pure, EStateM.pure, h1] at hok
  by_cases hfmt : (fmt == Ixon.Env.OBJECT_FORMAT) = true
  case neg =>
    simp [hfmt, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hfmt, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure, h2] at hok
  by_cases hc1 : (valByte == Ix.Claim.validatorForVariant variant) = true
  · simp only [hc1, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc2 : (valByte == Ix.Claim.VALIDATOR_ERASED_LEAN_ASSUMED &&
      Ix.Claim.variantMayAssume variant) = true
  · simp only [hc2, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc3 : (valByte == Ix.Claim.VALIDATOR_ERASED_LEAN_CLASS &&
      variant == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) = true
  · simp only [hc3, ↓reduceIte] at hok
    obtain ⟨hw, hst⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    exact ⟨hw.symm, hst⟩
  simp only [hc3, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc4 : (Ix.Claim.validatorForVariant variant == Ix.Claim.VALIDATOR_ERASED_LEAN &&
      valByte == Ix.Claim.VALIDATOR_ERASED_LEAN_RETIRED) = true
  · simp [hc4, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc5 : (Ix.Claim.validatorForVariant variant == Ix.Claim.VALIDATOR_COMPILE_V2 &&
      valByte == Ix.Claim.VALIDATOR_COMPILE_V1_RETIRED) = true
  · simp [hc5, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc5, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc6 : (valByte == Ix.Claim.VALIDATOR_RESOURCE_RETIRED) = true
  · simp [hc6, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  simp only [hc6, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hc7 : (valByte == Ix.Claim.VALIDATOR_ERASED_LEAN_MODES_RESERVED ||
      valByte == Ix.Claim.VALIDATOR_COMPILE_V3_RESERVED) = true
  · simp [hc7, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok
  · simp [hc7, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok

private theorem es_getPayload_eval_variant {variant : UInt64} {valByte : UInt8}
    {s : Ixon.GetState} {ctx : Ix.ClaimContext} {input output : _root_.Address}
    {asm : Option _root_.Address} {st : Ixon.GetState}
    (hok : Ix.Claim.getPayload variant valByte s = .ok (.eval ctx input output asm) st) :
    variant = 3 := by
  unfold Ix.Claim.getPayload at hok
  by_cases hv3 : (variant == Ix.Claim.VARIANT_EVAL_CLAIM) = true
  · exact beq_iff_eq.mp hv3
  simp only [hv3, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv4 : (variant == Ix.Claim.VARIANT_CHECK_CLAIM) = true
  · simp only [hv4, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv4, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv5 : (variant == Ix.Claim.VARIANT_CHECK_ENV_CLAIM) = true
  · simp only [hv5, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv5, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv6 : (variant == Ix.Claim.VARIANT_REVEAL_CLAIM) = true
  · simp only [hv6, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv6, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv7 : (variant == Ix.Claim.VARIANT_CONTAINS_CLAIM) = true
  · simp only [hv7, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv7, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv8 : (variant == Ix.Claim.VARIANT_CATALOG_CLAIM) = true
  · simp only [hv8, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv8, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv10 : (variant == Ix.Claim.VARIANT_BINDING_CLAIM) = true
  · simp only [hv10, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv10, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv13 : (variant == Ix.Claim.VARIANT_COMPILE_CLAIM) = true
  · simp only [hv13, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp only [hv13, Bool.false_eq_true, ↓reduceIte] at hok
  by_cases hv19 : (variant == Ix.Claim.VARIANT_ELAB_CLAIM) = true
  · simp only [hv19, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hok
    rcases Ixon.Verify.TagN.bind_ok_inv hok with ⟨_, _, _, hok⟩
    obtain ⟨hc, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok
    cases hc
  simp [hv19, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hok

set_option linter.unusedSimpArgs false in
/-- **`IxVM::verify_claim` on an in-scope `Claim.eval` (`0xE3`, validator `3`, `axioms = none`,
`asm = none`)**: either the run hashed a BLAKE3 collision with the claim bytes, table bytes, or
committed footprint, or it loaded the role context at limit `some 80` and invoked
`KernelEval::run_eval(rc, input, output, None)`. -/
theorem verify_claim_decode_eval_spec
    {d : Digest} {value : SourceValue F} {heap : Heap F} {calls : List (Call F)}
    (ev : ObsFn Obs.W verifyClaim [digestValue d] [] value heap calls)
    {bytes : ByteArray} {ctx : Ix.ClaimContext} {input output : _root_.Address}
    (hde : Ix.Claim.de bytes = .ok (.eval ctx input output none))
    (hpack : packDigest (Address.blake3Pure bytes) = d)
    (hax : ctx.axioms = none)
    {V : View} {tb : ByteArray} {t : Ix.Kernel.RoleTable}
    (hadm : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t) :
    V.HashedCollision (bytes :: tb :: committedFootprint) calls ∨
    ∃ (h₁ h₂ : Heap F) (x_rc x_in x_out v_re : SourceValue F) (cs_re : List (Call F)),
      Claim.RCLimRep t ctx.binding (some 80) h₁ x_rc ∧
      BaseSeams.addr h₁ x_in input ∧
      BaseSeams.addr h₁ x_out output ∧
      ObsFn Obs.W "KernelEval::run_eval"
        [x_rc, x_in, x_out, .construct Obs.Names.«Options::Option<&[Field; 32]>» "None" []]
        h₁ v_re h₂ cs_re ∧
      (∀ cl ∈ cs_re, cl ∈ calls) := by
  obtain ⟨cs_run, ev_run, hc_top⟩ := Obs.«IxVM::verify_claim».obs ev
  have hsub_run : ∀ cl ∈ cs_run, cl ∈ calls := fun cl hcl => by rw [hc_top]; simp [hcl]
  have d0 := ObsFn.function_inv (s := IxVM_A.source) IxVM_A.KernelClaim.run_claim.lookup
    (by simp [IxVM_A.KernelClaim.run_claim, ControlLower.hasControl]) ev_run
  simp only [IxVM_A.KernelClaim.run_claim] at d0
  -- 1. `let (idx, len) = hint::<(Field, Field)>("ixvm.io.claim", digest);`
  obtain ⟨v_hint, m_hint, bs_hint, c_hint, c1, d_hint, mt_hint, d1, rfl⟩ := d0.letValue_inv
  obtain ⟨_, _, d_harg, _, rfl⟩ := d_hint.hint_inv
  obtain ⟨_, rfl, rfl⟩ := d_harg.var_inv
  obtain ⟨_, -, -, ml_hint⟩ := matchPattern_tuple_inv mt_hint
  obtain ⟨x_idx, _, _, _, rfl, mt_idx, ml_hint1, rfl⟩ := matchListWith_cons_inv ml_hint
  obtain rfl := matchPattern_bind_inv mt_idx
  obtain ⟨x_len, _, _, _, rfl, mt_len, ml_hint2, rfl⟩ := matchListWith_cons_inv ml_hint1
  obtain rfl := matchPattern_bind_inv mt_len
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_hint2
  -- 2. `let bytes = IxByteStream::read_finite_byte_stream(0, idx, len);`
  obtain ⟨x_bytes, m_read, bs_read, c_read, c2, d_read, mt_read, d2, rfl⟩ := d1.letValue_inv
  obtain ⟨_, _, _, cs_read, a_read, ev_read, rfl⟩ := d_read.call_inv
  rw [instanceName_plain_some] at ev_read
  obtain ⟨_, _, _, _, _, rfl, d_r0, a_read1, rfl⟩ := a_read.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d_r0.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d_r1, a_read2, rfl⟩ := a_read1.cons_inv
  obtain ⟨l_r1, rfl, rfl⟩ := d_r1.var_inv; simp at l_r1; subst l_r1
  obtain ⟨_, _, _, _, _, rfl, d_r2, a_read3, rfl⟩ := a_read2.cons_inv
  obtain ⟨l_r2, rfl, rfl⟩ := d_r2.var_inv; simp at l_r2; subst l_r2
  obtain ⟨rfl, rfl, rfl⟩ := a_read3.nil_inv
  obtain rfl := matchPattern_bind_inv mt_read
  obtain ⟨_, rawBytes, hraw_lt, -, hst_raw⟩ := Ingress.read_finite_byte_stream_spec ev_read
  -- 3. `let h = Blake3::hash(bytes);`
  obtain ⟨x_h, m_hash, bs_hash, c_hash, c3, d_hash, mt_hash, d3, rfl⟩ := d2.letValue_inv
  obtain ⟨_, _, _, cs_hash, a_hash, ev_hash, rfl⟩ := d_hash.call_inv
  rw [instanceName_plain_some] at ev_hash
  obtain ⟨_, _, _, _, _, rfl, d_h0, a_hash1, rfl⟩ := a_hash.cons_inv
  obtain ⟨l_h0, rfl, rfl⟩ := d_h0.var_inv; simp at l_h0; subst l_h0
  obtain ⟨rfl, rfl, rfl⟩ := a_hash1.nil_inv
  obtain rfl := matchPattern_bind_inv mt_hash
  obtain ⟨ext_hash, rfl, hcv_raw⟩ :=
    Ingress.hash_digest_spec hst_raw (Ingress.native_of_lt hraw_lt) ev_hash
  have hhashed_raw : Hashed calls ⟨rawBytes.toArray⟩ :=
    Ingress.hashed_of_call (hsub_run _ (by simp [instanceName_plain_some])) hst_raw
  -- 4. `assert_eq!(Blake3::pack_digest(h), digest, ...);`
  obtain ⟨_, m_eq1, bs_eq1, c_eq1, c4, d_eq1, mt_eq1, d4, rfl⟩ := d3.letValue_inv
  obtain ⟨_, a_eq1, ap_eq1⟩ := d_eq1.builtin_inv
  obtain ⟨v_pd, _, m_pd, _, _, rfl, d_pd, a_eq1', rfl⟩ := a_eq1.cons_inv
  obtain ⟨_, _, _, cs_pd, a_pd, ev_pd, rfl⟩ := d_pd.call_inv
  rw [instanceName_plain_some] at ev_pd
  obtain ⟨_, _, _, _, _, rfl, d_pd0, a_pd1, rfl⟩ := a_pd.cons_inv
  obtain ⟨l_pd0, rfl, rfl⟩ := d_pd0.var_inv; simp at l_pd0; subst l_pd0
  obtain ⟨rfl, rfl, rfl⟩ := a_pd1.nil_inv
  obtain ⟨_, _, _, _, _, rfl, d_dig, a_eq1'', rfl⟩ := a_eq1'.cons_inv
  obtain ⟨l_dig, rfl, rfl⟩ := d_dig.var_inv; simp at l_dig; subst l_dig
  obtain ⟨rfl, rfl, rfl⟩ := a_eq1''.nil_inv
  obtain ⟨heq_pd, rfl⟩ := Builtin.assertEq_inv ap_eq1
  obtain rfl := matchPattern_wildcard_inv mt_eq1
  obtain ⟨hv_pd, rfl⟩ := Claim.pack_digest_spec ev_pd
  rw [hv_pd, hcv_raw] at heq_pd
  have hblk_eq : Address.blake3Pure ⟨rawBytes.toArray⟩ = Address.blake3Pure bytes := by
    apply Claim.packDigest_inj (es_blake3Pure_hash_size _) (es_blake3Pure_hash_size _)
    have hp := Claim.digestValue_inj heq_pd
    rw [← hpack] at hp
    rw [Ingress.blake3Pure_eq]
    exact hp
  by_cases heq_bytes : (⟨rawBytes.toArray⟩ : ByteArray) = bytes
  case neg =>
    exact .inl (.inl ⟨Address.blake3Pure bytes, bytes, ⟨rawBytes.toArray⟩,
      .inr (.inl ⟨by simp, rfl⟩), hhashed_raw, heq_bytes, hblk_eq⟩)
  rw [← heq_bytes] at hde
  have hget_top : ∃ st_end,
      Ix.Claim.get { idx := 0, bytes := ⟨rawBytes.toArray⟩ } = .ok (.eval ctx input output none) st_end := by
    unfold Ix.Claim.de Ixon.runGetExact EStateM.run at hde
    cases hres : Ix.Claim.get { idx := 0, bytes := ⟨rawBytes.toArray⟩ } with
    | error e s => simp [hres] at hde
    | ok c' s =>
      simp only [hres] at hde
      by_cases hidx : s.idx = (ByteArray.mk rawBytes.toArray).size
      · simp [hidx] at hde; subst hde; exact ⟨s, rfl⟩
      · simp [hidx] at hde
  obtain ⟨st_end, hget_claim⟩ := hget_top
  -- 5. `let (tag, s) = IxonDeserialize::get_tagn4(bytes);`
  obtain ⟨v_tagn, m_tagn, bs_tagn, c_tagn, c5, d_tagn, mt_tagn, d5, rfl⟩ := d4.letValue_inv
  obtain ⟨_, _, _, cs_tagn, a_tagn, ev_tagn, rfl⟩ := d_tagn.call_inv
  rw [instanceName_plain_some] at ev_tagn
  obtain ⟨_, _, _, _, _, rfl, d_tn0, a_tn1, rfl⟩ := a_tagn.cons_inv
  obtain ⟨l_tn0, rfl, rfl⟩ := d_tn0.var_inv; simp at l_tn0; subst l_tn0
  obtain ⟨rfl, rfl, rfl⟩ := a_tn1.nil_inv
  obtain ⟨_, hv_tagn, -, ml_tagn⟩ := matchPattern_tuple_inv mt_tagn
  subst hv_tagn
  obtain ⟨x_tag0, _, _, _, rfl, mt_tag0, ml_tagn1, rfl⟩ := matchListWith_cons_inv ml_tagn
  obtain rfl := matchPattern_bind_inv mt_tag0
  obtain ⟨x_s0, _, _, _, rfl, mt_s0, ml_tagn2, rfl⟩ := matchListWith_cons_inv ml_tagn1
  obtain rfl := matchPattern_bind_inv mt_s0
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_tagn2
  obtain ⟨rfl, tag, n1, restPtr1, hok_tag, hs_n1, htagn_tup⟩ :=
    TagN.getTagN4_refines_at (i := 0) (by simpa using Ingress.Stream.mono ext_hash hst_raw) ev_tagn.erase
  simp only [Nat.zero_add] at hok_tag hs_n1
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htagn_tup
  obtain ⟨rfl, rfl⟩ := htagn_tup
  -- 6. `let (flag, size) = tag;`
  obtain ⟨v_ft, m_ft, bs_ft, c_ft, c6, d_ft, mt_ft, d6, rfl⟩ := d5.letValue_inv
  obtain ⟨l_ft, rfl, rfl⟩ := d_ft.var_inv; simp at l_ft
  obtain ⟨_, hv_ft, -, ml_ft⟩ := matchPattern_tuple_inv mt_ft
  rw [← l_ft] at hv_ft
  simp only [Value.tuple.injEq] at hv_ft
  subst hv_ft
  obtain ⟨x_flag, _, _, _, hxf, mt_flag, ml_ft1, rfl⟩ := matchListWith_cons_inv ml_ft
  obtain rfl := matchPattern_bind_inv mt_flag
  obtain ⟨x_size, _, _, _, hxs, mt_size, ml_ft2, rfl⟩ := matchListWith_cons_inv ml_ft1
  obtain rfl := matchPattern_bind_inv mt_size
  obtain ⟨_, rfl⟩ := matchListWith_nil_inv ml_ft2
  simp only [List.cons.injEq] at hxf
  obtain ⟨rfl, hxf'⟩ := hxf
  rw [← hxf'] at hxs
  simp only [List.cons.injEq] at hxs
  obtain ⟨rfl, _⟩ := hxs
  -- 7. `assert_eq!(flag, 14, ...);`
  obtain ⟨_, m_eq2, bs_eq2, c_eq2, c7, d_eq2, mt_eq2, d7, rfl⟩ := d6.letValue_inv
  have ext_eq2 := d_eq2.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq2
  -- 8. `let [_, sz1, sz2, sz3, sz4, sz5, sz6, sz7] = size;`
  obtain ⟨_, m_sz, bs_sz, c_sz, c8, d_sz, mt_sz, d8, rfl⟩ := d7.letValue_inv
  obtain ⟨l_sz0, rfl, rfl⟩ := d_sz.var_inv; simp at l_sz0
  obtain ⟨_, hv_sz, -, ml_sz0⟩ := matchPattern_array_inv mt_sz
  rw [← l_sz0, TagN.u64Value] at hv_sz
  simp only [Value.tuple.injEq] at hv_sz
  subst hv_sz
  obtain ⟨_, _, _, _, hsz0, mt_w0, ml_sz1, rfl⟩ := matchListWith_cons_inv ml_sz0
  obtain rfl := matchPattern_wildcard_inv mt_w0
  obtain ⟨sz1, _, _, _, hsz1, mt_w1, ml_sz2, rfl⟩ := matchListWith_cons_inv ml_sz1
  obtain rfl := matchPattern_bind_inv mt_w1
  obtain ⟨sz2, _, _, _, hsz2, mt_w2, ml_sz3, rfl⟩ := matchListWith_cons_inv ml_sz2
  obtain rfl := matchPattern_bind_inv mt_w2
  obtain ⟨sz3, _, _, _, hsz3, mt_w3, ml_sz4, rfl⟩ := matchListWith_cons_inv ml_sz3
  obtain rfl := matchPattern_bind_inv mt_w3
  obtain ⟨sz4, _, _, _, hsz4, mt_w4, ml_sz5, rfl⟩ := matchListWith_cons_inv ml_sz4
  obtain rfl := matchPattern_bind_inv mt_w4
  obtain ⟨sz5, _, _, _, hsz5, mt_w5, ml_sz6, rfl⟩ := matchListWith_cons_inv ml_sz5
  obtain rfl := matchPattern_bind_inv mt_w5
  obtain ⟨sz6, _, _, _, hsz6, mt_w6, ml_sz7, rfl⟩ := matchListWith_cons_inv ml_sz6
  obtain rfl := matchPattern_bind_inv mt_w6
  obtain ⟨sz7, _, _, _, hsz7, mt_w7, ml_sz8, rfl⟩ := matchListWith_cons_inv ml_sz7
  obtain rfl := matchPattern_bind_inv mt_w7
  obtain ⟨_, rfl⟩ := matchListWith_nil_inv ml_sz8
  -- 9. `assert_eq!(sz1 + ... + sz7, 0, ...);`
  obtain ⟨_, m_eq3, bs_eq3, c_eq3, c9, d_eq3, mt_eq3, d9, rfl⟩ := d8.letValue_inv
  have ext_eq3 := d_eq3.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq3
  -- 10. `let variant = size[0];`
  obtain ⟨x_variant, m_var, bs_var, c_var, c10, d_var, mt_var, d10, rfl⟩ := d9.letValue_inv
  obtain ⟨p_sz, d_szv, pr_sz0⟩ := d_var.index_inv
  obtain ⟨l_szv, rfl, rfl⟩ := d_szv.var_inv; simp at l_szv; subst l_szv
  obtain rfl := matchPattern_bind_inv mt_var
  -- 11. `let (format, s) = IxonDeserialize::read_byte(s);`
  obtain ⟨v_fmt, m_fmt, bs_fmt, c_fmt, c11, d_fmt, mt_fmt, d11, rfl⟩ := d10.letValue_inv
  obtain ⟨_, _, _, cs_fmt, a_fmt, ev_fmt, rfl⟩ := d_fmt.call_inv
  rw [instanceName_plain_some] at ev_fmt
  obtain ⟨_, _, _, _, _, rfl, d_f0, a_f1, rfl⟩ := a_fmt.cons_inv
  obtain ⟨l_f0, rfl, rfl⟩ := d_f0.var_inv; simp at l_f0; subst l_f0
  obtain ⟨rfl, rfl, rfl⟩ := a_f1.nil_inv
  obtain ⟨_, hv_fmt, -, ml_fmt⟩ := matchPattern_tuple_inv mt_fmt
  subst hv_fmt
  obtain ⟨x_fmt, _, _, _, rfl, mt_xfmt, ml_fmt1, rfl⟩ := matchListWith_cons_inv ml_fmt
  obtain rfl := matchPattern_bind_inv mt_xfmt
  obtain ⟨x_s1, _, _, _, rfl, mt_xs1, ml_fmt2, rfl⟩ := matchListWith_cons_inv ml_fmt1
  obtain rfl := matchPattern_bind_inv mt_xs1
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_fmt2
  obtain ⟨rfl, fmtByte, restFmt, _, hcons_fmt, hs_fmt, htup_fmt⟩ :=
    Deserialize.readByte_refines (Ingress.Stream.mono (ext_eq2.trans ext_eq3) hs_n1) ev_fmt.erase
  injection htup_fmt with htup_fmt'; simp only [List.cons.injEq, and_true] at htup_fmt'
  obtain ⟨rfl, rfl⟩ := htup_fmt'
  obtain ⟨hu8_fmt, hdrop_fmt, -⟩ := Deserialize.getU8_of_drop_cons hcons_fmt
  rw [← hdrop_fmt] at hs_fmt
  -- 12. `assert_eq!(UInt8::to_field(format), 4, ...);`
  obtain ⟨_, m_eq4, bs_eq4, c_eq4, c12, d_eq4, mt_eq4, d12, rfl⟩ := d11.letValue_inv
  have ext_eq4 := d_eq4.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eq4
  -- 13. `let (validator, s) = IxonDeserialize::read_byte(s);`
  obtain ⟨v_val, m_val, bs_val, c_val, c13, d_val, mt_val, d13, rfl⟩ := d12.letValue_inv
  obtain ⟨_, _, _, cs_val, a_val, ev_val, rfl⟩ := d_val.call_inv
  rw [instanceName_plain_some] at ev_val
  obtain ⟨_, _, _, _, _, rfl, d_v0, a_v1, rfl⟩ := a_val.cons_inv
  obtain ⟨l_v0, rfl, rfl⟩ := d_v0.var_inv; simp at l_v0; subst l_v0
  obtain ⟨rfl, rfl, rfl⟩ := a_v1.nil_inv
  obtain ⟨_, hv_val, -, ml_val⟩ := matchPattern_tuple_inv mt_val
  subst hv_val
  obtain ⟨x_val, _, _, _, rfl, mt_xval, ml_val1, rfl⟩ := matchListWith_cons_inv ml_val
  obtain rfl := matchPattern_bind_inv mt_xval
  obtain ⟨x_s2, _, _, _, rfl, mt_xs2, ml_val2, rfl⟩ := matchListWith_cons_inv ml_val1
  obtain rfl := matchPattern_bind_inv mt_xs2
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_val2
  obtain ⟨rfl, valByte, restVal, _, hcons_val, hs_val, htup_val⟩ :=
    Deserialize.readByte_refines (Ingress.Stream.mono ext_eq4 hs_fmt) ev_val.erase
  injection htup_val with htup_val'; simp only [List.cons.injEq, and_true] at htup_val'
  obtain ⟨rfl, rfl⟩ := htup_val'
  obtain ⟨hu8_val, hdrop_val, -⟩ := Deserialize.getU8_of_drop_cons hcons_val
  rw [← hdrop_val] at hs_val
  rw [Nat.add_assoc] at hu8_val hs_val
  -- Align `Claim.get` through `getTagN 4` and `getScope`
  unfold Ix.Claim.get at hget_claim
  simp only [bind, EStateM.bind, pure, EStateM.pure, hok_tag] at hget_claim
  by_cases hflag_ne : (tag.flag != Ix.Claim.FLAG_CLAIM) = true
  · simp [hflag_ne, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hget_claim
  simp only [hflag_ne, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hget_claim
  by_cases hret9 : (tag.value == Ix.Claim.VARIANT_RESOURCE_CLAIM_RETIRED) = true
  · simp [hret9, bind, EStateM.bind, throw, throwThe, MonadExceptOf.throw, EStateM.throw] at hget_claim
  simp only [hret9, Bool.false_eq_true, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure] at hget_claim
  obtain ⟨w_val, st_scope, hok_scope, hok_payload⟩ := Ixon.Verify.TagN.bind_ok_inv hget_claim
  obtain ⟨hw_val, rfl⟩ := es_getScope_ok_inv hu8_fmt hu8_val hok_scope
  subst w_val
  have hvar3 : tag.value = 3 := es_getPayload_eval_variant hok_payload
  -- 14. `match UInt8::to_field(variant) { 3 => ... }`
  obtain ⟨v_scrut, m_scrut, bs_arm, body_arm, c_scrut, c_arm, d_scrut, sel_arm, d_arm, rfl⟩ :=
    d13.matchValue_inv
  obtain ⟨_, _, _, cs_scrut, a_scrut, ev_scrut, rfl⟩ := d_scrut.call_inv
  rw [instanceName_plain_some] at ev_scrut
  obtain ⟨_, _, _, _, _, rfl, d_sc0, a_sc1, rfl⟩ := a_scrut.cons_inv
  obtain ⟨l_sc0, rfl, rfl⟩ := d_sc0.var_inv; simp at l_sc0; subst l_sc0
  obtain ⟨rfl, rfl, rfl⟩ := a_sc1.nil_inv
  obtain ⟨hv_scrut, hm_scrut⟩ := Ingress.u8_toField ev_scrut
  subst v_scrut m_scrut
  have hsub_arm : ∀ cl ∈ c_arm, cl ∈ calls := fun cl hcl =>
    hsub_run cl (by simp [hcl])
  rw [hvar3] at pr_sz0 hok_payload
  change projectValue (TagN.u64Value 3) 0 = .ok x_variant at pr_sz0
  simp only [TagN.u64Value, projectValue, List.getElem?_cons_zero, pure, Except.pure,
    Except.ok.injEq] at pr_sz0
  subst x_variant
  rcases selectArm_cons_inv sel_arm with ⟨mt3, rfl⟩ | ⟨nm3, _⟩
  case inr =>
    exact absurd rfl (MatchesConst.none_inv (MatchesConst.literal 3) nm3)
  obtain ⟨_, rfl⟩ := MatchesConst.some_inv (MatchesConst.literal 3) mt3
  -- Arm 3 body:
  -- `assert_eq!(UInt8::to_field(validator), 3, ...);`
  obtain ⟨_, m_eqv, bs_eqv, c_eqv, ca0, d_eqv, mt_eqv, da0, rfl⟩ := d_arm.letValue_inv
  have ext_eqv := d_eqv.heap_extends
  obtain rfl := matchPattern_wildcard_inv mt_eqv
  -- `let (binding, axioms, s) = get_claim_context(s);`
  obtain ⟨_, m_ctx, bs_ctx, c_ctx, ca1, d_ctx, mt_ctx, da1, rfl⟩ := da0.letValue_inv
  obtain ⟨_, _, _, cs_ctx, a_ctx, ev_ctx, rfl⟩ := d_ctx.call_inv
  rw [instanceName_plain_some] at ev_ctx
  obtain ⟨_, _, _, _, _, rfl, d_cx0, a_cx1, rfl⟩ := a_ctx.cons_inv
  obtain ⟨l_cx0, rfl, rfl⟩ := d_cx0.var_inv; simp at l_cx0; subst l_cx0
  obtain ⟨rfl, rfl, rfl⟩ := a_cx1.nil_inv
  obtain ⟨_, hv_ctx, -, ml_ctx⟩ := matchPattern_tuple_inv mt_ctx
  subst hv_ctx
  obtain ⟨x_binding, _, _, _, rfl, mt_xb, ml_ctx1, rfl⟩ := matchListWith_cons_inv ml_ctx
  obtain rfl := matchPattern_bind_inv mt_xb
  obtain ⟨x_axioms, _, _, _, rfl, mt_xax, ml_ctx2, rfl⟩ := matchListWith_cons_inv ml_ctx1
  obtain rfl := matchPattern_bind_inv mt_xax
  obtain ⟨x_s3, _, _, _, rfl, mt_xs3, ml_ctx3, rfl⟩ := matchListWith_cons_inv ml_ctx2
  obtain rfl := matchPattern_bind_inv mt_xs3
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_ctx3
  obtain ⟨ext_ctx, ctx₀, kCtx, _, _, _, hget_ctx, htup_ctx, haddr_bind, hax_none, hs_ctx⟩ :=
    Claim.get_claim_context_spec (Ingress.Stream.mono ext_eqv hs_val) ev_ctx
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_ctx
  obtain ⟨rfl, rfl, rfl⟩ := htup_ctx
  -- `let rc = KernelRoles::load_role_ctx(binding, 3, axioms);`
  obtain ⟨x_rc, m_rc, bs_rc, c_rc, ca2, d_rc, mt_rc, da2, rfl⟩ := da1.letValue_inv
  obtain ⟨_, _, _, cs_rc, a_rc, ev_rc, rfl⟩ := d_rc.call_inv
  rw [instanceName_plain_some] at ev_rc
  obtain ⟨_, _, _, _, _, rfl, d_rc0, a_rc1, rfl⟩ := a_rc.cons_inv
  obtain ⟨l_rc0, rfl, rfl⟩ := d_rc0.var_inv; simp at l_rc0; subst l_rc0
  obtain ⟨_, _, _, _, _, rfl, d_rc1, a_rc2, rfl⟩ := a_rc1.cons_inv
  obtain ⟨rfl, rfl, rfl⟩ := d_rc1.literal_inv
  obtain ⟨_, _, _, _, _, rfl, d_rc2, a_rc3, rfl⟩ := a_rc2.cons_inv
  obtain ⟨l_rc2, rfl, rfl⟩ := d_rc2.var_inv; simp at l_rc2; subst l_rc2
  obtain ⟨rfl, rfl, rfl⟩ := a_rc3.nil_inv
  obtain rfl := matchPattern_bind_inv mt_rc
  -- `let (input, s) = IxonDeserialize::get_address(s);`
  obtain ⟨_, m_in, bs_in, c_in, ca3, d_in, mt_in, da3, rfl⟩ := da2.letValue_inv
  obtain ⟨_, _, _, cs_in, a_in, ev_in, rfl⟩ := d_in.call_inv
  rw [instanceName_plain_some] at ev_in
  obtain ⟨_, _, _, _, _, rfl, d_in0, a_in1, rfl⟩ := a_in.cons_inv
  obtain ⟨l_in0, rfl, rfl⟩ := d_in0.var_inv; simp at l_in0; subst l_in0
  obtain ⟨rfl, rfl, rfl⟩ := a_in1.nil_inv
  obtain ⟨_, hv_in, -, ml_in⟩ := matchPattern_tuple_inv mt_in
  subst hv_in
  obtain ⟨x_input, _, _, _, rfl, mt_xin, ml_in1, rfl⟩ := matchListWith_cons_inv ml_in
  obtain rfl := matchPattern_bind_inv mt_xin
  obtain ⟨x_s4, _, _, _, rfl, mt_xs4, ml_in2, rfl⟩ := matchListWith_cons_inv ml_in1
  obtain rfl := matchPattern_bind_inv mt_xs4
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_in2
  -- `let (output, s) = IxonDeserialize::get_address(s);`
  obtain ⟨_, m_out, bs_out, c_out, ca4, d_out, mt_out, da4, rfl⟩ := da3.letValue_inv
  obtain ⟨_, _, _, cs_out, a_out, ev_out, rfl⟩ := d_out.call_inv
  rw [instanceName_plain_some] at ev_out
  obtain ⟨_, _, _, _, _, rfl, d_ou0, a_ou1, rfl⟩ := a_out.cons_inv
  obtain ⟨l_ou0, rfl, rfl⟩ := d_ou0.var_inv; simp at l_ou0; subst l_ou0
  obtain ⟨rfl, rfl, rfl⟩ := a_ou1.nil_inv
  obtain ⟨_, hv_out, -, ml_out⟩ := matchPattern_tuple_inv mt_out
  subst hv_out
  obtain ⟨x_output, _, _, _, rfl, mt_xout, ml_out1, rfl⟩ := matchListWith_cons_inv ml_out
  obtain rfl := matchPattern_bind_inv mt_xout
  obtain ⟨x_s5, _, _, _, rfl, mt_xs5, ml_out2, rfl⟩ := matchListWith_cons_inv ml_out1
  obtain rfl := matchPattern_bind_inv mt_xs5
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_out2
  -- `let (asm, rest) = get_opt_addr(s);`
  obtain ⟨_, m_asm, bs_asm, c_asm, ca5, d_asm, mt_asm, da5, rfl⟩ := da4.letValue_inv
  obtain ⟨_, _, _, cs_asm, a_asm, ev_asm, rfl⟩ := d_asm.call_inv
  rw [instanceName_plain_some] at ev_asm
  obtain ⟨_, _, _, _, _, rfl, d_as0, a_as1, rfl⟩ := a_asm.cons_inv
  obtain ⟨l_as0, rfl, rfl⟩ := d_as0.var_inv; simp at l_as0; subst l_as0
  obtain ⟨rfl, rfl, rfl⟩ := a_as1.nil_inv
  obtain ⟨_, hv_asm, -, ml_asm⟩ := matchPattern_tuple_inv mt_asm
  subst hv_asm
  obtain ⟨x_asm, _, _, _, rfl, mt_xasm, ml_asm1, rfl⟩ := matchListWith_cons_inv ml_asm
  obtain rfl := matchPattern_bind_inv mt_xasm
  obtain ⟨x_rest, _, _, _, rfl, mt_xrest, ml_asm2, rfl⟩ := matchListWith_cons_inv ml_asm1
  obtain rfl := matchPattern_bind_inv mt_xrest
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_asm2
  -- `let Lists::Node::Nil = (*(rest));`
  obtain ⟨_, m_nil, bs_nil, c_nil, ca6, d_nil, mt_nil, da6, rfl⟩ := da5.letValue_inv
  obtain ⟨_, d_nil_v, _⟩ := d_nil.load_inv
  obtain ⟨_, rfl, rfl⟩ := d_nil_v.var_inv
  obtain ⟨_, _, -, ml_nil⟩ := matchPattern_construct_inv mt_nil
  obtain ⟨rfl, rfl⟩ := matchListWith_nil_inv ml_nil
  -- `KernelEval::run_eval(rc, input, output, asm);`
  obtain ⟨v_re, m_re, bs_re, c_re, ca7, d_re, mt_re, _, rfl⟩ := da6.letValue_inv
  obtain ⟨_, _, _, cs_re, a_re, ev_re, rfl⟩ := d_re.call_inv
  rw [instanceName_plain_some] at ev_re
  obtain ⟨_, _, _, _, _, rfl, d_re0, a_re1, rfl⟩ := a_re.cons_inv
  obtain ⟨l_re0, rfl, rfl⟩ := d_re0.var_inv; simp at l_re0; subst l_re0
  obtain ⟨_, _, _, _, _, rfl, d_re1, a_re2, rfl⟩ := a_re1.cons_inv
  obtain ⟨l_re1, rfl, rfl⟩ := d_re1.var_inv; simp at l_re1; subst l_re1
  obtain ⟨_, _, _, _, _, rfl, d_re2, a_re3, rfl⟩ := a_re2.cons_inv
  obtain ⟨l_re2, rfl, rfl⟩ := d_re2.var_inv; simp at l_re2; subst l_re2
  obtain ⟨_, _, _, _, _, rfl, d_re3, a_re4, rfl⟩ := a_re3.cons_inv
  obtain ⟨l_re3, rfl, rfl⟩ := d_re3.var_inv; simp at l_re3; subst l_re3
  obtain ⟨rfl, rfl, rfl⟩ := a_re4.nil_inv
  obtain rfl := matchPattern_wildcard_inv mt_re
  -- Align `Claim.getPayload 3 valByte` with the decoded fields
  have ext_rc0 := ev_rc.heap_extends
  obtain ⟨ext_in, hlen_in, _, _, htup_in, haddr_in, hs_in⟩ :=
    Deserialize.getAddress_refines (Ingress.Stream.mono ext_rc0 hs_ctx) ev_in.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_in
  obtain ⟨rfl, rfl⟩ := htup_in
  rw [List.drop_drop] at hs_in
  have hget_in := Claim.getAddress_of_drop hlen_in
  obtain ⟨ext_out, hlen_out, _, _, htup_out, haddr_out, hs_out⟩ :=
    Deserialize.getAddress_refines hs_in ev_out.erase
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_out
  obtain ⟨rfl, rfl⟩ := htup_out
  rw [List.drop_drop] at hs_out
  have hget_out := Claim.getAddress_of_drop hlen_out
  obtain ⟨ext_asm, optAsm, kAsm, _, _, hget_asm, htup_asm, hopt_asm, _⟩ :=
    Claim.get_opt_addr_spec hs_out ev_asm
  simp only [Value.tuple.injEq, List.cons.injEq, and_true] at htup_asm
  obtain ⟨rfl, rfl⟩ := htup_asm
  unfold Ix.Claim.getPayload at hok_payload
  have hv3_t : (3 == Ix.Claim.VARIANT_EVAL_CLAIM) = true := rfl
  simp only [hv3_t, ↓reduceIte, bind, EStateM.bind, pure, EStateM.pure,
    hget_ctx, hget_in, hget_out, hget_asm] at hok_payload
  obtain ⟨hclaim_eq, _⟩ := Ixon.Verify.TagN.pure_ok_inv hok_payload
  injection hclaim_eq with hctx_eq hin_eq hout_eq hasm_eq
  have hbind_eq : ctx.binding = ctx₀.binding := by
    cases hctx_eq; rfl
  have hax0 : ctx₀.axioms = none := by
    rw [← hax]; cases hctx_eq; rfl
  have hx_ax := hax_none hax0
  rw [hx_ax] at ev_rc
  rw [← hbind_eq] at haddr_bind
  rcases Claim.load_role_ctx_lim_spec (V := V)
      (extra := bytes :: tb :: committedFootprint)
      hadm (by simp) haddr_bind ev_rc with hcoll | ⟨_, hok_rc⟩
  · exact .inl (hashedCollision_mono (fun x hx => Or.inl hx)
      (fun cl hcl => hsub_arm cl (by simp [instanceName_plain_some, hcl])) hcoll)
  rcases hok_rc with ⟨-, hrc_rep⟩ | ⟨h34, -⟩
  · rw [hasm_eq] at hopt_asm
    dsimp only at hopt_asm
    subst hopt_asm
    refine .inr ⟨_, m_re, x_rc, x_input, x_output, v_re, cs_re,
      hrc_rep.mono (ext_in.trans (ext_out.trans ext_asm)),
      ⟨_, Bytes.repAddressRef_heapMono₂ addrTy (ext_out.trans ext_asm) haddr_in, hin_eq⟩,
      ⟨_, Bytes.repAddressRef_heapMono₂ addrTy ext_asm haddr_out, hout_eq⟩,
      ev_re,
      fun cl hcl => hsub_arm cl (by simp [instanceName_plain_some, hcl])⟩
  · exact absurd (Value.field.inj h34) (by decide)

private theorem topRecsClosed_append {calls : List (Call F)} {bAddr : _root_.Address}
    {t : Ix.Kernel.RoleTable} {lim : Option Nat}
    {r₁ r₂ : List (Claim.TopRec calls bAddr t lim)}
    (h₁ : Claim.TopRecsClosed r₁) (h₂ : Claim.TopRecsClosed r₂) :
    Claim.TopRecsClosed (r₁ ++ r₂) := by
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨ho, hu⟩ := h₁ r h
    refine ⟨fun hp => ?_, fun i hi b hb => ?_⟩
    · obtain ⟨r', hr', ha', hlt'⟩ := ho hp
      exact ⟨r', List.mem_append_left _ hr', ha', hlt'⟩
    · obtain ⟨hal, hrest⟩ := hu i hi b hb
      refine ⟨hal, hrest.imp (fun ⟨hnb, r', hr', ha', hlt'⟩ =>
        ⟨hnb, r', List.mem_append_left _ hr', ha', hlt'⟩) id⟩
  · obtain ⟨ho, hu⟩ := h₂ r h
    refine ⟨fun hp => ?_, fun i hi b hb => ?_⟩
    · obtain ⟨r', hr', ha', hlt'⟩ := ho hp
      exact ⟨r', List.mem_append_right _ hr', ha', hlt'⟩
    · obtain ⟨hal, hrest⟩ := hu i hi b hb
      refine ⟨hal, hrest.imp (fun ⟨hnb, r', hr', ha', hlt'⟩ =>
        ⟨hnb, r', List.mem_append_right _ hr', ha', hlt'⟩) id⟩

private theorem inert_role_group_spec (ro : Ix.Kernel.Role) (h : ro.inert = true) :
    Ix.SpecDigest.groupOf ro < 80 ∧
      ro ∈ roleGroup (Ix.SpecDigest.groupOf ro) ∧
      RoleVal.roleSpecKindNat ro = 4 := by
  cases ro <;> simp [Ix.Kernel.Role.inert] at h <;> decide

/-- Under a validated binding (`RoleVal.ValidateBindingIn callsB a`), an address whose bytes
hashed in `callsA` decode to a non-`.axio` constant cannot be bound to an inert role in `t`
without producing a BLAKE3 collision in `callsA ++ callsB`. -/
private theorem not_inert_of_validateBinding_nonAxio
    {V : View} {extra : List ByteArray} {callsA callsB : List (Call F)}
    {a x : _root_.Address} {tb raw : ByteArray} {t : Ix.Kernel.RoleTable} {c : Ixon.Constant}
    (hnc : ¬ V.HashedCollision extra (callsA ++ callsB))
    (hvalB : RoleVal.ValidateBindingIn callsB a)
    (htb : Hashed callsB tb)
    (hadm : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨a, tb⟩ = .ok t)
    (hhA : Hashed callsA raw)
    (hba : Address.blake3Pure raw = x)
    (hde : Ixon.deConstant raw = .ok c)
    (hnax : ∀ ax, c.info ≠ .axio ax) :
    ¬ InertAt t x := by
  have hcA : ∀ cl ∈ callsA, cl ∈ callsA ++ callsB := fun cl h => List.mem_append.mpr (Or.inl h)
  have hcB : ∀ cl ∈ callsB, cl ∈ callsA ++ callsB := fun cl h => List.mem_append.mpr (Or.inr h)
  rintro ⟨ro, hinert, hof⟩
  obtain ⟨tb', t', _, _, _, _, _, htb', hadm', _, _, _, hroles'⟩ :=
    IxVM_A.Ordinary.BindingAux.validated_of_validateBinding
      IxVM_A.Ordinary.BindingAux.loadedTableAdmits hvalB
  have htb_hash : Address.blake3Pure tb = a :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).authentic
  have htb'_hash : Address.blake3Pure tb' = a :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t').mp hadm').authentic
  have htb_eq : tb' = tb := by
    by_contra hne
    exact hnc (Or.inl ⟨a, tb, tb', Or.inr (Or.inr ⟨Claim.hashed_mono hcB htb, htb_hash⟩),
      Claim.hashed_mono hcB htb', hne, htb'_hash⟩)
  subst tb'
  have ht_eq : t' = t := by
    rw [hadm] at hadm'; exact (Except.ok.inj hadm').symm
  subst t'
  obtain ⟨hg_lt, hro_mem, hk4⟩ := inert_role_group_spec ro hinert
  have hv_ro : RoleVal.ValidateRoleIn callsB a t (Ix.SpecDigest.groupOf ro) ro :=
    hroles' (Ix.SpecDigest.groupOf ro) hg_lt ro
      (by rw [IxVM_A.Ordinary.BindingAux.groupRoles_eq_roleGroup]; exact hro_mem)
  obtain ⟨x', raw_ax, c_ax, ax, hof', _, hh_ax, hba_ax, hde_ax, _, hinfo_ax, _⟩ :=
    hv_ro.inert_record hk4
  rw [hof] at hof'
  have hx_eq : x' = x := (Option.some.inj hof').symm
  rw [hx_eq] at hba_ax
  have hne_raw : raw ≠ raw_ax := by
    intro heq
    rw [heq, hde_ax] at hde
    exact hnax ax ((Except.ok.inj hde).symm ▸ hinfo_ax)
  exact hnc (Or.inl ⟨x, raw_ax, raw,
    Or.inr (Or.inr ⟨Claim.hashed_mono hcB hh_ax, hba_ax⟩),
    Claim.hashed_mono hcA hhA, hne_raw, hba⟩)

/-- Extract a closed `TopWalkCore` (and its `TopWalk` reachability restriction) on
`seeds = [input, output]` directly from an observed `KernelEval::run_eval(rc, input, output, None)`
call, together with the seed non-inertness proved from the binding run. -/
private theorem eval_topWalkCore_of_run_eval
    {callsA cs_re : List (Call F)} {bAddr input output : _root_.Address}
    {tb : ByteArray} {t : Ix.Kernel.RoleTable}
    {x_rc x_in x_out v_re : SourceValue F} {h₁ h₂ : Heap F}
    (hnoColl : ∀ b₁ b₂ : ByteArray, Hashed callsA b₁ → Hashed callsA b₂ →
      Address.blake3Pure b₁ = Address.blake3Pure b₂ → b₁ = b₂)
    (hadm : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨bAddr, tb⟩ = .ok t)
    (hsub_re : ∀ cl ∈ cs_re, cl ∈ callsA)
    (hrc : Claim.RCLimRep t bAddr (some 80) h₁ x_rc)
    (hin : BaseSeams.addr h₁ x_in input)
    (hout : BaseSeams.addr h₁ x_out output)
    (ev_re : ObsFn Obs.W "KernelEval::run_eval"
      [x_rc, x_in, x_out, .construct Obs.Names.«Options::Option<&[Field; 32]>» "None" []]
      h₁ v_re h₂ cs_re)
    (hni_in : ∀ raw c, Hashed callsA raw → Address.blake3Pure raw = input →
      Ixon.deConstant raw = .ok c → (∀ ax, c.info ≠ .axio ax) → ¬ InertAt t input)
    (hni_out : ∀ raw c, Hashed callsA raw → Address.blake3Pure raw = output →
      Ixon.deConstant raw = .ok c → (∀ ax, c.info ≠ .axio ax) → ¬ InertAt t output) :
    ∃ (Top : _root_.Address → Prop) (rank : _root_.Address → Nat),
      Claim.TopWalkCore callsA bAddr t [input, output]
        (Claim.runEnv ⟨bAddr, tb⟩ (t := t) callsA) (some 80) Top rank := by
  cases Obs.«KernelEval::run_eval».obs ev_re with
  | run v1 m2 cs12 v224 m225 cs227 m234 cs244 x_nlvls x_ty x_body v273 m274 cs284
      v311 m312 cs322 m343 v366 m369 cs377 cs406
      ev_rc1 sg1 ev_body ev_out hm343 ev_nf ev_eq hv366 ev_chk_out hcs =>
    subst hv366
    have ext_rc1 : Heap.Extends h₁ m2 := ev_rc1.heap_extends
    have hsub_sg1 : ∀ cl ∈ cs227, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_body : ∀ cl ∈ cs244, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_out : ∀ cl ∈ cs284, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    have hsub_chk_out : ∀ cl ∈ cs406, cl ∈ callsA := fun cl hcl =>
      hsub_re cl (by rw [hcs]; simp [hcl])
    -- 1. Extract `run_check_transitive` for `input` from `sg1`
    have h_in_rct : ∃ (cs_in : List (Call F)),
        Heap.Extends m2 m225 ∧
        ObsFn Obs.W "KernelClaim::run_check_transitive" [x_rc, x_in] m2 v224 m225 cs_in ∧
        (∀ cl ∈ cs_in, cl ∈ callsA) := by
      cases sg1 with
      | None cs_in _ ev_rct hcs_sg =>
        exact ⟨cs_in, ev_rct.heap_extends, ev_rct,
          fun cl hcl => hsub_sg1 cl (by rw [hcs_sg]; simp [hcl])⟩
      | Some _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ => exact absurd rfl (hne [] rfl)
    obtain ⟨cs_in, ext_sg1, ev_rct_in, hsub_in⟩ := h_in_rct
    have ext_0_225 : Heap.Extends h₁ m225 := ext_rc1.trans ext_sg1
    -- 2. Extract `run_check_transitive` for `output` from `ev_chk_out`
    have ext_0_369 : Heap.Extends h₁ m369 :=
      ext_0_225.trans (ev_body.heap_extends.trans (ev_out.heap_extends.trans
        ((by rw [hm343]; exact Heap.Extends.snoc m274 _ : Heap.Extends m274 m343).trans
          (ev_nf.heap_extends.trans ev_eq.heap_extends))))
    have h_out_rct : ∃ (cs_out_r : List (Call F)),
        ObsFn Obs.W "KernelClaim::run_check_transitive" [x_rc, x_out] m369 v_re h₂ cs_out_r ∧
        (∀ cl ∈ cs_out_r, cl ∈ callsA) := by
      cases Obs.«KernelEval::check_output».obs ev_chk_out with
      | None cs_out_r _ ev_rct hcs_co =>
        exact ⟨cs_out_r, ev_rct, fun cl hcl => hsub_chk_out cl (by rw [hcs_co]; simp [hcl])⟩
      | Some _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ => exact absurd rfl (hne [] rfl)
    obtain ⟨cs_out_r, ev_rct_out, hsub_out_r⟩ := h_out_rct
    -- 3. Closed walked-record lists for both `input` and `output`
    obtain ⟨-, recs_in, hmem_in, hcl_in, -⟩ :=
      Claim.run_check_transitive_lim_spec (hrc.mono ext_rc1) (BaseSeams.addr_mono ext_rc1 hin) ev_rct_in
    obtain ⟨-, recs_out, hmem_out, hcl_out, -⟩ :=
      Claim.run_check_transitive_lim_spec (hrc.mono ext_0_369) (BaseSeams.addr_mono ext_0_369 hout)
        ev_rct_out
    let recs := recs_in.map (Claim.TopRec.mono hsub_in) ++ recs_out.map (Claim.TopRec.mono hsub_out_r)
    have hcl_both : Claim.TopRecsClosed recs :=
      topRecsClosed_append (hcl_in.mono hsub_in) (hcl_out.mono hsub_out_r)
    -- 4. Build `ClaimableSeed` for `input` and `output`
    have hw0 : Claim.WalkedClaim callsA t (Claim.runEnv ⟨bAddr, tb⟩ (t := t) callsA) [] :=
      Claim.walkedClaim_envOfRecs (seeds := []) hnoColl [] hadm (by simp) (by intro r hr; cases hr)
    have hload0 : LoadedBy callsA (Claim.runEnv ⟨bAddr, tb⟩ (t := t) callsA) :=
      Claim.envOfRecs_loadedBy ⟨bAddr, tb⟩ callsA []
    have hS0 := LoadedReads.RunStore.of_walkedClaim hload0 hw0
    have hH0 := LoadedReads.hashedRecordsStored_of_walkedClaim hw0
    obtain ⟨ext_body, _, _, _, _, _, _, _, _, _, _, _, _, _, raw_in, c_in, _, hh_in, hba_in,
      hde_in, _, hnax_in, hlog_in, hown_in⟩ :=
      eval_body_seed_facts hS0 hH0 hsub_body (BaseSeams.addr_mono ext_0_225 hin) ev_body
    have hseed_in : Claim.ClaimableSeed callsA t input :=
      { notInert := hni_in raw_in c_in (Claim.hashed_mono hsub_body hh_in) hba_in hde_in hnax_in
        selfSafe := ⟨raw_in, c_in, Claim.hashed_mono hsub_body hh_in, hba_in, hde_in, hlog_in⟩
        ownerCase := ⟨raw_in, c_in, Claim.hashed_mono hsub_body hh_in, hba_in, hde_in,
          hown_in.imp id fun ⟨rawB, cb, _, hhB, hbaB, hdeB, _, hlogB⟩ =>
            ⟨rawB, cb, Claim.hashed_mono hsub_body hhB, hbaB, hdeB, hlogB⟩⟩ }
    obtain ⟨_, raw_out, c_out, _, _, hh_out, hba_out, hde_out, _, _, _, _, hlog_out, hown_out,
      hnax_out, _⟩ :=
      eval_output_seed_facts (BaseSeams.addr_mono (ext_0_225.trans ext_body) hout) ev_out
    have hseed_out : Claim.ClaimableSeed callsA t output :=
      { notInert := hni_out raw_out c_out (Claim.hashed_mono hsub_out hh_out) hba_out hde_out hnax_out
        selfSafe := ⟨raw_out, c_out, Claim.hashed_mono hsub_out hh_out, hba_out, hde_out, hlog_out⟩
        ownerCase := ⟨raw_out, c_out, Claim.hashed_mono hsub_out hh_out, hba_out, hde_out,
          Or.inl hown_out⟩ }
    refine ⟨_, _, Claim.topWalkCore_of_recs (b := ⟨bAddr, tb⟩) hnoColl hadm (Or.inl rfl)
      recs hcl_both (seeds := [input, output]) ?_ ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp only [recs, List.map_append, Claim.map_addr_topRec_mono]
        exact List.mem_append_left _ hmem_in
      · rcases List.mem_singleton.mp hx' with rfl
        simp only [recs, List.map_append, Claim.map_addr_topRec_mono]
        exact List.mem_append_right _ hmem_out
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hseed_in
      · rcases List.mem_singleton.mp hx' with rfl
        exact hseed_out

set_option maxRecDepth 100000 in
private theorem pinned_names_basis_eval (kind : Ix.Kernel.BasisKind) :
    ∀ n ∈ (kind.declsA (md := .anon)).map (·.name),
      n ∈ TableInhabit.basisRoleOrder.map Ix.Kernel.Key.role := by
  cases kind <;> decide +kernel

private def isNotDefnOrDPrj (c : Ixon.Constant) : Bool :=
  match c.info with
  | .defn _ => false
  | .dPrj _ => false
  | _ => true

set_option maxRecDepth 100000 in
private theorem basisRoles_committed_not_defn_dPrj :
    TableInhabit.basisRoleOrder.all (fun r =>
      match RoleVal.committedDefaultRoleTable.addressOf? r with
      | some a => RoleVal.committedPreludeList.any (fun e => e.1 == a && isNotDefnOrDPrj e.2)
      | none => false) = true := by
  decide +kernel

/-- No constant at an address whose record in `E₀` is `.defn` or `.dPrj` can be a `PinnedBasis`
constant (every basis role in `PreludePinned t` maps to a committed prelude row that is neither
`.defn` nor `.dPrj`). -/
private theorem not_pinnedBasis_of_eval_input
    {V : View} {extra : List ByteArray} {callsA : List (Call F)}
    {t : Ix.Kernel.RoleTable} {R E₀ : Ixon.Env} {envT env : Ix.Kernel.Env .anon}
    {input : _root_.Address} {c_in : Ixon.Constant} {ci : Ix.Kernel.ConstantInfo .anon}
    (ht : t.check = .ok ())
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hS : LoadedReads.RunStore callsA E₀)
    (hextra : ∀ x ∈ committedFootprint, x ∈ extra)
    (hnc : ¬ CollisionWith V extra R callsA)
    (hrec : recordOf E₀ input = some c_in)
    (hshape_in : (∃ d, c_in.info = .defn d) ∨ ∃ p, c_in.info = .dPrj p)
    (hf : env.find? (Core.keyOf t input) = some ci) :
    ¬ PinnedBasis ci := by
  rintro ⟨kind, hci_mem⟩
  have hname_ci : ci.name = Core.keyOf t input := WhnfAux.name_of_find hf
  obtain ⟨r, hr_mem, hr_eq⟩ : ∃ r ∈ TableInhabit.basisRoleOrder, ci.name = .role r := by
    have hm := pinned_names_basis_eval kind ci.name (List.mem_map.mpr ⟨ci, hci_mem, rfl⟩)
    obtain ⟨r, hr, he⟩ := List.mem_map.mp hm
    exact ⟨r, hr, he.symm⟩
  have hkey_r : Core.keyOf t input = .role r := hname_ci.symm.trans hr_eq
  have had_t : t.addressOf? r = some input :=
    Core.addressOf_of_keyOf (by unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl) hkey_r
  have had_c : RoleVal.committedDefaultRoleTable.addressOf? r = some input := by
    obtain ⟨b₀, t₀, hdef, hadm₀, hpin⟩ := hshape.prelude
    have ht₀ : t₀ = RoleVal.committedDefaultRoleTable :=
      RoleVal.admitBinding_committedDefault hdef hadm₀
    have hpre_all : ∀ ro ∈ TableInhabit.basisRoleOrder, ro ∈ IxVM.Consistency.preludeRoles := by
      decide
    have eq := hpin r (hpre_all r hr_mem)
    rw [ht₀] at eq
    exact eq.symm.trans had_t
  have hall := List.all_eq_true.mp basisRoles_committed_not_defn_dPrj r hr_mem
  rw [had_c] at hall
  obtain ⟨e, he_mem, he_ok⟩ := List.any_eq_true.mp hall
  obtain ⟨he_addr, he_not⟩ := Bool.and_eq_true _ _ |>.mp he_ok
  have he1 : e.1 = input := beq_iff_eq.mp he_addr
  have hp_comm : (e.1, Ixon.serConstant e.2) ∈ committedRows := by
    rw [StoreInhabit.committedRows_eq]
    exact List.mem_map.mpr ⟨e, he_mem, rfl⟩
  have hfp : Ixon.serConstant e.2 ∈ extra := hextra _ (Typing.committedRows_footprint hp_comm)
  have hcomm_hash : Address.blake3Pure (Ixon.serConstant e.2) = input := by
    rw [← he1]
    exact ClosedFacts.committedRows_hashed (e.1, Ixon.serConstant e.2) hp_comm
  have hcomm_dec : Ixon.deConstantExact (Ixon.serConstant e.2) = .ok e.2 :=
    (ClosedFacts.committedPrelude_rows e he_mem).2
  obtain ⟨lc, hget_lc, hdec_lc⟩ := Typing.recordOf_some hrec
  obtain ⟨hh_lc, hba_lc⟩ := hS.loaded.1 input lc hget_lc
  have hne_bytes : lc.rawBytes ≠ Ixon.serConstant e.2 := by
    intro heq
    rw [heq, hcomm_dec] at hdec_lc
    have hc_eq : e.2 = c_in := Except.ok.inj hdec_lc
    rw [← hc_eq] at hshape_in
    rcases hshape_in with ⟨d, hd⟩ | ⟨p, hp⟩
    · simp [isNotDefnOrDPrj, hd] at he_not
    · simp [isNotDefnOrDPrj, hp] at he_not
  exact hnc (Typing.collision_of_extra hfp hh_lc hne_bytes (hba_lc.trans hcomm_hash.symm))

/-- A `.muts` block cannot satisfy `CheckedLimAt` (because `Ingress::get_ci` has no `.muts` path). -/
private theorem checkedLimAt_not_muts {calls : List (Call F)} {bAddr a : _root_.Address}
    {t : Ix.Kernel.RoleTable} {E₀ : Ixon.Env} {lim : Option Nat}
    {c : Ixon.Constant} {ms : Array Ixon.MutConst}
    (hS : LoadedReads.RunStore calls E₀)
    (hrec : recordOf E₀ a = some c) (hms : c.info = .muts ms)
    (hchk : Claim.CheckedLimAt calls bAddr t a lim) : False := by
  obtain ⟨_, _, _, _, ap, _, _, _, cs_load, _, _, _, ha, _, ev_ld, _, hsub_ld, _⟩ := hchk
  obtain ⟨ab, hab, rfl⟩ := ha
  match Obs.«Ingress::get_ci».obs ev_ld with
  | .Defn_n0 (ev14 := ev14) (hc302 := hc) ..
  | .Defn_other (ev14 := ev14) (hc423 := hc) ..
  | .Axio (ev14 := ev14) (hc515 := hc) ..
  | .Quot (ev14 := ev14) (hc606 := hc) ..
  | .DPrj (ev14 := ev14) (hc675 := hc) ..
  | .IPrj (ev14 := ev14) (hc750 := hc) ..
  | .CPrj (ev14 := ev14) (hc851 := hc) ..
  | .RPrj (ev14 := ev14) (hc926 := hc) ..
  | .Recr (ev14 := ev14) (hc1071 := hc) .. =>
    obtain ⟨_, raw, c', _, hh, hba, _, hex, hrep, _⟩ :=
      Claim.load_verified_constant_de ⟨ab, hab, rfl⟩ ev14
    have hhh : Hashed calls raw :=
      Claim.hashed_mono (fun cl hcl => hsub_ld cl (by rw [hc]; simp [hcl])) hh
    have hc_eq : c' = c :=
      hS.record_eq ((hS.recordOf_eq_recordAt _).symm.trans hrec) hhh hba hex
    subst hc_eq
    obtain ⟨infoVal, _, _, _, _, hv_c, hinfo_r, _, _, _, _⟩ := hrep
    injection hv_c with _ _ hargs
    simp only [List.cons.injEq] at hargs
    rw [← hargs.1, hms] at hinfo_r
    obtain ⟨_, hv_bad, _⟩ := hinfo_r
    simp at hv_bad

/-- **Model-free ordinary fold exposing `UniformEnvInv` and `UsedRefsStored`**: runs
`IxVM_A.Ordinary.ordinaryFold` over `OrdinaryFamGraph`, `UniformUnitStep`, `UniformFamilyStep`,
and `UniformTwinStep` (zero `TwinFamily.FamilyRecsModeled`, zero `FamCallsModeled`), returning
the merged store `E`, final environment `env`, `OrdinaryFoldInv` (which carries
`UniformEnvInv.{u} t env` and provenance), seed coverage, and `UsedRefsStored` for every
top-walked `SourceSafe` record. -/
theorem ordinaryFold_with_uniformInv
    {t : Ix.Kernel.RoleTable} {R E₀ : Ixon.Env} {envT : Ix.Kernel.Env .anon}
    {seeds : List _root_.Address} {calls : List (Call F)} {bAddr : _root_.Address}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {V : View} {extra : List ByteArray} {lim : Option Nat}
    {fam twin : _root_.Address → Option _root_.Address}
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hfacts : IxVM_A.Ordinary.OrdinaryFacts.{u} t (fun _ => True) R envT)
    (ht : t.check = .ok ())
    (hb : Bounded calls) (hextra : ∀ x ∈ committedFootprint, x ∈ extra)
    (hnc : ¬ CollisionWith V extra R calls) (hS : LoadedReads.RunStore calls E₀)
    (hW : Claim.TopWalkCore calls bAddr t seeds E₀ lim Top rank)
    (hG : Typing.TopGraph t E₀ seeds Top rank)
    (hF : IxVM_A.Ordinary.OrdinaryFamGraph t envT E₀ Top rank fam twin)
    (hstep : ∀ A c, Top A → IxVM_A.Ordinary.Unclaimed fam A → recordOf E₀ A = some c →
      InLogic c → Typing.UnitKind c → fam A = none → twin A = none →
      IxVM_A.Ordinary.UniformUnitStep.{u} t envT E₀ A c)
    (hstepFam : ∀ A c rb crb rs, Top A → recordOf E₀ A = some c → InLogic c →
      Typing.UnitKind c → fam A = some rb → IxVM_A.Ordinary.OrdinaryFamRecRecord E₀ rb crb rs →
      IxVM_A.Ordinary.UniformFamilyStep.{u} t envT E₀ A c rb crb)
    (hstepTwin : ∀ A c B rb crb, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = some rb → recordOf E₀ rb = some crb →
      IxVM_A.Ordinary.UniformTwinStep.{u} t envT E₀ A c rb crb)
    (hstepTwinStored : ∀ A c B, Top A → recordOf E₀ A = some c → InLogic c →
      twin A = some B → fam B = none →
      IxVM_A.Ordinary.UniformUnitStep.{u} t envT E₀ A c) :
    ∃ (E : Ixon.Env) (env : Ix.Kernel.Env .anon),
      Typing.Merged E₀ R E ∧
      (∀ a c, recordOf E₀ a = some c → recordOf E a = some c) ∧
      (∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs) ∧
      Good ⟨E, env, t, lim⟩ calls ∧
      IxVM_A.Ordinary.OrdinaryFoldInv.{u} t E₀ R env ∧
      (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
      (∀ a ∈ seeds, ∀ a', SeedConstant E₀ a a' →
        ∃ ci, env.find? (Core.keyOf t a') = some ci ∧
          (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci)) ∧
      (∀ a c, Top a → Claim.SourceSafe E₀ a → recordOf E₀ a = some c →
        Decl.UsedRefsStored t env c) := by
  have htwf : t.wf = true := by
    unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  have hload : LoadedBy calls E₀ := hS.loaded
  have hdec : Ingress.EnvDecoded E₀ := hS.decoded
  obtain ⟨E, hM⟩ := Typing.merged_exists E₀ R
  have hrun : ∀ a c, recordOf E₀ a = some c → Ix.Cert.recordAt E a = some c :=
    fun a c h => hM.run_record hload hdec hextra hnc h
  have hrun_recOf : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c := by
    intro a c h
    have hat := hrun a c h
    have hdecE : Ingress.EnvDecoded E := hM.decoded hdec
    unfold Ix.Cert.recordAt at hat
    unfold recordOf
    cases hget : E.consts.get? a with
    | none => rw [hget] at hat; cases hat
    | some lc =>
      rw [hget] at hat
      dsimp only [Option.bind] at hat
      obtain ⟨c', hc', hde'⟩ := hdecE a lc hget
      rw [hc'] at hat
      have heq := Option.some.inj hat
      subst heq
      simp [hde', Except.toOption]
  have hrun_blob : ∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs :=
    fun a b h => hM.run_blob hload hnc h
  have hrec := Typing.records_agree hload hnc
  have hblob := Typing.blobs_agree hload hnc
  have hagree : IxVM_A.Ordinary.StoresAgree R E₀ := ⟨hrec, hblob⟩
  have hwhole := hfacts.whole E₀ hagree
  obtain ⟨us, hus⟩ := Typing.exists_list_of_records E₀
    (IxVM_A.Ordinary.OrdinaryUnit t envT E₀ Top fam)
    (fun A hA => hG.record A hA.1)
  have hprov₀ : ∀ ci ∈ (claimedEnv envT).consts,
      (∃ tbl, ci = .projInfo tbl) ∨ PinnedBasis ci ∨
        ∃ a, KeptIn t (storeOver E₀ R) (blobOver E₀ R) a ci :=
    Typing.provenance_over_witness hrec hblob hshape.reading.provenance
  have h₀ : IxVM_A.Ordinary.OrdinaryFoldInv.{u} t E₀ R envT := ⟨hfacts.envInv, hprov₀⟩
  obtain ⟨env, hinv, hext, hdone, -⟩ :=
    (IxVM_A.Ordinary.ordinaryFold.{u} t E₀ R rank fam twin).run h₀
      (IxVM_A.Ordinary.ordinary_owns_apart hG hF hus)
      (IxVM_A.Ordinary.ordinary_fresh_at hG hF hwhole hus)
      (IxVM_A.Ordinary.ordinary_needs_earlier hG hF hshape htwf hus)
      (IxVM_A.Ordinary.ordinary_fold_steps hG hF hshape htwf hroles hwhole hus
        hstep hstepFam hstepTwin hstepTwinStored)
  have hFI : IxVM_A.Ordinary.OrdinaryFoldInv.{u} t E₀ R env := hinv
  have hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts := hext
  have howner : ∀ {D x : _root_.Address} {cb : Ixon.Constant},
      Top D → recordOf E₀ D = some cb → InLogic cb → Typing.ConstAddrOf D cb x →
      ¬ IxVM_A.Ordinary.StoredAt t envT x →
      ∃ b ∈ us, IxVM_A.Ordinary.OrdinaryOwns E₀ fam b x := by
    intro D x cb hT hcb hlog hx hst
    rcases Classical.em (∃ B, fam B = some D) with ⟨B, hB⟩ | hne
    · obtain ⟨hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩ := hF.famUnit B D hB
      exact ⟨B, (hus B).mpr ⟨hF.famBlock B D hB, hUB, cB, hcB, hlogB, x₀, hx₀, hun⟩,
        ⟨cB, hcB, Or.inr ⟨D, cb, hB, hcb, hx⟩⟩⟩
    · exact ⟨D, (hus D).mpr ⟨hT, fun B hB => hne ⟨B, hB⟩, cb, hcb, hlog, x, hx, hst⟩,
        ⟨cb, hcb, Or.inl hx⟩⟩
  refine ⟨E, env, hM, hrun_recOf, hrun_blob,
    hM.good hload hshape.zeroFree hextra hnc hb env t lim, hFI, hextT, ?_, ?_⟩
  · -- Seed coverage
    intro a ha a' hsc
    have hTa := hG.seedsTop a ha
    obtain ⟨c, hc⟩ := hG.record a hTa
    obtain ⟨hlogc, hlogB⟩ := hG.seedLogic a ha c hc
    by_cases hst : IxVM_A.Ordinary.StoredAt t envT a'
    · obtain ⟨ci, hci, hname⟩ := hst
      have hfT := Typing.find_of_mem_nodup hshape.reading.nodup hci
      rw [hname] at hfT
      have hf := Typing.find_of_mem_nodup hFI.inv.nodup (hextT ci hci)
      rw [hname] at hf
      exact ⟨ci, hf, Typing.stored_provenance hroles hrec hblob hshape.reading.provenance hfT⟩
    · have hown : ∃ b ∈ us, IxVM_A.Ordinary.OrdinaryOwns E₀ fam b a' := by
        rcases hsc with ⟨haa, hnm⟩ | ⟨c', ms, i, m, hc', hms, hm, hx⟩
        · rw [haa] at hst; rw [haa]
          rcases Typing.kind_cases c with hsa | hpr | hbl
          · exact howner hTa hc hlogc (Or.inl ⟨rfl, hsa⟩) hst
          · obtain ⟨hTB, -⟩ := hG.owner a c hTa hc hpr
            obtain ⟨cb, hcb, hconst⟩ := hG.projMember a c hTa hc hpr
            exact howner hTB hcb (hlogB cb hcb) hconst hst
          · obtain ⟨ms, hms⟩ := hbl
            exact absurd hms (hnm c ms hc)
        · rw [hc] at hc'
          have hcc : c = c' := Option.some.inj hc'
          rw [← hcc] at hms
          exact howner hTa hc hlogc (Or.inr ⟨ms, i, m, hms, hm, hx⟩) hst
      obtain ⟨b, hb', hbo⟩ := hown
      obtain ⟨ci, hci, hname, hk⟩ := (hdone b hb').2 a' hbo
      have hf := Typing.find_of_mem_nodup hFI.inv.nodup hci
      rw [hname] at hf
      exact ⟨ci, hf, Or.inr hk⟩
  · -- `UsedRefsStored t env c` for every top-walked `SourceSafe` record
    intro a c hTa hsafeA hc i hi x hx
    have hused : Typing.UsedRef E₀ a x := ⟨c, i, hc, hi, by simpa using hx⟩
    have hstored_x : IxVM_A.Ordinary.StoredAt t env x := by
      rcases hG.closed a x hTa hused with ⟨hTx, _⟩ | hcov
      · by_cases hstT : IxVM_A.Ordinary.StoredAt t envT x
        · obtain ⟨ci, hci, hname⟩ := hstT
          exact ⟨ci, hextT ci hci, hname⟩
        · by_cases hcov' : Typing.Covered t x
          · obtain ⟨ci, hci, hname⟩ := Typing.covered_stored hshape htwf hcov'
            exact ⟨ci, hextT ci hci, hname⟩
          · obtain ⟨cx, hcx⟩ := hG.record x hTx
            have hnb := hW.refsNotBlock a x hTa hused hcov' cx hcx
            have hsafeX := hW.safeRefs a x hTa hsafeA hused hcov' cx hcx
            have hown_x : ∃ b ∈ us, IxVM_A.Ordinary.OrdinaryOwns E₀ fam b x := by
              rcases Typing.kind_cases cx with hsa | hpr | hbl
              · exact howner hTx hcx hsafeX.1 (Or.inl ⟨rfl, hsa⟩) hstT
              · obtain ⟨hTB, -⟩ := hG.owner x cx hTx hcx hpr
                obtain ⟨cb, hcb, hconst⟩ := hG.projMember x cx hTx hcx hpr
                exact howner hTB hcb (hsafeX.2 cb hcb) hconst hstT
              · exact absurd hbl hnb
            obtain ⟨b, hb', hbo⟩ := hown_x
            obtain ⟨ci, hci, hname, _⟩ := (hdone b hb').2 x hbo
            exact ⟨ci, hci, hname⟩
      · obtain ⟨ci, hci, hname⟩ := Typing.covered_stored hshape htwf hcov
        exact ⟨ci, hextT ci hci, hname⟩
    obtain ⟨ci, hci, hname⟩ := hstored_x
    have hf := Typing.find_of_mem_nodup hFI.inv.nodup hci
    rw [hname] at hf
    exact ⟨ci, hf⟩

/-- **Family-graph fold exposing `Decl.PrefixInv` and `UsedRefsStored`**: runs `Typing.familyFold`
with `FamilyRecsModeled` (identical to `Typing.typing_skeleton_core_family_modeled`), returning the
merged store `E`, final environment `env`, `FoldInv` (which includes `hFI.inv : Decl.PrefixInv`),
seed coverage, and `UsedRefsStored` for every top-walked `SourceSafe` record. -/
private theorem familyFold_with_prefixInv
    {t : Ix.Kernel.RoleTable} {R E₀ : Ixon.Env} {envT : Ix.Kernel.Env .anon}
    {seeds : List _root_.Address} {calls : List (Call F)} {bAddr : _root_.Address}
    {Top : _root_.Address → Prop} {rank : _root_.Address → Nat}
    {V : View} {extra : List ByteArray}
    {X : Ixon.Env → Ix.Kernel.Env .anon → Prop} {lim : Option Nat}
    {fam twin : _root_.Address → Option _root_.Address}
    {adv : _root_.Address → _root_.Address → Prop} {Inner : _root_.Address → Prop}
    (hshape : TableShape.{u} t (fun _ => True) R envT)
    (hinvL : ∀ E, Typing.RecordsFor R E → Decl.PrefixInv.{u} E t lim envT)
    (hwholeL : ∀ E, Typing.RecordsFor R E →
      ∀ (a B : _root_.Address) (c cb : Ixon.Constant) (ms : Array Ixon.MutConst),
        (envT.find? (IxVM.Consistency.keyOf t a)).isSome = true → Ix.Cert.recordAt E a = some c →
        Ix.Cert.ownerOf a c = B → B ≠ a → Ix.Cert.recordAt E B = some cb →
        cb.info = .muts ms → Typing.BlockStored t envT B ms)
    (hX : ∀ E, Typing.RecordsFor R E → X E envT)
    (ht : t.check = .ok ())
    (hb : Bounded calls) (hextra : ∀ x ∈ committedFootprint, x ∈ extra)
    (hnc : ¬ CollisionWith V extra R calls) (hS : LoadedReads.RunStore calls E₀)
    (hW : Claim.TopWalkCore calls bAddr t seeds E₀ lim Top rank)
    (hG : Typing.TopGraph t E₀ seeds Top rank)
    (hF : Typing.FamilyGraph t envT E₀ Top rank fam twin adv Inner)
    (hstepTop : ∀ E, Typing.StepCtx.{u} calls t R envT E₀ E → ∀ A c, Top A →
      Typing.Unclaimed fam A → recordOf E₀ A = some c → InLogic c → Typing.UnitKind c →
      fam A = none → twin A = none → Typing.UnitStep.{u} (X E) t envT E₀ E lim A c)
    (hstepInner : ∀ E, Typing.StepCtx.{u} calls t R envT E₀ E → ∀ A c, Inner A →
      Typing.Unclaimed fam A → recordOf E₀ A = some c → InLogic c → Typing.UnitKind c →
      fam A = none → twin A = none → Typing.UnitStep.{u} (X E) t envT E₀ E lim A c)
    (hstepFam : ∀ E, Typing.StepCtx.{u} calls t R envT E₀ E → ∀ A c rb crb rs, Top A →
      recordOf E₀ A = some c → InLogic c → Typing.UnitKind c → fam A = some rb →
      Typing.FamRecRecord E₀ rb crb rs →
      Typing.UnitStepFamily.{u} (fun env => X E env ∧ Typing.TwinFamily.FamilyRecsModeled t E₀ fam env)
        t envT E₀ E lim A c rb crb (adv A))
    (hstepTwin : ∀ E, Typing.StepCtx.{u} calls t R envT E₀ E → ∀ A c B rb crb,
      Typing.Walked Top Inner A → recordOf E₀ A = some c → InLogic c → twin A = some B →
      fam B = some rb → recordOf E₀ rb = some crb →
      Typing.UnitStepTwin.{u} (fun env => X E env ∧ Typing.TwinFamily.FamilyRecsModeled t E₀ fam env)
        t envT E₀ E lim A c rb crb)
    (hstepTwinStored : ∀ E, Typing.StepCtx.{u} calls t R envT E₀ E → ∀ A c B,
      Typing.Walked Top Inner A → recordOf E₀ A = some c → InLogic c → twin A = some B →
      fam B = none →
      Typing.UnitStep.{u} (fun env => X E env ∧ Typing.TwinFamily.FamilyRecsModeled t E₀ fam env)
        t envT E₀ E lim A c) :
    ∃ (E : Ixon.Env) (env : Ix.Kernel.Env .anon),
      Typing.Merged E₀ R E ∧
      (∀ a c, recordOf E₀ a = some c → recordOf E a = some c) ∧
      (∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs) ∧
      Good ⟨E, env, t, lim⟩ calls ∧
      Typing.FoldInv.{u} (fun env => X E env ∧ Typing.TwinFamily.FamilyRecsModeled t E₀ fam env)
        t E₀ R E lim env ∧
      (∀ ci ∈ envT.consts, ci ∈ env.consts) ∧
      (∀ a ∈ seeds, ∀ a', SeedConstant E₀ a a' →
        ∃ ci, env.find? (Core.keyOf t a') = some ci ∧
          (PinnedBasis ci ∨ KeptIn t (storeOver E₀ R) (blobOver E₀ R) a' ci)) ∧
      (∀ a c, Top a → Claim.SourceSafe E₀ a → recordOf E₀ a = some c →
        Decl.UsedRefsStored t env c) := by
  have htwf : t.wf = true := by
    unfold Ix.Kernel.RoleTable.wf; rw [ht]; rfl
  have hroles : (t.bound.toList.map (·.1)).Nodup := (Ix.Kernel.RoleTable.check_nodup ht).1
  have hload : LoadedBy calls E₀ := hS.loaded
  have hdec : Ingress.EnvDecoded E₀ := hS.decoded
  obtain ⟨E, hM⟩ := Typing.merged_exists E₀ R
  have hrf : Typing.RecordsFor R E := hM.recordsFor hload hdec hshape.committed hextra hnc
  have hrun : ∀ a c, recordOf E₀ a = some c → Ix.Cert.recordAt E a = some c :=
    fun a c h => hM.run_record hload hdec hextra hnc h
  have hrun_recOf : ∀ a c, recordOf E₀ a = some c → recordOf E a = some c := by
    intro a c h
    have hat := hrun a c h
    have hdecE : Ingress.EnvDecoded E := hM.decoded hdec
    unfold Ix.Cert.recordAt at hat
    unfold recordOf
    cases hget : E.consts.get? a with
    | none => rw [hget] at hat; cases hat
    | some lc =>
      rw [hget] at hat
      dsimp only [Option.bind] at hat
      obtain ⟨c', hc', hde'⟩ := hdecE a lc hget
      rw [hc'] at hat
      have heq := Option.some.inj hat
      subst heq
      simp [hde', Except.toOption]
  have hrun_blob : ∀ a bs, E₀.blobs.get? a = some bs → E.blobs.get? a = some bs :=
    fun a b h => hM.run_blob hload hnc h
  have hctx : Typing.StepCtx.{u} calls t R envT E₀ E :=
    ⟨hshape, hrf, hrun, hrun_blob,
      fun env lim => hM.good hload hshape.zeroFree hextra hnc hb env t lim⟩
  have hrec := Typing.records_agree hload hnc
  have hblob := Typing.blobs_agree hload hnc
  have hinvT : Decl.PrefixInv.{u} E t lim envT := hinvL E hrf
  have hwhole := hwholeL E hrf
  obtain ⟨us, hus⟩ := Typing.exists_list_of_records E₀ (Typing.IsUnit t envT E₀ Top Inner fam)
    (fun A hA => by obtain ⟨-, -, c, hc, -⟩ := hA; exact ⟨c, hc⟩)
  let X' : Ix.Kernel.Env .anon → Prop := fun env => X E env ∧ Typing.TwinFamily.FamilyRecsModeled t E₀ fam env
  have h₀ : Typing.FoldInv.{u} X' t E₀ R E lim envT :=
    ⟨hshape.reading.nodup, hinvT, ⟨hX E hrf, Typing.TwinFamily.familyRecsModeled_start hF⟩,
      Typing.provenance_over_witness hrec hblob hshape.reading.provenance⟩
  have hstep : ∀ A c, Typing.Walked Top Inner A → Typing.Unclaimed fam A →
      recordOf E₀ A = some c → InLogic c → Typing.UnitKind c → fam A = none → twin A = none →
      Typing.UnitStep.{u} X' t envT E₀ E lim A c := by
    intro A c hW' hU hc hlog hkind hfa htw
    rcases hW' with hT | hI
    · exact Typing.TwinFamily.unitStep_keepsFamilyRecsModeled hG hF hroles (Or.inl hT) hU hc
        (hstepTop E hctx A c hT hU hc hlog hkind hfa htw)
    · exact Typing.TwinFamily.unitStep_keepsFamilyRecsModeled hG hF hroles (Or.inr hI) hU hc
        (hstepInner E hctx A c hI hU hc hlog hkind hfa htw)
  obtain ⟨env, hinv, hext, hdone, -⟩ :=
    (Typing.familyFold.{u} X' t E₀ R E lim rank fam twin adv).run h₀
      (Typing.owns_apart_family hG hF hus) (Typing.fresh_at_family hG hF hwhole hrun hus)
      (Typing.needs_earlier_family hG hF hshape htwf hus)
      (Typing.fold_steps_family hG hF hshape htwf hroles hwhole hrun hus hstep
        (hstepFam E hctx) (hstepTwin E hctx) (hstepTwinStored E hctx))
  have hFI : Typing.FoldInv.{u} X' t E₀ R E lim env := hinv
  have hextT : ∀ ci ∈ envT.consts, ci ∈ env.consts := hext
  refine ⟨E, env, hM, hrun_recOf, hrun_blob,
    hM.good hload hshape.zeroFree hextra hnc hb env t lim, hFI, hextT, ?_, ?_⟩
  · -- Seed coverage (identical to `typing_skeleton_core_family`)
    intro a ha a' hsc
    have hTa := hG.seedsTop a ha
    obtain ⟨c, hc⟩ := hG.record a hTa
    obtain ⟨hlogc, hlogB⟩ := hG.seedLogic a ha c hc
    by_cases hst : Typing.StoredAt t envT a'
    · obtain ⟨ci, hci, hname⟩ := hst
      have hfT := Typing.find_of_mem_nodup hshape.reading.nodup hci
      rw [hname] at hfT
      have hf := Typing.find_of_mem_nodup hFI.nodup (hextT ci hci)
      rw [hname] at hf
      exact ⟨ci, hf, Typing.stored_provenance hroles hrec hblob hshape.reading.provenance hfT⟩
    · have hown : ∃ b ∈ us, Typing.FamOwns E₀ fam b a' := by
        rcases hsc with ⟨haa, hnm⟩ | ⟨c', ms, i, m, hc', hms, hm, hx⟩
        · rw [haa] at hst; rw [haa]
          rcases Typing.kind_cases c with hsa | hpr | hbl
          · exact Typing.owner_of_top_const hG hF hus hTa hc hlogc (Or.inl ⟨rfl, hsa⟩) hst
          · obtain ⟨hTB, -⟩ := hG.owner a c hTa hc hpr
            obtain ⟨cb, hcb, hconst⟩ := hG.projMember a c hTa hc hpr
            exact Typing.owner_of_top_const hG hF hus hTB hcb (hlogB cb hcb) hconst hst
          · obtain ⟨ms, hms⟩ := hbl
            exact absurd hms (hnm c ms hc)
        · rw [hc] at hc'
          have hcc : c = c' := Option.some.inj hc'
          rw [← hcc] at hms
          exact Typing.owner_of_top_const hG hF hus hTa hc hlogc
            (Or.inr ⟨ms, i, m, hms, hm, hx⟩) hst
      obtain ⟨b, hb', hbo⟩ := hown
      obtain ⟨ci, hci, hname, hk⟩ := (hdone b hb').2 a' hbo
      have hf := Typing.find_of_mem_nodup hFI.nodup hci
      rw [hname] at hf
      exact ⟨ci, hf, Or.inr hk⟩
  · -- `UsedRefsStored t env c` for every top-walked `SourceSafe` record
    intro a c hTa hsafeA hc i hi x hx
    have hused : Typing.UsedRef E₀ a x := ⟨c, i, hc, hi, by simpa using hx⟩
    have hstored_x : Typing.StoredAt t env x := by
      rcases hG.closed a x hTa hused with ⟨hTx, _⟩ | hcov
      · by_cases hstT : Typing.StoredAt t envT x
        · obtain ⟨ci, hci, hname⟩ := hstT
          exact ⟨ci, hextT ci hci, hname⟩
        · by_cases hcov' : Typing.Covered t x
          · obtain ⟨ci, hci, hname⟩ := Typing.covered_stored hshape htwf hcov'
            exact ⟨ci, hextT ci hci, hname⟩
          · obtain ⟨cx, hcx⟩ := hG.record x hTx
            have hnb := hW.refsNotBlock a x hTa hused hcov' cx hcx
            have hsafeX := hW.safeRefs a x hTa hsafeA hused hcov' cx hcx
            have hown_x : ∃ b ∈ us, Typing.FamOwns E₀ fam b x := by
              rcases Typing.kind_cases cx with hsa | hpr | hbl
              · exact Typing.owner_of_top_const hG hF hus hTx hcx hsafeX.1 (Or.inl ⟨rfl, hsa⟩) hstT
              · obtain ⟨hTB, -⟩ := hG.owner x cx hTx hcx hpr
                obtain ⟨cb, hcb, hconst⟩ := hG.projMember x cx hTx hcx hpr
                exact Typing.owner_of_top_const hG hF hus hTB hcb (hsafeX.2 cb hcb) hconst hstT
              · exact absurd hbl hnb
            obtain ⟨b, hb', hbo⟩ := hown_x
            obtain ⟨ci, hci, hname, _⟩ := (hdone b hb').2 x hbo
            exact ⟨ci, hci, hname⟩
      · obtain ⟨ci, hci, hname⟩ := Typing.covered_stored hshape htwf hcov
        exact ⟨ci, hextT ci hci, hname⟩
    obtain ⟨ci, hci, hname⟩ := hstored_x
    have hf := Typing.find_of_mem_nodup hFI.nodup hci
    rw [hname] at hf
    exact ⟨ci, hf⟩

/-! ## Section 6: Top-level `verify_claim_eval_sound` and `circuitComposed_eval_sound` -/

/-- **What an accepted native IxVM `Claim.eval` (`0xE3`, validator `3`, `axioms = none`,
`asm = none`) and an accepted `Claim.binding` sharing table address `a` establish together**:
either the two runs exhibited a BLAKE3 collision (with either claim's bytes, the committed
footprint, or the reader's view `V`), or the binding table is valid across all 80 groups and
`EvalSoundConclusion` holds for `(input, output)` — yielding consistent environment extension,
exact level-parameter & erased-type agreement, kernel `DefEq env 0 vIn vOut`, monomorphic
`Ix.DynamicLink.GroundedEval`, and semantic value equality in every `Ix.Kernel.Model W`. -/
def ComposedEvalSpec (callsA callsB : List (Call F)) (dA dB : Digest) : Prop :=
  ∀ (bytesB : ByteArray) (spec a : _root_.Address), Ix.Claim.de bytesB = .ok (.binding spec a) →
    packDigest (Address.blake3Pure bytesB) = dB →
    ∀ (bytesA : ByteArray) (ctx : Ix.ClaimContext) (input output : _root_.Address),
      Ix.Claim.de bytesA = .ok (.eval ctx input output none) →
      packDigest (Address.blake3Pure bytesA) = dA →
      InScopeEval (.eval ctx input output none) →
      ctx.binding = a →
      ∀ (V : View),
        V.HashedCollision (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
          ComposedWith.{u} (fun t R envT => EvalSoundConclusion.{u} callsA t R envT input output)
            callsB a

/-- **Source-level soundness of native IxVM `Claim.eval`** (`SourceSoundBounded`, nested over
the `binding` run and the `eval` run, mirroring `ComposedResidual.lean` without altering the
frozen `CircuitComposed` statement). -/
theorem verify_claim_eval_sound :
    SourceSoundBounded fun callsB dB =>
      SourceSoundBounded fun callsA dA => ComposedEvalSpec.{u} callsA callsB dA dB := by
  intro dB valueB heapB callsB evB hbB dA valueA heapA callsA evA hbA
    bytesB spec a deB dgB bytesA ctx input output deA dgA hscope hba V
  obtain ⟨_, _, hax_none, _⟩ := hscope
  have hcA : ∀ cl ∈ callsA, cl ∈ callsA ++ callsB := fun cl h => List.mem_append.mpr (Or.inl h)
  have hcB : ∀ cl ∈ callsB, cl ∈ callsA ++ callsB := fun cl h => List.mem_append.mpr (Or.inr h)
  -- 1. Discharge the binding run via the exact unconditional binding skeleton of `ComposedResidual`
  have hB : BindingSpecOn.{u} (Binding.OverWFam.{u} Typing.FormerOpenTraceAt) callsB dB :=
    Binding.binding_skeleton_overW
      (Binding.bindingClaimExport_of_table_and_stores Binding.loadedTableAdmits
        Binding.loadedTablePinsPrelude Binding.FamilyRecon.groupStoresOfRun_closed
        dB valueB heapB callsB evB hbB)
      (Binding.basisOverW_bindingRun Typing.FormerOpenTraceAt callsB)
      (Binding.admitsChain_bindingRun callsB)
      (Binding.admitsReadsChain_bindingRun callsB)
      (fun _ _ _ h => h.families)
      (Binding.groupClosureFamily_of_steps Binding.closureUnitSteps_bindingRun
        (Typing.FamilyAlias.closureFamilySteps_of_checkRow Typing.FamilyAlias.closureFamilyCheck_of_run)
        Typing.TwinFamily.closureTwinSteps_closed callsB)
      (Binding.groupWithoutRoleUnit_bindingRun.{u} callsB)
      (Binding.operationRoleUnitW_of_projFree.{u} Binding.certProjFree_bindingRun callsB)
      (Binding.standardAxiomRoleUnitW_closed callsB)
  rcases hB bytesB spec a deB dgB V with hcolB | ⟨tb, t, R, envT, htb, hadm, hall, hloadB, hW_tbl⟩
  · exact Or.inl (hashedCollision_mono (fun x hx => Or.inl (List.mem_cons_of_mem _ hx)) hcB hcolB)
  -- Also extract `RoleVal.ValidateBindingIn callsB a` for inert-role exclusion on `input`/`output`
  rcases IxVM_A.Ordinary.BindingAux.bindingClaimDecodes_of_run evB bytesB spec a deB dgB V with
    hcolB2 | hvalB
  · exact Or.inl (hashedCollision_mono (fun x hx => Or.inl (List.mem_cons_of_mem _ hx)) hcB hcolB2)
  -- Split off global collision on `callsA ++ callsB`
  by_cases hcollAll : V.HashedCollision (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB)
  · exact Or.inl hcollAll
  -- Translate `¬ CollisionWith V (bytesA :: tb :: committedFootprint) R callsA` from `¬ hcollAll`
  have heA : ∀ x ∈ bytesA :: tb :: committedFootprint,
      x ∈ bytesA :: bytesB :: committedFootprint ∨ Hashed (callsA ++ callsB) x := by
    intro x hx
    rcases List.mem_cons.mp hx with h1 | hx'
    · exact Or.inl (List.mem_cons.mpr (Or.inl h1))
    · rcases List.mem_cons.mp hx' with h2 | h3
      · rw [h2]; exact Or.inr (Claim.hashed_mono hcB htb)
      · exact Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3))
  have hncA : ¬ CollisionWith V (bytesA :: tb :: committedFootprint) R callsA := by
    intro hcolA
    apply hcollAll
    rcases hcolA with hcol1 | hcol2 | hcol3
    · exact hashedCollision_mono heA hcA hcol1
    · obtain ⟨x, held, bytes, hR, hh, hne, hx⟩ := hcol2
      have hheldB : Hashed callsB held ∧ Address.blake3Pure held = x := by
        rcases hR with ⟨lc, hl, rfl⟩ | hbl
        · exact hloadB.1 x lc hl
        · exact hloadB.2 x held hbl
      exact Or.inl ⟨x, held, bytes, Or.inr (Or.inr ⟨Claim.hashed_mono hcB hheldB.1, hheldB.2⟩),
        Claim.hashed_mono hcA hh, hne, hx⟩
    · obtain ⟨x, held, image, hR, ⟨blk, cb, ms, hblk, hdec, hms, himg⟩, hne, hx⟩ := hcol3
      have hheldB : Hashed callsB held ∧ Address.blake3Pure held = x := by
        rcases hR with ⟨lc, hl, rfl⟩ | hbl
        · exact hloadB.1 x lc hl
        · exact hloadB.2 x held hbl
      exact Or.inr (Or.inl ⟨x, held, image, blk, cb, ms,
        Or.inr (Or.inr ⟨Claim.hashed_mono hcB hheldB.1, hheldB.2⟩),
        Claim.hashed_mono hcA hblk, hdec, hms, himg, hne, hx⟩)
  have hnoCollA : ∀ b₁ b₂ : ByteArray, Hashed callsA b₁ → Hashed callsA b₂ →
      Address.blake3Pure b₁ = Address.blake3Pure b₂ → b₁ = b₂ := by
    intro b₁ b₂ h₁ h₂ heq
    by_contra hne
    exact hncA (Typing.collision_of_run h₁ h₂ hne heq)
  -- 2. Decode the `eval` claim and extract `KernelEval::run_eval(rc, input, output, None)`
  have hadm' : Ix.Kernel.Admission.admitBinding Address.admissionHash ⟨ctx.binding, tb⟩ = .ok t := by
    rw [hba]; exact hadm
  rcases verify_claim_decode_eval_spec evA deA dgA hax_none (V := V) hadm' with
    hcolDec | ⟨h₁, h₂, x_rc, x_in, x_out, v_re, cs_re, hrc, hin, hout, ev_re, hsub_re⟩
  · exact Or.inl (hashedCollision_mono heA hcA hcolDec)
  -- 3. Build `TopWalkCore` and `Claim.TopWalk` on `[input, output]`
  obtain ⟨Top₀, rank₀, hW₀⟩ := eval_topWalkCore_of_run_eval hnoCollA hadm' hsub_re
    hrc hin hout ev_re
    (fun raw c hh hba' hde hnax =>
      not_inert_of_validateBinding_nonAxio hcollAll hvalB htb hadm hh hba' hde hnax)
    (fun raw c hh hba' hde hnax =>
      not_inert_of_validateBinding_nonAxio hcollAll hvalB htb hadm hh hba' hde hnax)
  let E₀ : Ixon.Env := Claim.runEnv ⟨ctx.binding, tb⟩ (t := t) callsA
  let Top : _root_.Address → Prop := Claim.TopReach t E₀ [input, output]
  have hW_reach : Claim.TopWalkCore callsA ctx.binding t [input, output] E₀ (some 80) Top rank₀ :=
    hW₀.restrictReach
  have hG_reach : Typing.TopGraph t E₀ [input, output] Top rank₀ :=
    hW₀.reach_graph hW₀.safeRefs
  have hWalk₀ : Claim.TopWalk callsA t [input, output] E₀ (some 80) Top rank₀ :=
    ⟨ctx.binding, hW_reach, hG_reach⟩
  have hS : LoadedReads.RunStore callsA E₀ := hW_reach.runStore
  have hH : LoadedReads.HashedRecordsStored callsA E₀ := hW_reach.hashedStored
  -- 4. Instantiate `Typing.familySteps_closedWF` with the exact unconditional steps of `ComposedResidual`
  have ht : t.check = .ok () :=
    ((Ix.Kernel.Admission.admitBinding_ok_iff _ _ t).mp hadm).wellFormed
  have hextra : ∀ x ∈ committedFootprint, x ∈ bytesA :: tb :: committedFootprint :=
    fun x hx => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)
  have hF_bd : Binding.BoundaryFacts t (fun _ => True) R envT := hW_tbl.facts.1.1
  obtain ⟨Reg, hR_reg⟩ := hW_tbl.facts.1.2
  obtain ⟨famOf, hSF⟩ := hW_tbl.facts.2
  have hc_lim : Binding.Carried (some 80) := Binding.carried_of_typingLim (Or.inl rfl)
  obtain ⟨E_m, hM_m⟩ := Typing.merged_exists E₀ R
  have hctx_m : Typing.StepCtx.{u} callsA t R envT E₀ E_m :=
    ⟨hW_tbl.shape,
      hM_m.recordsFor hS.loaded hS.decoded hW_tbl.shape.committed hextra hncA,
      fun a c h => hM_m.run_record hS.loaded hS.decoded hextra hncA h,
      fun a b h => hM_m.run_blob hS.loaded hncA h,
      fun env lim => hM_m.good hS.loaded hW_tbl.shape.zeroFree hextra hncA hbA env t lim⟩
  have hEnvWF : Ix.Kernel.EnvWF envT :=
    (hR_reg E_m hctx_m.recordsFor (some 80) hc_lim (Typing.limWithin_all t (some 80))).prefixInv.store.store.wf
  have hstepsA : Typing.FamilyStepsFamFull.{u} Typing.FormerOpenTraceAt callsA (Claim.TopWalk callsA) :=
    Typing.familySteps_closedWF
      Typing.storedFormAt_recon
      (Typing.innerStepsChecked_of_kinds
        (Typing.nativeBlockTelescope_checked Typing.linkLaws_formerOpenTrace Core.projGuardRunReading))
      (Typing.FamilyAlias.familyBlockRow_of_check Typing.linkLaws_formerOpenTrace
        Typing.FamilyAlias.familyBlockCheckRow_of_run)
      Typing.TwinFamily.familyTwinWF_closed
      (standaloneDefinition_foldExtra Typing.linkLaws_formerOpenTrace)
      (standaloneTheoremOrOpaque_foldExtra Typing.linkLaws_formerOpenTrace)
      (standaloneRecursor_of_freshNotBasis freshRecursorMajorNotBasis_walked)
      (definitionBlock_of_nonempty (definitionBlock_foldExtra Typing.linkLaws_formerOpenTrace))
      (Typing.nativeBlockTelescope_walked Typing.linkLaws_formerOpenTrace Core.projGuardRunReading)
      Typing.nativeBlockAlias_walked
      nativeBlockOtherTelescope_step
      callsA
      (Typing.FamCallsModeled.of_verifyClaim evA)
  obtain ⟨rank', fam, twin, adv, Inner, hWalk', hFG, hTopStep, hInnerStep, hFamStep, hTwinStep,
    hTwinStoredStep⟩ :=
    hstepsA t [input, output] E₀ (some 80) Top rank₀ hWalk₀ R envT hW_tbl.shape famOf hSF
      (Typing.records_agree hS.loaded hncA) ⟨E_m, hctx_m⟩ hEnvWF hF_bd.whole
  obtain ⟨bAddr', hW', hG'⟩ := hWalk'
  -- 5. Run `familyFold_with_prefixInv` to obtain `E`, `env`, `hFI.inv : PrefixInv`, and `UsedRefsStored`
  obtain ⟨E, env, hM, hrun_rec, hrun_blob, hgood, hFI, hextT, hseeds, hused⟩ :=
    familyFold_with_prefixInv (X := fun E => Typing.FoldExtra.{u} Typing.FormerOpenTraceAt t E)
      hW_tbl.shape
      (fun E hE => (hR_reg E hE (some 80) hc_lim (Typing.limWithin_all t (some 80))).prefixInv)
      hF_bd.whole
      (fun E hE => (hR_reg E hE (some 80) hc_lim (Typing.limWithin_all t (some 80))).extra)
      ht hbA hextra hncA hS hW' hG' hFG hTopStep hInnerStep hFamStep hTwinStep hTwinStoredStep
  -- 6. Discharge the `run_eval_sound` side conditions (`hchk_in`, `hchk_out`, `hused_in`, `hused_out`, `hnot_pin_in`)
  have hT_in : Top input := hW_reach.seedsTop input (by simp)
  have hT_out : Top output := hW_reach.seedsTop output (by simp)
  have hsafe_in : Claim.SourceSafe E₀ input := fun c hc => hW_reach.seedLogic input (by simp) c hc
  have hsafe_out : Claim.SourceSafe E₀ output := fun c hc => hW_reach.seedLogic output (by simp) c hc
  have hchk_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Claim.CheckedAtFull callsA ctx.binding t input) ∧
      (∀ p cb ms k d, c.info = .dPrj p → recordOf E₀ p.block = some cb → cb.info = .muts ms →
        p.idx.toNat = k → ms[k]? = some (.defn d) →
        Claim.MutsMemberCheckedAtFull callsA ctx.binding t p.block ms k) := by
    intro c hc
    refine ⟨fun d hd => ?_, fun p cb ms k d hp hcb hms hk hget => ?_⟩
    · obtain ⟨c', hc', hch⟩ := hW_reach.checked input hT_in
      have hcc : c' = c := Option.some.inj (hc'.symm.trans hc)
      subst hcc
      rcases hch with ⟨ms, hms, _⟩ | hcl
      · rw [hd] at hms; cases hms
      · exact ⟨80, hcl⟩
    · have hT_blk : Top p.block := by
        have ho := (hW_reach.owner input c hT_in hc (Or.inl ⟨p, hp⟩)).1
        simpa [Ix.Cert.ownerOf, hp] using ho
      obtain ⟨cb', hcb', hch⟩ := hW_reach.checked p.block hT_blk
      have hcc : cb' = cb := Option.some.inj (hcb'.symm.trans hcb)
      subst hcc
      rcases hch with ⟨ms', hms', hmem⟩ | hcl
      · have hms_eq : ms' = ms := Ixon.ConstantInfo.muts.inj (hms'.symm.trans hms)
        subst hms_eq
        have hk_lt : k < ms'.size := by
          by_contra hge
          rw [Array.getElem?_eq_none (Nat.le_of_not_lt hge)] at hget
          cases hget
        exact ⟨80, hmem k hk_lt⟩
      · exact absurd hcl (checkedLimAt_not_muts hS hcb hms)
  have hchk_out : Claim.CheckedAtFull callsA ctx.binding t output := by
    obtain ⟨c', hc', hch⟩ := hW_reach.checked output hT_out
    rcases hch with ⟨ms, hms, _⟩ | hcl
    · exfalso
      cases Obs.«KernelEval::run_eval».obs ev_re with
      | run _ m2 _ _ m225 _ _ cs244 _ _ _ _ _ cs284 _ _ _ _ _ _ _ _
          ev_rc1 sg1 ev_body ev_out _ _ _ _ _ hcs_re =>
        have ext_sg1 : Heap.Extends m2 m225 := by
          cases sg1 with
          | None _ _ ev_rct _ => exact ev_rct.heap_extends
          | Some _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ => exact absurd rfl (hne [] rfl)
        have ext_0_234 : Heap.Extends h₁ _ :=
          ev_rc1.heap_extends.trans (ext_sg1.trans ev_body.heap_extends)
        obtain ⟨_, raw_o, c_o, d_o, hsz_o, hh_o, hba_o, hde_o, hex_o, hc_o_info, _⟩ :=
          eval_output_seed_facts (BaseSeams.addr_mono ext_0_234 hout) ev_out
        have hsub_o : ∀ cl ∈ cs284, cl ∈ callsA := fun cl hcl =>
          hsub_re cl (by rw [hcs_re]; simp [hcl])
        have hrec_o : recordOf E₀ output = some c_o := by
          have h1 := Claim.recordOf_hashed hS hH (Claim.hashed_mono hsub_o hh_o) hsz_o hde_o hex_o
          rwa [hba_o] at h1
        rw [hrec_o] at hc'
        have heq := Option.some.inj hc'
        subst heq; rw [hc_o_info] at hms; cases hms
    · exact ⟨80, hcl⟩
  have hused_in : ∀ c, recordOf E₀ input = some c →
      (∀ d, c.info = .defn d → Decl.UsedRefsStored t env c) ∧
      (∀ p cb, c.info = .dPrj p → recordOf E₀ p.block = some cb → Decl.UsedRefsStored t env cb) := by
    intro c hc
    refine ⟨fun _ _ => hused input c hT_in hsafe_in hc, fun p cb hp hcb => ?_⟩
    have hT_blk : Top p.block := by
      have ho := (hW_reach.owner input c hT_in hc (Or.inl ⟨p, hp⟩)).1
      simpa [Ix.Cert.ownerOf, hp] using ho
    have hsafe_blk : Claim.SourceSafe E₀ p.block := by
      intro cb' hcb'
      have hlog_cb' : InLogic cb' := by
        have h1 := (hsafe_in c hc).2 cb'
        exact h1 (by simpa [Ix.Cert.ownerOf, hp] using hcb')
      refine ⟨hlog_cb', fun cb'' hcb'' => ?_⟩
      obtain ⟨cb0, hcb0, hconst0⟩ := hG_reach.projMember input c hT_in hc (Or.inl ⟨p, hp⟩)
      simp only [Ix.Cert.ownerOf, hp] at hcb0 hconst0
      rw [hcb0] at hcb'
      have hcb_eq : cb0 = cb' := Option.some.inj hcb'
      subst hcb_eq
      rcases hconst0 with ⟨hpi, _⟩ | ⟨ms, _, _, hms, _, _⟩
      · have hne : p.block ≠ input := by
          intro heq
          have hlt := (hW_reach.owner input c hT_in hc (Or.inl ⟨p, hp⟩)).2
          simp only [Ix.Cert.ownerOf, hp, heq] at hlt
          exact Nat.lt_irrefl _ hlt
        exact absurd hpi.symm hne
      · simp only [Ix.Cert.ownerOf, hms] at hcb''
        rw [hcb0] at hcb''
        have heq := Option.some.inj hcb''
        subst heq; exact hlog_cb'
    exact hused p.block cb hT_blk hsafe_blk hcb
  have hused_out : ∀ c, recordOf E₀ output = some c → Decl.UsedRefsStored t env c :=
    fun c hc => hused output c hT_out hsafe_out hc
  have hnot_pin_in : ∀ ci, env.find? (Core.keyOf t input) = some ci → ¬ PinnedBasis ci := by
    intro ci hf
    cases Obs.«KernelEval::run_eval».obs ev_re with
    | run _ _ _ _ _ _ _ cs244 _ _ _ _ _ _ _ _ _ _ _ _ _ _
        ev_rc1 sg1 ev_body _ _ _ _ _ _ hcs_re =>
      have ext_0_225 : Heap.Extends h₁ _ :=
        ev_rc1.heap_extends.trans (by
          cases sg1 with
          | None _ _ ev_rct _ => exact ev_rct.heap_extends
          | Some _ _ _ _ _ _ _ _ _ _ _ hne _ _ _ _ _ _ _ => exact absurd rfl (hne [] rfl))
      have hsub_body : ∀ cl ∈ cs244, cl ∈ callsA := fun cl hcl =>
        hsub_re cl (by rw [hcs_re]; simp [hcl])
      obtain ⟨_, _, _, _, p9, v_ci, m2_b, cs_get, _, ev_get, _, hsub_get_b, hld_ci, hv_shape,
        raw_in, c_in, hsz_in, hh_in, hba_in, hde_in, hex_in, _⟩ :=
        eval_body_seed_facts hS hH hsub_body (BaseSeams.addr_mono ext_0_225 hin) ev_body
      have hrec_in : recordOf E₀ input = some c_in := by
        have h1 := Claim.recordOf_hashed hS hH (Claim.hashed_mono hsub_body hh_in) hsz_in hde_in hex_in
        rwa [hba_in] at h1
      obtain ⟨a_in, ha_in, hix_in⟩ := BaseSeams.addr_mono ext_0_225 hin
      have hshape_in : (∃ d, c_in.info = .defn d) ∨ ∃ p, c_in.info = .dPrj p := by
        let ShapeP : Prop := ∃ (raw' : ByteArray) (c' : Ixon.Constant),
          raw'.size < 4294967296 ∧ Hashed cs_get raw' ∧ Address.blake3Pure raw' = ixAddr a_in ∧
          Ixon.deConstant raw' = .ok c' ∧ Ixon.deConstantExact raw' = .ok c' ∧
          ((∃ d, c'.info = .defn d) ∨ ∃ p, c'.info = .dPrj p)
        have hraw_sh : ShapeP := by
          have hsub_sh : ∀ {tag vs}, loadValue m2_b p9 = .ok (.construct kciEnum tag vs) →
              IsEvalBodyTag tag → ShapeP := fun hld htag => by
            obtain ⟨r', c', hsz', hh', hba', hde', hex', hinfo'⟩ :=
              get_ci_evalBody_record_shape ha_in ev_get hld htag
            exact ⟨r', c', hsz', hh', hba', hde', hex',
              hinfo'.imp id fun ⟨p, _, _, _, _, _, hp, _⟩ => ⟨p, hp⟩⟩
          rcases hv_shape with ⟨_, _, hv⟩ | hv | ⟨_, hv⟩
          · exact hsub_sh (by rwa [hv] at hld_ci) (Or.inl rfl)
          · exact hsub_sh (by rwa [hv] at hld_ci) (Or.inr (Or.inl rfl))
          · exact hsub_sh (by rwa [hv] at hld_ci) (Or.inr (Or.inr rfl))
        obtain ⟨raw', c', _, hh', hba', hde', _, hinfo'⟩ := hraw_sh
        have hraw_e := hS.hashed_inj (Claim.hashed_mono hsub_body hh_in)
          (Claim.hashed_mono (fun cl hcl => hsub_body cl (hsub_get_b cl hcl)) hh')
          (hba_in.trans (hix_in.symm.trans hba'.symm))
        have hc_e : c_in = c' := by rw [hraw_e] at hde_in; exact Except.ok.inj (hde_in.symm.trans hde')
        rwa [hc_e]
      exact not_pinnedBasis_of_eval_input ht hW_tbl.shape hS hextra hncA hrec_in hshape_in hf
  -- 7. Conclude via `run_eval_sound_core`
  exact Or.inr ⟨tb, t, R, envT, htb, hadm, hall, hloadB, hW_tbl.shape,
    run_eval_sound_core ht hbA hS hH hsub_re hrun_rec hrun_blob hgood hFI.inv.scopedCoreFacts
      (Typing.claimedEnv_models_of_prefixInv hFI.inv hFI.nodup hFI.prov)
      (fun hfOut hnaIn hnaOut hty hdef =>
        model_eval_eq_of_prefixInv hFI.inv hFI.nodup hFI.prov hfOut hnaIn hnaOut hty hdef)
      hFI.nodup hextT hFI.prov hseeds hchk_in hchk_out hused_in hused_out hnot_pin_in
      hrc hin hout ev_re⟩

/-- **Circuit-level companion soundness theorem for native IxVM `Claim.eval`** (`0xE3`,
validator `3`, `axioms = none`, `asm = none`): lifted from `verify_claim_eval_sound` to
nested `CircuitSound` via `circuitSound_of_bounded circuitToSource`, alongside frozen
`IxVM.Consistency.CircuitComposed`. -/
theorem circuitComposed_eval_sound :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA => ComposedEvalSpec.{u} callsA callsB dA dB := by
  refine circuitSound_of_bounded circuitToSource ?_
  intro dB valueB heapB callsB evB hbB
  refine circuitSound_of_bounded circuitToSource ?_
  intro dA valueA heapA callsA evA hbA
  exact verify_claim_eval_sound.{u} dB valueB heapB callsB evB hbB dA valueA heapA callsA evA hbA

/-- **Circuit-level `Claim.eval` soundness over a `SelfHashed` view**: strengthens the
collision alternative of `circuitComposed_eval_sound` to `GenuineCollision`. -/
theorem circuitComposed_eval_sound_selfHashed :
    CircuitSound fun callsB dB =>
      CircuitSound fun callsA dA =>
        ∀ (bytesB : ByteArray) (spec a : _root_.Address),
          Ix.Claim.de bytesB = .ok (.binding spec a) →
          packDigest (Address.blake3Pure bytesB) = dB →
          ∀ (bytesA : ByteArray) (ctx : Ix.ClaimContext) (input output : _root_.Address),
            Ix.Claim.de bytesA = .ok (.eval ctx input output none) →
            packDigest (Address.blake3Pure bytesA) = dA →
            InScopeEval (.eval ctx input output none) →
            ctx.binding = a →
            ∀ (V : View), SelfHashed V →
              GenuineCollision V (bytesA :: bytesB :: committedFootprint) (callsA ++ callsB) ∨
                ComposedWith.{u}
                  (fun t R envT => EvalSoundConclusion.{u} callsA t R envT input output)
                  callsB a := by
  refine circuitSound_mono (fun callsB dB hA => ?_) circuitComposed_eval_sound.{u}
  refine circuitSound_mono (fun callsA dA hSpec => ?_) hA
  intro bytesB spec a deB dgB bytesA ctx input output deA dgA hsc hba V hV
  exact (hSpec bytesB spec a deB dgB bytesA ctx input output deA dgA hsc hba V).elim
    (fun hcol => Or.inl (hashedCollision_genuine hV hcol)) Or.inr

/-! ## Section 7: Kernel-axiom fence audit -/

/-- info: 'IxVM.Refinement.Endpoint.eval_nf_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.eval_nf_sound

/-- info: 'IxVM.Refinement.Endpoint.eval_nf_spine_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.eval_nf_spine_sound

/-- info: 'IxVM.Refinement.Endpoint.run_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.run_eval_sound

/-- info: 'IxVM.Refinement.Endpoint.verify_claim_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.verify_claim_eval_sound

/-- info: 'IxVM.Refinement.Endpoint.circuitComposed_eval_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.circuitComposed_eval_sound

/--
info: 'IxVM.Refinement.Endpoint.circuitComposed_eval_sound_selfHashed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms IxVM.Refinement.Endpoint.circuitComposed_eval_sound_selfHashed

open Lean Elab Command in
run_cmd do
  let roots : List Name := [
    ``IxVM.Refinement.Endpoint.eval_nf_sound,
    ``IxVM.Refinement.Endpoint.eval_nf_spine_sound,
    ``IxVM.Refinement.Endpoint.groundedEval_of_eval_defn,
    ``IxVM.Refinement.Endpoint.groundedEval_of_eval_thm,
    ``IxVM.Refinement.Endpoint.model_eval_eq_of_uniformInv,
    ``IxVM.Refinement.Endpoint.model_eval_eq_of_prefixInv,
    ``IxVM.Refinement.Endpoint.ordinaryFold_with_uniformInv,
    ``IxVM.Refinement.Endpoint.eval_body_seed_facts,
    ``IxVM.Refinement.Endpoint.eval_output_seed_facts,
    ``IxVM.Refinement.Endpoint.EvalSoundConclusion.toConsistentReadOver,
    ``IxVM.Refinement.Endpoint.run_eval_sound,
    ``IxVM.Refinement.Endpoint.verify_claim_decode_eval_spec,
    ``IxVM.Refinement.Endpoint.verify_claim_eval_sound,
    ``IxVM.Refinement.Endpoint.circuitComposed_eval_sound,
    ``IxVM.Refinement.Endpoint.circuitComposed_eval_sound_selfHashed
  ]
  let allowed : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  for r in roots do
    let axs ← Lean.collectAxioms r
    for a in axs do
      unless allowed.contains a do
        throwError "unexpected axiom {a} in {r} (axioms: {axs.toList})"
  let env ← getEnv
  let kernelAxs ← match Ix.Kernel.Audit.axiomsOf env roots.toArray with
    | .ok axs => pure axs
    | .error e => throwError m!"{e}"
  for a in kernelAxs do
    unless allowed.contains a do
      throwError "unexpected kernel-closure axiom {a} across eval-soundness roots"

end IxVM.Refinement.Endpoint
