module

public import IxCK.Kernel.Rules.Annot
public import IxCK.Kernel.Verify.Cached.StreamConsts
import IxCK.Kernel.Verify.Abstract
import IxCK.Kernel.Verify.Subst

public section

/-! # The syntax of annotated terms

The annotation rules permit substitution of either the raw let value
or its annotation. Both give exactly the capture-avoiding ζ reduct once
binder metadata is reset.
-/

namespace Ix.Kernel

open Expr

private def LetFree : Expr md → Prop
  | .app f a | .lam f a _ | .forallE f a _ => LetFree f ∧ LetFree a
  | .proj _ _ e => LetFree e
  | .letE .. => False
  | _ => True

private theorem LetFree.close {e : Expr md} (h : LetFree e) (d k : Nat) :
    LetFree (e.abstract1 d k) := by
  induction e generalizing k <;> simp_all [LetFree, abstract1]
  split <;> trivial

private theorem LetFree.zeta_eq {e : Expr md} (h : LetFree e) : e.zeta = e := by
  induction e <;> simp_all [LetFree, zeta]

private theorem annot_letFree {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e') :
    LetFree e' := by
  induction h with
  | bvar | fvar | sort | const | lit => trivial
  | app _ _ f a => exact ⟨f, a⟩
  | forallE _ _ t b | lam _ _ t b => exact ⟨t, b.close _ _⟩
  | proj _ ih | letE _ ih | letE' _ _ _ ih => exact ih

private theorem closed_resetMeta (e : Expr md) (k : Nat) :
    e.resetMeta.looseBVarsBounded k = e.looseBVarsBounded k := by
  induction e generalizing k <;> simp_all [resetMeta, looseBVarsBounded]

private theorem below_resetMeta (e : Expr md) (d : Nat) :
    fvarsBelow d e.resetMeta ↔ fvarsBelow d e := by
  induction e <;> simp_all [resetMeta, fvarsBelow]

/-- An annotated term is its source up to inlined lets and binder metadata.
The body of each binder is opened only after all outer binders are open. -/
theorem Rules.Annot.annotOf {d : Nat} {e e' : Expr md} (h : Rules.Annot d e e')
    (hb : e.looseBVarsBounded 0 = true) (hf : e.fvarsBelow d) : AnnotOf e e' := by
  induction h with
  | bvar | fvar | sort | const | lit => rfl
  | app _ _ f a =>
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    have hf₁ := f hb.1 hf.1
    have ha := a hb.2 hf.2
    simp only [AnnotOf, resetMeta, zeta] at hf₁ ha ⊢
    rw [hf₁, ha]
  | proj _ ih => exact congrArg (Expr.proj _ _) (ih hb hf)
  | @lam d t b t' b' _ _ _ _ iht ihb | @forallE d t b t' b' _ _ _ _ iht ihb =>
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [fvarsBelow] at hf
    have hfv : fvarsBelow (d + 1) (Expr.fvar d t') := Nat.lt_succ_self d
    have ht := iht hb.1 hf.1
    have body := ihb (looseBVarsBounded_instantiate1 b 0 hb.2)
      (fvarsBelow_instantiate1_gen hfv 0 (fvarsBelow_mono (Nat.le_succ d) hf.2))
    unfold AnnotOf at ht body ⊢
    have close : (b'.abstract1 d).resetMeta = b.zeta.resetMeta := by
      rw [resetMeta_abstract1, body, zeta_instantiate1 (s := Expr.fvar d t') rfl b 0]
      simp only [zeta]
      rw [resetMeta_instantiate1]
      exact instantiate1_abstract1_self _ 0
        (fvarsBelow_resetMeta d _ (fvarsBelow_zeta d b hf.2))
        (looseBVarsBounded_resetMeta _ 1 (looseBVarsBounded_zeta b 1 hb.2))
    simp only [zeta, resetMeta, ht, close]
  | @letE d t v b _ _ _ ih =>
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [fvarsBelow] at hf
    have body := ih (looseBVarsBounded_instantiate1_gen hb.1.2 hb.2)
      (fvarsBelow_instantiate1_gen hf.2.1 0 hf.2.2)
    simp only [AnnotOf, zeta] at body ⊢
    rw [body, zeta_instantiate1 hb.1.2 b 0,
      instantiate1Lift_eq_instantiate1 (looseBVarsBounded_zeta v 0 hb.1.2)]
  | @letE' d t v v' b _ _ val _ ihv ihb =>
    simp only [looseBVarsBounded, Bool.and_eq_true] at hb
    simp only [fvarsBelow] at hf
    have eq := ihv hb.1.2 hf.2.1
    unfold AnnotOf at eq
    have closed : v'.looseBVarsBounded 0 = true := by
      rw [← closed_resetMeta, eq, closed_resetMeta]
      exact looseBVarsBounded_zeta _ _ hb.1.2
    have below : fvarsBelow d v' := by
      rw [← below_resetMeta, eq, below_resetMeta]
      exact fvarsBelow_zeta d _ hf.2.1
    have body := ihb (looseBVarsBounded_instantiate1_gen closed hb.2)
      (fvarsBelow_instantiate1_gen below 0 hf.2.2)
    simp only [AnnotOf, zeta] at body ⊢
    rw [body, zeta_instantiate1 closed b 0, (annot_letFree val).zeta_eq,
      instantiate1Lift_eq_instantiate1 (looseBVarsBounded_zeta v 0 hb.1.2),
      resetMeta_instantiate1, resetMeta_instantiate1, eq]

private theorem reset_lift (e : Expr md) (d n : Nat) :
    (liftLooseBVars d n e).resetMeta = liftLooseBVars d n e.resetMeta := by
  induction e generalizing n <;> simp_all [liftLooseBVars, resetMeta]
  split <;> rfl

private theorem reset_instantiateLift (e v : Expr md) (n : Nat) :
    (e.instantiate1Lift v n).resetMeta = e.resetMeta.instantiate1Lift v.resetMeta n := by
  induction e generalizing n <;> simp_all [instantiate1Lift, resetMeta]
  split
  · exact reset_lift _ _ _
  · split <;> rfl

theorem Expr.resetMeta_zeta (e : Expr md) :
    e.zeta.resetMeta = e.resetMeta.zeta := by
  induction e <;> simp_all [zeta, resetMeta, reset_instantiateLift]

/-- Pre-annotation may supply any binder metadata. Agreement before the
annotation pass implies agreement on the ζ reduct it stores. -/
theorem Rules.Annot.annotOf_of_reset {d : Nat} {e pre stored : Expr md}
    (h : Rules.Annot d pre stored) (eq : pre.resetMeta = e.resetMeta)
    (hb : e.looseBVarsBounded 0 = true) (hf : e.fvarsBelow d) : AnnotOf e stored := by
  have hp : pre.looseBVarsBounded 0 = true := by
    rw [← closed_resetMeta, eq, closed_resetMeta, hb]
  have fp : pre.fvarsBelow d := by
    rw [← below_resetMeta, eq, below_resetMeta]
    exact hf
  have ann := h.annotOf hp fp
  unfold AnnotOf at ann ⊢
  rw [ann, resetMeta_zeta, eq, resetMeta_zeta]

end Ix.Kernel
