import IxVM_A_Refinement.Binding.PinnedType
import IxCK.Kernel.Audit.Axioms

/-! # Denotation of two annotations at a level assignment

The annotation relation allows a binder's proof-relevance metadata to
change. Denotation depends on its evaluated regime. Zeta reduction is
already part of the relation, so two readings can be compared on the
resulting terms even when the declaration itself contains lets.
-/

set_option autoImplicit false

namespace IxVM.Refinement.Endpoint

open Ix.Kernel
open IxVM.Consistency (Annotates)

universe u

/-- Compare just the binder decisions at the given assignment. The two
annotations of a common term supply the structural correspondence. -/
def SameRegimes (φ : LevelParam → Nat) : Expr .anon → Expr .anon → Prop
  | .app f a, .app g b => SameRegimes φ f g ∧ SameRegimes φ a b
  | .lam a b m, .lam x y n | .forallE a b m, .forallE x y n =>
    regime φ m.pw = regime φ n.pw ∧ SameRegimes φ a x ∧ SameRegimes φ b y
  | .proj _ _ e, .proj _ _ e' => SameRegimes φ e e'
  | _, _ => True

/-- An annotation can be used in place of another one at any level
assignment on which their binders make the same decisions. -/
theorem annotation_denotes {W : Type u} [SetTheory W]
    {env : Env .anon} {cval : Key .anon → (LevelParam → Nat) → W}
    {φ : LevelParam → Nat} {ρ : BVarIdx → W} {v : W}
    {a b source : Expr .anon} (left : Annotates a source) (right : Annotates b source)
    (regimes : SameRegimes φ a b) (den : Denotes cval env φ ρ a v) :
    Denotes cval env φ ρ b v := by
  induction left generalizing b ρ v with
  | bvar | sort | const | lit => cases right; exact den
  | fvar => cases den
  | app _ _ ihf iha =>
    cases right with
    | app f arg =>
      rw [SameRegimes] at regimes
      cases den with
      | app df da => exact .app (ihf f regimes.1 df) (iha arg regimes.2 da)
  | lam _ _ iha ihb =>
    cases right with
    | lam dom body =>
      rw [SameRegimes] at regimes
      cases den with
      | lam hd hb hp =>
        rw [regimes.1]
        exact .lam (iha dom regimes.2.1 hd) (fun x hx => ihb body regimes.2.2 (hb x hx))
          (fun h => hp (regimes.1.trans h))
  | forallE _ _ iha ihb =>
    cases right with
    | forallE dom body =>
      rw [SameRegimes] at regimes
      cases den with
      | pi hd hb hp =>
        rw [regimes.1]
        exact .pi (iha dom regimes.2.1 hd) (fun x hx => ihb body regimes.2.2 (hb x hx))
          (fun h => hp (regimes.1.trans h))
  | proj _ ih =>
    cases right with
    | proj expr =>
      rw [SameRegimes] at regimes
      cases den with
      | proj_table entry he => exact .proj_table entry (ih expr regimes he)
      | proj_fst entry he => exact .proj_fst entry (ih expr regimes he)
      | proj_snd entry he => exact .proj_snd entry (ih expr regimes he)
  | letE _ ih =>
    cases right with
    | letE inner => exact ih inner regimes den

end IxVM.Refinement.Endpoint

#guard_kernel_axioms IxVM.Refinement.Endpoint.annotation_denotes [propext, Classical.choice, Quot.sound]
