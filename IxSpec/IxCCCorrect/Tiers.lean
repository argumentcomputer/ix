import IxCK.Kernel.Denotes
import IxCC.Ground.Syntax

set_option autoImplicit false

namespace IxCC.Correct

open IxCC.Grounding

/-- **Two kernel terms denote the same set in every model** of `kenv`, over every
set theory, at every level assignment and variable environment; and they do
denote. -/
def SameDenotation.{w} (kenv : KEnv) (e₁ e₂ : KExpr) : Prop :=
  ∀ (V : Type w) [Ix.Kernel.SetTheory V] (M : Ix.Kernel.Model V kenv)
    (φ : Ix.Kernel.LevelParam → Nat) (ρ : Ix.Kernel.BVarIdx → V),
    ∃ X, Ix.Kernel.Denotes M.cval kenv φ ρ e₁ X ∧ Ix.Kernel.Denotes M.cval kenv φ ρ e₂ X

end IxCC.Correct
