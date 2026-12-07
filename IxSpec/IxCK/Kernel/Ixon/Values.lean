import IxCK.Kernel.Denotes

/-! # Public value clauses (`ValueClauses`)

Extracted from `IxCK/Kernel/Ixon/Values.lean` (public specification only,
omitting the internal proof invariant `StrongModel` / `Model.EnvModelM`). -/

namespace Ix.Kernel.Cached

open Ix.Kernel

universe w

/-- **The public value clauses** of a model: every stored definition's value
denotes the constant, and a stored constant's value depends on the level
assignment only through its own level parameters. -/
def ValueClauses {V : Type w} [SetTheory V] {env : Env md} (M : Ix.Kernel.Model V env) : Prop :=
  (∀ (cv : ConstantVal md) (value : Expr md) (hint : ReducibilityHint),
    ConstantInfo.defnInfo cv value hint ∈ env.consts →
    ∀ (φ : LevelParam → Nat) (ρ : BVarIdx → V), Denotes M.cval env φ ρ value (M.cval cv.name φ)) ∧
  (∀ (n : Key md) (ci : ConstantInfo md), env.find? n = some ci →
    ∀ φ₁ φ₂ : LevelParam → Nat, (∀ p ∈ ci.toConstantVal.levelParams, φ₁ p = φ₂ p) →
      M.cval n φ₁ = M.cval n φ₂)

end Ix.Kernel.Cached
