import IxCCCorrect.GroundRoot

/-!
# IxCC does not change what a program means

IxCC is the compiler. It first reads a Lean program into its own small language
and gives it an evaluator, `IxCC.Src.run`: this is what "the program computes"
means for everything IxCC produces afterwards (tour §6).

The theorem ties that evaluator to the kernel. If the program is `Grounded` in a
kernel environment and the evaluator returns a result, then in every model of
that environment the Lean constant applied to its arguments and the result mean
the same set. So a value IxCC computes is the value the logic assigns.

Proofs are omitted (`sorry`).
-/

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value CId Program Levels)
open IxCC.Grounding

universe w

variable {V : Type w} [Ix.Kernel.SetTheory V] {env : KEnv}
  {p : Program} {κ : CId → KKey} {lpsOf : CId → List Nat}
  {ann : IxCC.Src.Relevance.Ann} {Sl : List CId} {Inst : List (CId × Levels)} {root : CId}
  {res : FoTy}

/-- **What the evaluator returns is what the kernel means.** Let `p` be grounded
in `env` at `root`, a function of `ns.length` numbers. If `Src.run` returns the
finished result `v` on the arguments `ns`, then in every model `M` of `env` the
kernel constant of `root` applied to the numbers `ns`, and the kernel term of
`v`, both have a meaning and it is the same set. -/
theorem Grounded.same {ns : List Nat}
    (h : Grounded p env κ lpsOf ann Sl Inst root (List.replicate ns.length FoTy.nat) res)
    (M : Model V env) {k : Nat} {v : Value}
    (hrun : IxCC.Src.run p k root (ns.map Value.lit) = .ok v) (hcan : CanonAt p res v)
    (φ : LevelParam → Nat) (ρ : BVarIdx → V) :
    ∃ X, Denotes M.cval env φ ρ
        (Expr.mkAppN (.const (κ root) []) (ns.map fun n => (litE n : KExpr))) X ∧
      Denotes M.cval env φ ρ (canonTerm κ v) X :=
  sorry

end IxCC.Correct
