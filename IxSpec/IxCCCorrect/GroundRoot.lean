import IxCC.Ground.ExtraCheck
import IxCC.Src.Semantics
import IxCK.Kernel.Denotes

/-!
# When IxCC's reading of a program is grounded in the kernel

Definitions only: what the theorem `Grounded.same` is stated with.

IxCC reads a Lean program into its own small language (`IxCC.Src`) and runs it
with its own evaluator (`IxCC.Src.run`). `Grounded` collects the checks that tie
that reading back to the kernel environment the program came from.
-/

set_option autoImplicit false

namespace IxCC.Correct

open Ix.Kernel
open IxCC.Src (Value Slot Term CId Program Levels)
open IxCC.Grounding

/-- **A finished result of a first-order type**: a number at `Nat`; at an
enumeration `D`, a constructor of `D` with no parameter and no field. -/
def CanonAt (p : Program) : FoTy → Value → Prop
  | .nat, v => ∃ n : Nat, v = .lit n
  | .enum D, v => ∃ (c : CId) (ls : Levels) (ps : List Slot) (s : Bool) (lv i : Nat) (ty : Term),
      v = .con c ls ps [] ∧ p.decl? c = some (.ctor s lv D i 0 0 ty)

/-- The kernel term a finished result names: the number, or the constructor's constant. -/
def canonTerm (κ : CId → KKey) : Value → KExpr
  | .lit n => litE n
  | .con c _ _ _ => .const (κ c) []
  | _ => litE 0

/-- **The program `p` is grounded in the kernel environment `env`** at `root`.
`κ` maps each constant of `p` to its kernel name. The first five fields are
Boolean checks that IxCC runs (each `= true`); the last says the root is stored
in `env` at the first-order type `args → res`. -/
structure Grounded (p : Program) (env : KEnv) (κ : CId → KKey) (lpsOf : CId → List Nat)
    (ann : IxCC.Src.Relevance.Ann) (Sl : List CId) (Inst : List (CId × Levels)) (root : CId)
    (args : List FoTy) (res : FoTy) : Prop where
  check : groundCheckWPP p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  noCanon : noCanonAB p (selEnv p env κ Sl) κ Sl = true
  litDefs : litDefsB (selEnv p env κ Sl) = true
  inst : instCheckB p (selEnv p env κ Sl) κ lpsOf [root] Inst = true
  headRegime : headRegimeSB p (selEnv p env κ Sl) κ lpsOf ann Sl = true
  root : RootFacts p (selEnv p env κ Sl) κ ann (· ∈ Sl) root args res

end IxCC.Correct
