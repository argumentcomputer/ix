module

public import IxCK.Kernel.Inductives.RecCheck
public import IxCK.Kernel.Semantics.Syntax

public section

/-!
# The target check's rule data, as functions of the run

The model's rule data (`ihs`, `Rb0`, …) are functions of the level
valuation and of the (recursor, constructor) position alone.  This file
RECOMPUTES every intermediate value of `targetRule` from the stored
data and pins them: at a `targetRecCheck` run, the `(j, i)`-th rule's run
record (`TargetRuleRun`) has exactly these witnesses.

The stored family, in the model's format, is `tgtRs out`: the checked
recursor, its annotated rules, the major's index count and its
constructors — the stage record's `rs`.
-/

namespace Ix.Kernel.Model

variable {md : Mode}
open Ix.Kernel.Semantics
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Env Expr Name Level ConstantVal ConstantInfo FEnv BlockShape TargetMajor)

section Defs

variable (mode : Ix.Kernel.CheckMode) (F : Nat) (fe : (FEnv md)) (p : (BlockShape md))
  (formerTys : List (Expr md))
  (out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md)))

/-- The `j`-th recursor's major (a member, or an outside container at its
instantiation). -/
@[expose] def tgtMajor (j : Nat) : (TargetMajor md) := (out.getD j default).2.1
/-- The `j`-th recursor's rule prefix and major index (its record's). -/
@[expose] def tgtRP (j : Nat) : Nat := (p.recs.getD j default).rP
/-- The `i`-th constructor of the `j`-th recursor's major. -/
@[expose] def tgtCtorOf (j i : Nat) : (ConstantVal md) × Nat := (tgtMajor out j).ctors.getD i default
/-- The `(j, i)`-th stored rule. -/
@[expose] def tgtRhsOf (j i : Nat) : (Expr md) := ((out.getD j default).2.2).getD i default
/-- The rule's width `rP + nF`. -/
@[expose] def tgtB (j i : Nat) : Nat := tgtRP p j + (tgtCtorOf out j i).2

/-- The constructor at the major's instantiation (`targetCtorAt`: a
member's stored at the block's levels, an outside container's
instantiated at the major's) and parameters (a member's: the recursor
type's first `nP` openers). -/
@[expose] def tgtCrest (j i : Nat) : (Expr md) :=
  (Ix.Kernel.instPisWith (tgtMajor out j).ds
    (Ix.Kernel.targetCtorAt (tgtMajor out j) (tgtCtorOf out j i).1)).getD default
/-- The rule's field openers. -/
@[expose] def tgtFieldFvs (j i : Nat) : List (Expr md) :=
  ((Ix.Kernel.openPisAtFvars (tgtCtorOf out j i).2 (tgtCrest out j i) (tgtRP p j)).map (·.1)).getD []
/-- The constructor's conclusion at the rule's field openers (its index
expressions are `getAppArgs.drop nPc`, the major's parameter count). -/
@[expose] def tgtCbody (j i : Nat) : (Expr md) :=
  ((Ix.Kernel.openPisAtFvars (tgtCtorOf out j i).2 (tgtCrest out j i) (tgtRP p j)).map (·.2)).getD
    default
variable (acval : Key md → (LevelParam → Nat) → AnnotTerm) (env : (Env md))

end Defs

end Ix.Kernel.Model

namespace Ix.Kernel.Model

open Ix.Kernel (FEnv BlockShape TargetMajor RecShape CheckMode)

/-! ## The pinning -/

section Pin

variable {mode : CheckMode} {F : Nat} {fe : (FEnv md)} {p : (BlockShape md)} {nested : Bool}
  {block : List (ConstantInfo md)} {cvTas : List (ConstantVal md)}
  {ctorsAs : List (List ((ConstantVal md) × Nat))}
  {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))}

/-- The recomputed constructor at a stored rule is the stored one. -/
theorem tgtCtorOf_at {out : List ((ConstantVal md) × (TargetMajor md) × List (Expr md))} {j : Nat}
    {r : (ConstantVal md) × List (Expr md) × Nat × List ((ConstantVal md) × Nat)}
    (hr : (tgtRs out)[j]? = some r) {i : Nat} {cA : (ConstantVal md) × Nat}
    (hcA : r.2.2.2[i]? = some cA) : tgtCtorOf out j i = cA := by
  simp only [tgtRs, List.getElem?_map] at hr
  cases ho : out[j]? with
  | none => rw [ho] at hr; exact nomatch hr
  | some t =>
    rw [ho] at hr
    obtain rfl := Option.some.inj hr
    simp only [tgtCtorOf, tgtMajor, List.getD_eq_getElem?_getD, ho, Option.getD_some]
    simp only at hcA
    rw [hcA, Option.getD_some]

end Pin

end Ix.Kernel.Model
