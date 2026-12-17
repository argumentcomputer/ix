module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate G5 and the K flag: Lean's elimination level and K target

Mirrors `elim_only_at_universe_zero` (IC:521-577) with `init_elim_level` (IC:579-592), and
`init_K_target` (IC:594-616), together with the level predicates they read: `is_not_zero`
(LV:160-172) and `normalizes_to_zero` (LV:174-187).

**What it decides.** Whether the block's recursors carry a fresh elimination level in front
of the block's (a large eliminator), and whether they are K-like. The installer compares
both with the input: the large/small choice with the recursors' level count (G5, both
directions: a large recursor where Lean's is small is rejected, and so is a small one where
Lean's is large), the K flag with every recursor record's `k` (G1).

Lean's rule, with `nTypes` the number of types of the declaration *after* the nested
auxiliary types are added (`m_ind_types` of `add_inductive_fn` runs on the auxiliary
declaration, IC:1252):
* if the first member's result level is never zero (`is_not_zero`), large;
* else if `nTypes > 1`, small; else if the first member has two or more constructors,
  small; else if it has none, large;
* else (one constructor) large exactly when every field whose sort does not normalize to
  zero occurs, as a bare bound variable, among the arguments of the constructor's result
  type. This applies whenever the sort may be zero, not only when it is zero.

K: `nTypes = 1`, the result level normalizes to zero, one constructor, and that
constructor's syntactic telescope has no binder past the parameters.

**Correspondence.**
* `is_not_zero` is `Level.isNeverZero` (the same four cases). Both predicates are exact
  semantic tests on levels (levels are monotone in their parameters, so a level that can be
  zero is zero at the all-zero assignment), so the Lean-to-Ixon compiler's `canonUniv`
  rewriting of stored levels changes neither verdict, and the installer may supply levels
  computed by IxCK's own inference: any level equivalent to Lean's gives Lean's answer.
* The result level is the sort at the end of the first member's former type after Lean's
  `whnf` telescope (IC:265-291); the field sorts are `sort_level(ensure_type(dom))` of each
  field domain (IC:559-560). The installer computes both; this module only decides.
* On a nested block Lean reads the auxiliary-rewritten constructor. Rewriting replaces a
  nested occurrence by an auxiliary type of the same sort and never touches the result
  type's arguments (an index mentioning the block is rejected, IC:395-398), so the declared
  constructor gives the same answer.
* "Occurs in the result" is Lean's `std::find` with structural `==` against a free
  variable: here, the field's bound variable `bvar (n - 1 - i)` among the result's arguments
  at depth `n`, the constructor's binder count.

**Circuit twin.** Two walks of one level, `#fields` zero tests and, at one constructor, a
membership test of each non-propositional field among the result's arguments:
`O(#fields · #resultArgs)`.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- Lean's `normalizes_to_zero` (LV:174-187): syntactic, and exact for "zero at every
assignment". -/
def normalizesToZero : Level → Bool
  | .zero => true
  | .param _ | .succ _ => false
  | .max a b => normalizesToZero a && normalizesToZero b
  | .imax _ b => normalizesToZero b

/-- Is the bound variable `j` one of `args`? -/
def bvarAmong (j : Nat) : List (Expr md) → Bool
  | [] => false
  | (.bvar i) :: as => i == j || bvarAmong j as
  | _ :: as => bvarAmong j as

/-- The fields of the single constructor that block a large eliminator: a field `i` (binder
`nP + i` of `n`) whose sort does not normalize to zero and whose bound variable is not among
the result's arguments (IC:556-575). `some true` when there is one. `none` when the field
sorts do not line up with the constructor's fields. -/
def fieldBlocksLarge (n nP : Nat) (resultArgs : List (Expr md)) :
    Nat → List Level → Option Bool
  | i, [] => if nP + i == n then some false else none
  | i, s :: ss =>
    if nP + i < n then
      if !normalizesToZero s && !bvarAmong (n - 1 - (nP + i)) resultArgs then some true
      else fieldBlocksLarge n nP resultArgs (i + 1) ss
    else none

/-- **`elim_only_at_universe_zero`** (IC:522-577): does the recursor eliminate only into
`Prop`?

* `resultLevel`: the first member's result level after the `whnf` telescope;
* `nTypes`: the number of members plus the number of nested auxiliary types;
* `nCtors0`: the first member's constructor count;
* `nP`: the block's parameter count;
* `ctor0`: the first member's first constructor's declared type (read only at one
  constructor);
* `fieldSorts`: that constructor's field sorts, in order (read only at one constructor).

`none` when `fieldSorts` does not have one entry per field. -/
def elimOnlyAtZero (resultLevel : Level) (nTypes nCtors0 nP : Nat) (ctor0 : Expr md)
    (fieldSorts : List Level) : Option Bool :=
  if Level.isNeverZero resultLevel then some false
  else if nTypes > 1 then some true
  else if nCtors0 > 1 then some true
  else if nCtors0 == 0 then some false
  else
    let n := piCount ctor0
    let resultArgs := appArgs (Expr.piResult ctor0)
    fieldBlocksLarge n nP resultArgs 0 fieldSorts

/-- **`init_K_target`** (IC:594-616). `ctor0` is the first member's first constructor's
declared type (read only when there is one constructor). -/
def kTarget (resultLevel : Level) (nTypes nCtors0 nP : Nat) (ctor0 : Expr md) : Bool :=
  nTypes == 1 && normalizesToZero resultLevel && nCtors0 == 1 && decide (piCount ctor0 ≤ nP)

/-- **G5.** The input's eliminator is Lean's: `inputLarge` (the recursors carry one more
level parameter than the block) must equal `!elimOnlyAtZero …`. -/
def elimLevel (inputLarge : Bool) (resultLevel : Level) (nTypes nCtors0 nP : Nat)
    (ctor0 : Expr md) (fieldSorts : List Level) : Verdict :=
  match elimOnlyAtZero resultLevel nTypes nCtors0 nP ctor0 fieldSorts with
  | none => .decline "field sorts do not match the constructor's fields"
  | some onlyZero =>
    if inputLarge == !onlyZero then .ok
    else if inputLarge then .reject "the recursor eliminates into every universe; Lean's eliminates only into Prop"
    else .reject "the recursor eliminates only into Prop; Lean's eliminates into every universe"

end Ix.Kernel.Inductives.Gate
