module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate: the block's parameters are read syntactically

Mirrors `get_params` (IC:1138-1146) as `elim_nested_inductive_fn` calls it (IC:1155,
IC:1168), before `add_inductive_fn` runs.

**What it rejects.** A block whose first member's declared type, or any member's declared
constructor type, has fewer than `nP` leading syntactic `∀` binders. Lean peels the
parameters off with `is_pi`, without reducing, and throws "invalid inductive datatype
declaration, incorrect number of parameters". A former whose type is a definition that
unfolds to a telescope is therefore rejected even though `check_inductive_types`, which
reduces to weak head normal form before each binder (IC:265, IC:283), would accept it.

Only the first member's type is read this way. The types of the other members are peeled by
`check_inductive_types` alone, with `whnf`, so a later member whose parameters sit behind a
definition is accepted by Lean, and by this check.

**Correspondence.** The Ixon reader keeps the declared type as stored, so `forallE` here is
Lean's `is_pi`; a `let` in front of a parameter stops the count, as in Lean.

**Circuit twin.** A walk down at most `nP` binders of one type and of each constructor type:
`O(nP · (1 + #ctors))`.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- Does `e` have at least `n` leading syntactic `∀` binders? -/
def hasPis : Nat → Expr md → Bool
  | 0, _ => true
  | n + 1, .forallE _ b _ => hasPis n b
  | _ + 1, _ => false

/-- Every type in the list has at least `n` leading `∀` binders. -/
def allHavePis (n : Nat) : List (Expr md) → Bool
  | [] => true
  | t :: ts => hasPis n t && allHavePis n ts

/-- **Parameters read syntactically.**

* `nP`: the block's declared parameter count;
* `firstType`: the declared type of the block's first member (stored order);
* `ctorTypes`: the declared types of all the block's constructors. -/
def paramsSyntactic (nP : Nat) (firstType : Expr md) (ctorTypes : List (Expr md)) : Verdict :=
  if hasPis nP firstType && allHavePis nP ctorTypes then .ok
  else .reject "invalid inductive datatype declaration, incorrect number of parameters"

end Ix.Kernel.Inductives.Gate
