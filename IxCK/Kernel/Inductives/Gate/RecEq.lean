module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# The input's recursors against the generated ones, syntactically

Lean does not read a recursor from its input: it generates every recursor's type
(IC:795-819) and rules (IC:748-792), restoring nested occurrences in both (IC:1265-1289).
A record that carries a recursor therefore states Lean's recursor only when it equals the
generated one, which is how Lean's own replay compares them. `recursorsEq` compares each
input recursor with its generated twin, syntactically; the gate's tests run it.

The installer does not call it. Its G6 is `checkStoredRecs` (`BlockTail.lean`): at a member
major the stored recursor is compared with the generated one up to Lean's type-annotation
consumption (`leanRecEq`) and the stored type and rules are installed, with the generated
binders' data; at an auxiliary recursor of a nested block it is compared up to equivalent
levels (`eqUpToLevels`) and the generated one is installed.

**What it rejects.** An input recursor whose type, rule count, any rule's field count, or
any rule's right-hand side differs from the generated one. What it accepts is therefore the
generated recursor up to the equality below: besides Lean's own recursor, the recursors that
differ from it only in binder metadata or in a level spelled differently but equivalently
(Lean's replay rejects the latter). A `let` anywhere in an input recursor is compared as a
`let`, so it is rejected unless the generated recursor has the same one. Equality is Lean's
structural
`is_equal` (binder names and binder info ignored; IxCK's binder metadata likewise), with
levels compared by equivalence: the Lean-to-Ixon compiler stores every level through
`canonUniv`, and the generator builds levels by substitution, so the two spellings of a level
Lean would write identically can differ. An undecided level comparison declines.

Rules are compared by position: an Ixon rule has no constructor reference, and rule `j` of a
recursor belongs to constructor `j` of its class (IC:752, IC:788).

**Circuit twin.** One simultaneous walk of the two terms per recursor type and per rule,
with a level-equivalence test at each sort and constant: linear in the size of the
recursors, plus the level tests.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- A recursor as compared: its type and its rules (field count, right-hand side), in
constructor order. -/
structure RecTerms (md : Mode) where
  type : Expr md
  rules : List (Nat × Expr md)
  deriving Repr, Inhabited

/-- The rules agree pointwise. -/
def rulesEq : List (Nat × Expr md) → List (Nat × Expr md) → Option Bool
  | [], [] => some true
  | (n, r) :: rs, (n', r') :: rs' => optAnd (some (n == n')) (optAnd (eqUpToLevels r r') (rulesEq rs rs'))
  | _, _ => some false

/-- One recursor: the input's equals the generated one. -/
def recursorEq (input generated : RecTerms md) : Verdict :=
  match eqUpToLevels input.type generated.type with
  | none => .decline "level comparison undecided while comparing a recursor type"
  | some false => .reject "the recursor's type is not the generated one"
  | some true =>
    match rulesEq input.rules generated.rules with
    | none => .decline "level comparison undecided while comparing recursor rules"
    | some false => .reject "the recursor's rules are not the generated ones"
    | some true => .ok

/-- A family: recursor `j` of the input against generated recursor `j`. -/
def recursorsEq : List (RecTerms md) → List (RecTerms md) → Verdict
  | [], [] => .ok
  | i :: is, g :: gs => (recursorEq i g).andThen (recursorsEq is gs)
  | _, _ => .reject "the block does not carry the generated number of recursors"

end Ix.Kernel.Inductives.Gate
