module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate G2: Lean's uniform-occurrence check

Mirrors `check_uniform_ind_occs` (IC:124-164), which `add_inductive` runs on the declared
constructor types before anything else (IC:1248).

**What it rejects.** A constructor type in which some occurrence of a member of the block is
not applied to the block's universe levels and, as its first `nP` arguments, to the block's
parameters. At a subterm `t` that is `.const T us` applied to `args` with `T` a member:

* more than `nP` arguments: not judged at `t`; its function part (eventually `T` applied to
  exactly `nP` arguments) and its arguments are visited (IC:149-152);
* otherwise it must have exactly `nP` arguments, lie under at least `nP` binders, carry the
  levels `[param 0, …, param (n-1)]` exactly, and argument `i` must be the bound variable
  `offset - 1 - i` (IC:153-155); its arguments are not visited (IC:160).

Every subterm is visited (`for_each`, FE:108-146): both sides of an application, a binder's
domain at the current depth and its body one deeper, a `let`'s type, value and body (body one
deeper), a projection's argument.

**Correspondence.**
* `let`: the Ixon reader keeps `let` nodes (`Reader.convExpr`), so this walk sees exactly the
  declared type, lets intact, as Lean's `for_each` does. It must be given the record's
  declared type, not a ζ-reduced or annotated one.
* Levels: compared structurally, as Lean's `const_levels(fn) == lvls`. The block's levels in
  IxCK are `Level.param 0, …` and the Lean-to-Ixon compiler stores a parameter as itself, so
  an honest occurrence carries exactly those.
* Free variables: Lean rejects them in a declared type (`check_no_metavar_no_fvar`,
  IC:1243). The reader never produces one; this walk rejects one.
* Sharing nodes are expanded by the reader, so the walk sees the tree Lean's `for_each`
  walks; Lean's visit cache (FE:101-106) only skips repeated visits and changes no verdict.

**Circuit twin.** One pass over each declared constructor type: at every node a membership
test of the head against the `k` member keys, and at a member occurrence a comparison of at
most `nP` arguments and `n` levels. Linear in the size of the declared types times `k`.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- The parameter arguments of a member occurrence at depth `offset`: argument `i` is the
bound variable `offset - 1 - i` (IC:154-155). -/
def uniformArgs (offset : Nat) (i : Nat) : List (Expr md) → Bool
  | [] => true
  | a :: as =>
    (match a with
     | .bvar j => j + 1 + i == offset
     | _ => false) && uniformArgs offset (i + 1) as

/-- Is the member occurrence `T.{us} args` at depth `offset` uniform (IC:153-155)? -/
def uniformAt (lvls : List Level) (nP offset : Nat) (us : List Level)
    (args : List (Expr md)) : Bool :=
  args.length == nP && decide (nP ≤ offset) && decide (us = lvls) && uniformArgs offset 0 args

/-- The walk of `check_uniform_ind_occs` over one term at binder depth `offset`. -/
def uniformGo (names : List (Key md)) (lvls : List Level) (nP : Nat) :
    Nat → Expr md → Bool
  | offset, e@(.app f a) =>
    match appHead e with
    | .const n us =>
      if memKey names n then
        let args := appArgs e
        if args.length > nP then uniformGo names lvls nP offset f && uniformGo names lvls nP offset a
        else uniformAt lvls nP offset us args
      else uniformGo names lvls nP offset f && uniformGo names lvls nP offset a
    | _ => uniformGo names lvls nP offset f && uniformGo names lvls nP offset a
  | offset, .const n us => !memKey names n || uniformAt lvls nP offset us ([] : List (Expr md))
  | offset, .lam t b _ | offset, .forallE t b _ =>
    uniformGo names lvls nP offset t && uniformGo names lvls nP (offset + 1) b
  | offset, .letE t v b _ =>
    uniformGo names lvls nP offset t && uniformGo names lvls nP offset v &&
      uniformGo names lvls nP (offset + 1) b
  | offset, .proj _ _ e => uniformGo names lvls nP offset e
  | _, .fvar _ _ => false
  | _, .bvar _ | _, .sort _ | _, .lit _ => true

/-- **G2.** Every declared constructor type of the block passes `check_uniform_ind_occs`.

* `names`: the member keys, in stored order.
* `nLvls`: the block's level parameter count.
* `nP`: the block's declared parameter count.
* `ctorTypes`: the declared type of every constructor of every member, as read from the
  record (lets intact).

Rejects with Lean's message (IC:157-159) when an occurrence is not uniform. -/
def uniformOccs (names : List (Key md)) (nLvls nP : Nat) : List (Expr md) → Verdict
  | [] => .ok
  | t :: ts =>
    if uniformGo names (paramLevels nLvls) nP 0 t then uniformOccs names nLvls nP ts
    else .reject "invalid occurrence of datatype being declared: it must be applied to the \
      parameters and universe levels of the mutual declaration"

end Ix.Kernel.Inductives.Gate
