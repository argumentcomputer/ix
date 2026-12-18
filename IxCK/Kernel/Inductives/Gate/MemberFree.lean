module

public import IxCK.Kernel.Inductives.Gate.Syntax

@[expose] public section

/-!
# Gate: the executed member-freeness scan

The block's model reads the normal forms the positivity walk computed for each member
constructor (`MemberCtorD.tyN`, the walked constructor type with its recursive positions
replaced by hole variables) and needs that they name no member of the block.
`NfMemberFree.lean` proves it for the executed `whnf` (reduction introduces no member
constant). At
IxCK's rules tier that is false: a rule such as `Red.defEqClosed` relates a member-free
constant to a term naming a stored former. So the installer tests the normal forms it
relies on instead, with this scan.

**What it rejects.** A walked normal form in which a constant of the block occurs, including
inside a free variable's type annotation (a projection's structure name is not an
occurrence). The executed `whnf` is a function that, on a term naming no member, returns a
term naming none: Lean's kernel relies on the same fact ("reduction never creates an
occurrence of a datatype being declared", the comment at IC:132-133). So the scan rejects
no block Lean accepts; it exists so that the proof reads an executed test instead of an
induction over the rules.

**Where the installer calls it.** On each member constructor's walked type (`tyN`,
`BlockPass.nfs`), after the walk. A nested field's own normal form lies inside its member
constructor's `tyN`, so it is covered. Container frames' constructor types are not scanned:
the walk keeps them only in its table, with the holes moved back to the members they stand
for, so they name members by construction; the model consumes no member-freeness of them.

**Circuit twin.** One pass over each normal form with a membership test against the `k`
member keys at each constant: linear in their size times `k`.
-/

namespace Ix.Kernel.Inductives.Gate

open Ix.Kernel

/-- **The member-freeness scan.** No constant of `names` occurs in any of `nfs`, annotations
included. -/
def memberFree (names : List (Key md)) : List (Expr md) → Verdict
  | [] => .ok
  | e :: es =>
    if occDeep names e then .reject "a walked normal form names a member of the block"
    else memberFree names es

end Ix.Kernel.Inductives.Gate
