module

public import IxCK.Kernel.Inductives.BlockParts

@[expose] public section

/-!
# The recursor stage's elimination & K-rule gates (`BlockRec` — Gate G5 & G1)

Implements Lean `v4.34.1`'s exact **two-way** `elim_only_at_universe_zero`
criterion (`inductive.cpp:522-577`, Gate G5 in `R30 §1`) and K-like rule flag
check (`IC:594-616`, Gate G1 + `StreamRecs.lean:206-295`):

* **Gate G5 (two-way `elim_only_at_universe_zero`)**:
  - Counts `totalTypes := p.k + auxCount` (members + auxiliary nested types).
  - If `p.resSort.isNeverZero`: large eliminator REQUIRED (`elimOnlyAtZero = false`).
  - Otherwise (sort may be `Prop`): large eliminator allowed (and REQUIRED) iff
    `totalTypes == 1 && !nested && (p.numCtors == 0 || (p.numCtors == 1 && singleCtorSubsingleton))`.
  - Both directions are enforced (`p.large == !elimOnlyAtZero`), rejecting BOTH
    `Foo.big` (over-permissive large elim) AND `Foo.atProp` (under-permissive
    Prop-only elim on a large-eliminating type).
* **K-rule pin (`recKExpected`)**:
  - `true` ONLY for member 0 of a 1-type block (`totalTypes == 1`, no auxiliaries)
    whose result sort is `Prop`, with 1 constructor and 0 fields;
  - `false` for every auxiliary recursor (even when the container is `Eq`).
-/

namespace Ix.Kernel

/-- Whether large elimination is permitted by the structural counts (counting
`totalTypes = p.k + auxCount` and requiring no nesting when the sort may be 0).
The per-field subsingleton criterion (`singleCtorSubsingleton`) is checked
separately whenever `!p.resSort.isNeverZero && totalTypes == 1 && p.numCtors == 1`. -/
def blockLargeElimAllowed (p : BlockShape md) (auxCount : Nat) (nested : Bool) : Bool :=
  p.resSort.isNeverZero ||
    (p.k + auxCount == 1 && !nested && (p.numCtors == 0 || p.numCtors == 1))

/-- Exact Lean `v4.34.1` `elim_only_at_universe_zero` verdict (Gate G5):
`true` iff the recursor family MUST eliminate into `Prop` only (`p.large = false`),
`false` iff the recursor family MUST carry a fresh motive universe (`p.large = true`).
`singleCtorSubsingleton` is `true` iff (for a 1-member, 1-ctor block) every field
is either a `Prop` (`Level.isZero u`) or appears among the constructor's result
index arguments. -/
def blockElimOnlyAtZero (p : BlockShape md) (auxCount : Nat) (nested : Bool)
    (singleCtorSubsingleton : Bool) : Bool :=
  if p.resSort.isNeverZero then false
  else if p.k + auxCount != 1 || nested then true
  else if p.numCtors == 0 then false
  else if p.numCtors == 1 then !singleCtorSubsingleton
  else true

/-- Exact Lean `v4.34.1` K-like reduction flag (`is_K_target`, `IC:594-616`)
for a recursor whose major is `member?` (`some m` for block member `m`, `none`
for an auxiliary nested recursor). Always `false` on auxiliary recursors (Gate G1). -/
def recKExpected (p : BlockShape md) (auxCount : Nat) (member? : Option Nat) : Bool :=
  match member? with
  | some 0 =>
    p.k + auxCount == 1 && p.isProp &&
      match p.members with
      | [ms] =>
        match ms.ctors with
        | [(_, nF)] => nF == 0
        | _ => false
      | _ => false
  | _ => false

end Ix.Kernel
