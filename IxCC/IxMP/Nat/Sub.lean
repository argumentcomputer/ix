import IxMP.Nat.Cmp
import IxMP.Nat.Small
import IxMP.Mpn.Sub
import IxMP.Mpn.Push

/-!
# Truncating subtraction of naturals (`IxMP.Nat.Sub`)

`subLimbsPush a b` on canonical arrays: zero unless `a > b` (decided by `cmpLimbs`, usually at the top
limb); otherwise the limbs of `a - b` in a fresh array (`IxMP.Mpn.subPush`), the operands only read
(lane S's R8). `subLimbsIn`: the in-place variant, `b` subtracted from `a` in place by
`IxMP.Mpn.subNIn` (the borrow stops as soon as it is absorbed), which consumes `a`.
The live form `subLimbs` (used by `Natural.sub`) is `subLimbsIn` (measured faster with kept operands,
as for `addLimbs`). `Natural.sub x y := ofLimbs (subLimbs x.limbs y.limbs)`, Lean's truncating `-`;
`Natural.subIn` on `subLimbsIn`. Proved in `IxMP.Nat.Proof.Sub`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- The limbs of `a - b` (truncating) in a fresh array (the operands only read), for canonical limb
arrays. -/
def subLimbsPush (a b : Array UInt64) : Array UInt64 :=
  if b.size ≤ a.size then
    match cmpLimbs a b with
    | .gt => Mpn.subPush a b
    | _ => #[]
  else #[]

/-- `a - b` in place in `a`, for `b.size ≤ a.size` (exact when `b ≤ a`). -/
def subCore (a b : Array UInt64) (h : b.size ≤ a.size) : Array UInt64 :=
  Mpn.subNIn a 0 b 0 b.size a.size false h (by omega) (by omega)

/-- **The limbs of `a - b`, in place** in `a` (truncating), for canonical limb arrays. -/
def subLimbsIn (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then
    match cmpLimbs a b with
    | .gt => subCore a b h
    | _ => #[]
  else #[]

/-- **The limbs of `a - b`** (truncating), the live form: results of one or two limbs by the
straight-line `sub11`, `sub22`, `sub21`, others by single-pass out-of-place `subLimbsPush`
(matching `addLimbs`, avoiding COW pre-copy of shared minuend `a`). -/
def subLimbs (a b : Array UInt64) : Array UInt64 :=
  if a.size = 1 then
    if b.size = 1 then sub11 a b else subLimbsPush a b
  else if a.size = 2 then
    if b.size = 2 then sub22 a b
    else if b.size = 1 then sub21 a b
    else subLimbsPush a b
  else subLimbsPush a b

/-- **Truncating subtraction** (`x - y = 0` when `x ≤ y`, as Lean's `Nat`; the operands are only
read). -/
def sub (x y : Natural) : Natural := ofLimbs (subLimbs x.limbs y.limbs)

/-- **Truncating subtraction in place**: as `sub`, but `x`'s limbs are updated in place (consumed). -/
def subIn (x y : Natural) : Natural := ofLimbs (subLimbsIn x.limbs y.limbs)

instance : Sub Natural := ⟨sub⟩

end IxMP.Natural
