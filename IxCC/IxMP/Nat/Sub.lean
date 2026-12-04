import IxMP.Nat.Cmp
import IxMP.Mpn.Sub

/-!
# Truncating subtraction of naturals (`IxMP.Nat.Sub`)

`subLimbs a b` on canonical arrays: zero unless `a > b` (decided by `cmpLimbs`, usually at the top
limb); otherwise `b` is subtracted from `a` in place by `IxMP.Mpn.subNIn` (the borrow stops as soon as
it is absorbed). `Natural.sub x y := ofLimbs (subLimbs x.limbs y.limbs)`, Lean's truncating `-`.
Proved in `IxMP.Nat.Proof.Sub`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `a - b` in place in `a`, for `b.size ≤ a.size` (exact when `b ≤ a`). -/
def subCore (a b : Array UInt64) (h : b.size ≤ a.size) : Array UInt64 :=
  Mpn.subNIn a 0 b 0 b.size a.size false h (by omega) (by omega)

/-- **The limbs of `a - b`** (truncating), for canonical limb arrays (not normalized). -/
def subLimbs (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then
    match cmpLimbs a b with
    | .gt => subCore a b h
    | _ => #[]
  else #[]

/-- **Truncating subtraction** (`x - y = 0` when `x ≤ y`, as Lean's `Nat`). -/
def sub (x y : Natural) : Natural := ofLimbs (subLimbs x.limbs y.limbs)

instance : Sub Natural := ⟨sub⟩

end IxMP.Natural
