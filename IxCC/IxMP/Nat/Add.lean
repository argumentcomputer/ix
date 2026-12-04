import IxMP.Nat.Basic
import IxMP.Mpn.Add

/-!
# Addition of naturals (`IxMP.Nat.Add`)

`addLimbs a b`: the longer operand extended by one zero limb, the shorter added into it in place by
`IxMP.Mpn.addNIn` (the carry stops as soon as it is absorbed). Any arrays (canonical or not).
`Natural.add x y := ofLimbs (addLimbs x.limbs y.limbs)`. Proved in `IxMP.Nat.Proof.Add`.
-/

set_option autoImplicit false

namespace IxMP.Natural

/-- `a + b` into `a` extended by one zero limb, for `b.size ≤ a.size`. -/
def addCore (a b : Array UInt64) (h : b.size ≤ a.size) : Array UInt64 :=
  Mpn.addNIn (a.push 0) 0 b 0 b.size (a.size + 1) false (by omega)
    (by rw [Array.size_push]; omega) (by omega)

/-- **The limbs of `a + b`**, for any limb arrays (not normalized). -/
def addLimbs (a b : Array UInt64) : Array UInt64 :=
  if h : b.size ≤ a.size then addCore a b h else addCore b a (by omega)

/-- **Addition.** -/
def add (x y : Natural) : Natural := ofLimbs (addLimbs x.limbs y.limbs)

instance : Add Natural := ⟨add⟩

end IxMP.Natural
