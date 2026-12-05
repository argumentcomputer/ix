import IxMP.Nat.Proof.Div

/-!
# Greatest common divisor of naturals (`IxMP.Nat.Gcd`)

`gcd x y`: Euclid's algorithm on `IxMP.Natural.mod` (`gcd x 0 = x`, `gcd x y = gcd y (x % y)`), the
recursion measured by `y.toNat` (`IxMP.Natural.toNat_mod`). Each step is a full long division; a
subquadratic or Lehmer variant is later work. Proved in `IxMP.Nat.Proof.Gcd`
(`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`).
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- A natural with limbs is positive. -/
theorem toNat_pos_of_size (y : Natural) (h : ¬ y.limbs.size = 0) : 0 < y.toNat := by
  have hyge := le_natOfLimbs_of_canonical y.limbs y.canonical (by omega)
  have : 0 < (2 ^ 64) ^ (y.limbs.size - 1) := Nat.pow_pos (by decide)
  unfold toNat
  omega

/-- **`Nat.gcd x y`** (Euclid). -/
def gcd (x y : Natural) : Natural :=
  if _h : y.limbs.size = 0 then x
  else gcd y (mod x y)
termination_by y.toNat
decreasing_by
  rw [toNat_mod]
  exact Nat.mod_lt _ (toNat_pos_of_size y _h)

end IxMP.Natural
