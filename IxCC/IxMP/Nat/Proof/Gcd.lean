import IxMP.Nat.Gcd

/-!
# `gcd` is `Nat.gcd` (`IxMP.Nat.Proof.Gcd`)

`toNat_gcd : (gcd x y).toNat = Nat.gcd x.toNat y.toNat`, with no side condition, by induction on a
bound of `y.toNat` and `Nat.gcd_rec`.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

theorem toNat_eq_zero_of_size (y : Natural) (h : y.limbs.size = 0) : y.toNat = 0 := by
  unfold toNat
  have e : natOfWindow y.limbs 0 y.limbs.size = natOfWindow y.limbs 0 0 :=
    congrArg (natOfWindow y.limbs 0) h
  rw [natOfLimbs_toList, e, natOfWindow_zero]

theorem toNat_gcd_lt : ∀ (n : Nat) (x y : Natural), y.toNat < n →
    (gcd x y).toNat = Nat.gcd x.toNat y.toNat := by
  intro n
  induction n with
  | zero =>
    intro x y h
    omega
  | succ n ih =>
    intro x y hy
    rw [gcd]
    by_cases h : y.limbs.size = 0
    · rw [dite_eq_left h, toNat_eq_zero_of_size y h, Nat.gcd_zero_right]
    · rw [dite_eq_right h]
      have hpos := toNat_pos_of_size y h
      have hm := Nat.mod_lt x.toNat hpos
      rw [ih y (mod x y) (by rw [toNat_mod]; omega), toNat_mod,
        Nat.gcd_comm x.toNat y.toNat, Nat.gcd_rec y.toNat x.toNat,
        Nat.gcd_comm (x.toNat % y.toNat) y.toNat]

/-- **`gcd` is `Nat.gcd`.** -/
theorem toNat_gcd (x y : Natural) : (gcd x y).toNat = Nat.gcd x.toNat y.toNat :=
  toNat_gcd_lt (y.toNat + 1) x y (Nat.lt_succ_self _)

end IxMP.Natural
