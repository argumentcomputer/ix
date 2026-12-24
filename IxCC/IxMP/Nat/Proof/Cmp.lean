import IxMP.Nat.Cmp
import IxMP.Mpn.Proof.Cmp

/-!
# Comparison of naturals is comparison (`IxMP.Nat.Proof.Cmp`)

`cmpLimbs_eq` (on canonical arrays) and, with no side condition, `Natural.cmp_eq`,
`beq_eq`, `blt_eq`, `ble_eq`.
-/

set_option autoImplicit false

namespace IxMP.Natural

open IxMP.Spec

/-- **`cmpLimbs` compares the values of two canonical arrays.** -/
theorem cmpLimbs_eq (a b : Array UInt64) (ha : Canonical a.toList) (hb : Canonical b.toList) :
    cmpLimbs a b = compare (natOfLimbs a.toList) (natOfLimbs b.toList) := by
  unfold cmpLimbs
  by_cases h1 : a.size < b.size
  · rw [dite_eq_left h1]
    have hva := natOfLimbs_lt_size a
    have hvb := le_natOfLimbs_of_canonical b hb (by omega)
    have hp : (2 ^ 64) ^ a.size ≤ (2 ^ 64) ^ (b.size - 1) :=
      Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
    exact ((Nat.compare_eq_lt).mpr (by omega)).symm
  · rw [dite_eq_right h1]
    by_cases h2 : b.size < a.size
    · rw [dite_eq_left h2]
      have hvb := natOfLimbs_lt_size b
      have hva := le_natOfLimbs_of_canonical a ha (by omega)
      have hp : (2 ^ 64) ^ b.size ≤ (2 ^ 64) ^ (a.size - 1) :=
        Nat.pow_le_pow_right (Nat.two_pow_pos 64) (by omega)
      exact ((Nat.compare_eq_gt).mpr (by omega)).symm
    · rw [dite_eq_right h2]
      have hs : b.size = a.size := by omega
      rw [Mpn.cmpN_eq, natOfLimbs_toList a, natOfLimbs_toList b, hs]

/-- **`cmp` is comparison of the values.** -/
theorem cmp_eq (x y : Natural) : cmp x y = compare x.toNat y.toNat :=
  cmpLimbs_eq x.limbs y.limbs x.canonical y.canonical

theorem beq_eq (x y : Natural) : beq x y = decide (x.toNat = y.toNat) := by
  unfold beq
  rw [cmp_eq]
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    exact (decide_eq_false (by omega)).symm
  · rw [Nat.compare_eq_eq.mpr h]
    exact (decide_eq_true h).symm
  · rw [Nat.compare_eq_gt.mpr h]
    exact (decide_eq_false (by omega)).symm

theorem blt_eq (x y : Natural) : blt x y = decide (x.toNat < y.toNat) := by
  unfold blt
  rw [cmp_eq]
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    exact (decide_eq_true h).symm
  · rw [Nat.compare_eq_eq.mpr h]
    exact (decide_eq_false (by omega)).symm
  · rw [Nat.compare_eq_gt.mpr h]
    exact (decide_eq_false (by omega)).symm

theorem ble_eq (x y : Natural) : ble x y = decide (x.toNat ≤ y.toNat) := by
  unfold ble
  rw [cmp_eq]
  rcases Nat.lt_trichotomy x.toNat y.toNat with h | h | h
  · rw [Nat.compare_eq_lt.mpr h]
    exact (decide_eq_true (by omega)).symm
  · rw [Nat.compare_eq_eq.mpr h]
    exact (decide_eq_true (by omega)).symm
  · rw [Nat.compare_eq_gt.mpr h]
    exact (decide_eq_false (by omega)).symm

end IxMP.Natural
