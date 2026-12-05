import IxMP.Mpn.Cmp
import IxMP.Mpn.Proof.Window

/-!
# The comparison kernel compares (`IxMP.Mpn.Proof.Cmp`)

`cmpN_eq`: `cmpN a aOff b bOff n ha hb = compare (natOfWindow a aOff n) (natOfWindow b bOff n)`.
-/

set_option autoImplicit false

namespace IxMP.Mpn

open IxMP.Spec

/-- Adding the same number to both sides does not change a comparison. -/
theorem compare_add_right (p q t : Nat) : compare (p + t) (q + t) = compare p q := by
  rcases Nat.lt_trichotomy p q with h | h | h
  · rw [Nat.compare_eq_lt.mpr h, (Nat.compare_eq_lt (a := p + t) (b := q + t)).mpr (by omega)]
  · rw [h, (Nat.compare_eq_eq (a := q + t) (b := q + t)).mpr rfl,
      (Nat.compare_eq_eq (a := q) (b := q)).mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h, (Nat.compare_eq_gt (a := p + t) (b := q + t)).mpr (by omega)]

/-- **The loop of `cmpN` compares the low `k` limbs of the two windows.** -/
theorem cmpNLoop_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    ∀ (k : Nat) (hk : k ≤ n),
      cmpNLoop a aOff b bOff n ha hb k hk = compare (natOfWindow a aOff k) (natOfWindow b bOff k)
  | 0, hk => by
    rw [cmpNLoop, natOfWindow_zero, natOfWindow_zero]
    exact (Nat.compare_eq_eq.mpr rfl).symm
  | k + 1, hk => by
    have hxa : aOff + k < a.size := by omega
    have hyb : bOff + k < b.size := by omega
    have hunf : cmpNLoop a aOff b bOff n ha hb (k + 1) hk =
        if a[aOff + k]'hxa < b[bOff + k]'hyb then .lt
        else if b[bOff + k]'hyb < a[aOff + k]'hxa then .gt
        else cmpNLoop a aOff b bOff n ha hb k (by omega) := by
      rw [cmpNLoop]
    have hA : natOfWindow a aOff (k + 1) =
        natOfWindow a aOff k + (2 ^ 64) ^ k * (a[aOff + k]'hxa).toNat := by
      rw [natOfWindow_succ_high, limbAt_of_lt hxa]
    have hB : natOfWindow b bOff (k + 1) =
        natOfWindow b bOff k + (2 ^ 64) ^ k * (b[bOff + k]'hyb).toNat := by
      rw [natOfWindow_succ_high, limbAt_of_lt hyb]
    have hla := natOfWindow_lt a aOff k
    have hlb := natOfWindow_lt b bOff k
    rw [hunf, hA, hB]
    by_cases h1 : a[aOff + k]'hxa < b[bOff + k]'hyb
    · rw [ite_eq_left h1]
      have h1' := UInt64.lt_iff_toNat_lt.mp h1
      have hm : (2 ^ 64) ^ k * ((a[aOff + k]'hxa).toNat + 1) ≤
          (2 ^ 64) ^ k * (b[bOff + k]'hyb).toNat := Nat.mul_le_mul_left _ h1'
      rw [Nat.mul_add, Nat.mul_one] at hm
      exact ((Nat.compare_eq_lt).mpr (by omega)).symm
    · rw [ite_eq_right h1]
      by_cases h2 : b[bOff + k]'hyb < a[aOff + k]'hxa
      · rw [ite_eq_left h2]
        have h2' := UInt64.lt_iff_toNat_lt.mp h2
        have hm : (2 ^ 64) ^ k * ((b[bOff + k]'hyb).toNat + 1) ≤
            (2 ^ 64) ^ k * (a[aOff + k]'hxa).toNat := Nat.mul_le_mul_left _ h2'
        rw [Nat.mul_add, Nat.mul_one] at hm
        exact ((Nat.compare_eq_gt).mpr (by omega)).symm
      · rw [ite_eq_right h2]
        have hxy : (a[aOff + k]'hxa).toNat = (b[bOff + k]'hyb).toNat := by
          have e1 := mt UInt64.lt_iff_toNat_lt.mpr h1
          have e2 := mt UInt64.lt_iff_toNat_lt.mpr h2
          omega
        rw [cmpNLoop_eq a aOff b bOff n ha hb k (by omega), hxy, compare_add_right]

/-- **`cmpN` compares the windows as numbers.** -/
theorem cmpN_eq (a : Array UInt64) (aOff : Nat) (b : Array UInt64) (bOff n : Nat)
    (ha : aOff + n ≤ a.size) (hb : bOff + n ≤ b.size) :
    cmpN a aOff b bOff n ha hb = compare (natOfWindow a aOff n) (natOfWindow b bOff n) :=
  cmpNLoop_eq a aOff b bOff n ha hb n (Nat.le_refl n)

end IxMP.Mpn
