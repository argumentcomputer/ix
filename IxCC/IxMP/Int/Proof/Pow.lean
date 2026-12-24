import IxMP.Int.Pow
import IxMP.Int.Proof.Ops

/-!
# Powers are Lean's (`IxMP.Int.Proof.Pow`)

`toNat_powLoop` (binary powering computes `acc * b ^ k`) and `toInt_pow : (pow x k).toInt =
x.toInt ^ k`, no side condition.
-/

set_option autoImplicit false

namespace IxMP.Integer

open IxMP.Spec

/-- **Binary powering** computes `acc * b ^ k`. -/
theorem toNat_powLoop (b acc : Natural) (k : Nat) :
    (powLoop b acc k).toNat = acc.toNat * b.toNat ^ k := by
  induction k using Nat.strongRecOn generalizing b acc with
  | ind k ih =>
    unfold powLoop
    by_cases h0 : k = 0
    · rw [dite_eq_left h0, h0, Nat.pow_zero, Nat.mul_one]
    · rw [dite_eq_right h0]
      dsimp only
      have hacc : (if k % 2 == 1 then Natural.mulFast acc b else acc).toNat =
          acc.toNat * b.toNat ^ (k % 2) := by
        by_cases hk : k % 2 = 1
        · rw [ite_eq_left (by simp [hk]), Natural.toNat_mulFast, hk, Nat.pow_one]
        · have hk0 : k % 2 = 0 := by omega
          rw [ite_eq_right (by simp [hk0]), hk0, Nat.pow_zero, Nat.mul_one]
      have hsplit : b.toNat ^ k = b.toNat ^ (k % 2) * (b.toNat * b.toNat) ^ (k / 2) := by
        rw [← Nat.pow_two, ← Nat.pow_mul, ← Nat.pow_add]
        congr 1
        omega
      by_cases h2 : k / 2 = 0
      · rw [ite_eq_left h2, hacc]
        have hk1 : k = 1 := by omega
        subst hk1
        rfl
      · rw [ite_eq_right h2, ih (k / 2) (by omega), hacc, Natural.toNat_sqrFast, hsplit,
          Nat.mul_assoc]

/-- **The power** is `Int.pow`. -/
theorem toInt_pow (x : Integer) (k : Nat) : (pow x k).toInt = x.toInt ^ k := by
  unfold pow
  rw [toInt_mk', toNat_powLoop, Natural.toNat_ofNat, Nat.one_mul, toInt_def]
  cases x.isNeg
  · show ((x.mag.toNat ^ k : Nat) : Int) = ((x.mag.toNat : Nat) : Int) ^ k
    rw [Int.natCast_pow]
  · rw [signed_true, Int.neg_pow]
    by_cases hk : k % 2 = 1
    · have he : (true && k % 2 == 1) = true := by simp [hk]
      have h1 : (-1 : Int) ^ 1 = -1 := rfl
      rw [he, signed_true, Int.natCast_pow, hk, h1, Int.neg_one_mul]
    · have hk0 : k % 2 = 0 := by omega
      have he : (true && k % 2 == 1) = false := by simp [hk0]
      have h0 : (-1 : Int) ^ 0 = 1 := rfl
      rw [he, signed_false, Int.natCast_pow, hk0, h0, Int.one_mul]

end IxMP.Integer
