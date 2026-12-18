import IxMP.Nat.Pow
import IxMP.Nat.Proof.MulFast
import IxMP.Nat.Proof.Bits

/-!
# `pow` is `Nat.pow` (`IxMP.Nat.Proof.Pow`)

`toNat_pow : (pow x k).toNat = x.toNat ^ k`, with no side condition: `powLoop acc base k` is
`acc * base ^ k` (`toNat_powLoop`), by induction on a bound of `k` with `k = k % 2 + 2 (k / 2)`.
-/

set_option autoImplicit false

namespace IxMP.Natural

private theorem toNat_powLoopFuel : ∀ (f k : Nat) (acc base : Natural), k ≤ f →
    (powLoopFuel acc base k f).toNat = acc.toNat * base.toNat ^ k := by
  intro f
  induction f with
  | zero =>
    intro k acc base hk
    rw [powLoopFuel, show k = 0 by omega, Nat.pow_zero, Nat.mul_one]
  | succ f ih =>
    intro k acc base hk
    rw [powLoopFuel]
    by_cases h0 : k = 0
    · rw [ite_eq_left h0, h0, Nat.pow_zero, Nat.mul_one]
    · rw [ite_eq_right h0]
      dsimp only
      have hacc : (if k % 2 = 1 then mul acc base else acc).toNat =
          acc.toNat * base.toNat ^ (k % 2) := by
        by_cases h1 : k % 2 = 1
        · rw [ite_eq_left h1, toNat_mul, h1, Nat.pow_one]
        · rw [ite_eq_right h1, show k % 2 = 0 by omega, Nat.pow_zero, Nat.mul_one]
      by_cases h2 : k / 2 = 0
      · rw [ite_eq_left h2, hacc, show k % 2 = k by omega]
      · rw [ite_eq_right h2, ih (k / 2) _ _ (by omega), hacc, toNat_mul, ← Nat.pow_two,
          ← Nat.pow_mul, Nat.mul_assoc, ← Nat.pow_add, Nat.mod_add_div]

theorem toNat_powLoop : ∀ (_n k : Nat) (acc base : Natural), k < _n →
    (powLoop acc base k).toNat = acc.toNat * base.toNat ^ k :=
  fun _ k acc base _ => toNat_powLoopFuel k k acc base (Nat.le_refl k)

/-- **`pow` is `Nat.pow`.** -/
theorem toNat_pow (x : Natural) (k : Nat) : (pow x k).toNat = x.toNat ^ k := by
  unfold pow
  rw [toNat_powLoop (k + 1) k _ _ (Nat.lt_succ_self k), toNat_ofNat, Nat.one_mul]

theorem toNat_hPow (x : Natural) (k : Nat) : (x ^ k).toNat = x.toNat ^ k := toNat_pow x k

end IxMP.Natural
