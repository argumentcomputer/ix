/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Round

/-!
# Round-to-odd and exact integer offsets

Adding or subtracting an even integer commutes with round-to-odd:
`rto (A·D ± B) D = A ± rto B D` for even `A`.  This is what lets the fast
code shift the smaller operand with a sticky bit before adding.
-/

namespace IEEEFloat
namespace Fast

theorem divmod_of (q s D : Nat) (hs : s < D) : (q * D + s) / D = q ∧ (q * D + s) % D = s := by
  have hD : 0 < D := by lia
  constructor
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hD, Nat.div_eq_of_lt hs, Nat.zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hs]

theorem rto_add_even (A B D : Nat) (hD : 0 < D) (hA : A % 2 = 0) :
    rto (A * D + B) D = A + rto B D := by
  have e := Nat.div_add_mod B D
  have hr := Nat.mod_lt B hD
  have h1 : A * D + B = (A + B / D) * D + B % D := by grind
  obtain ⟨q1, q2⟩ := divmod_of (A + B / D) (B % D) D hr
  rw [rto_eq, rto_eq, h1, q1, q2]
  split <;> split <;> lia

theorem rto_sub_even (A B D : Nat) (hD : 0 < D) (hA : A % 2 = 0) (hB : B ≤ A * D) :
    rto (A * D - B) D = A - rto B D := by
  have e := Nat.div_add_mod B D
  have hr := Nat.mod_lt B hD
  rw [rto_eq B D]
  by_cases h0 : B % D = 0
  · have h1 : A * D - B = (A - B / D) * D + 0 := by
      have : B / D ≤ A := by
        rw [Nat.div_le_iff_le_mul_add_pred hD]; grind
      rw [Nat.sub_mul]; grind
    obtain ⟨q1, q2⟩ := divmod_of (A - B / D) 0 D hD
    rw [rto_eq, h1, q1, q2]; simp [h0]
  · have ht : B / D + 1 ≤ A := by
      false_or_by_contra; rename_i h
      have : A ≤ B / D := by lia
      have := Nat.mul_le_mul_right D this
      grind
    obtain ⟨k, hk⟩ : ∃ k, A = B / D + 1 + k := ⟨A - (B / D + 1), by lia⟩
    have h1 : A * D - B = k * D + (D - B % D) := by
      rw [hk]
      have : (B / D + 1 + k) * D = (D * (B / D) + B % D) + (k * D + (D - B % D)) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; grind
      lia
    have hs : D - B % D < D := by lia
    obtain ⟨q1, q2⟩ := divmod_of k (D - B % D) D hs
    rw [rto_eq, h1, q1, q2]
    simp only [h0, false_or]
    have : D - B % D ≠ 0 := by lia
    simp only [this, false_or]
    split <;> split <;> lia

end Fast
end IEEEFloat
