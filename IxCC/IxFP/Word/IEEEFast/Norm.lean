/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.Log2
import IxFP.Word.IEEEFast.Round

/-!
# Normalising significands

`norm62` shifts a nonzero significand `m < 2^63` to `[2^62, 2^63)`, so
that the exact 128-bit product of two of them lies in `[2^124, 2^126)`
(used by multiplication and fused multiply-add); `rto_bounds` brackets a
round-to-odd quotient.
-/

namespace IEEEFloat
namespace Fast

theorem rto_bounds (N D : Nat) : N / D ≤ rto N D ∧ rto N D ≤ N / D + 1 := by
  rw [rto_eq]; split <;> lia

/-- Normalise a nonzero significand `m < 2^63` to `[2^62, 2^63)`. -/
@[inline] def norm62 (m : UInt64) : UInt64 := m <<< (62 - log2U m)

theorem norm62_toNat (m : UInt64) (h0 : 0 < m.toNat) (h : m.toNat < 2 ^ 63) :
    (norm62 m).toNat = m.toNat * 2 ^ (62 - Nat.log2 m.toNat) ∧
      2 ^ 62 ≤ (norm62 m).toNat ∧ (norm62 m).toNat < 2 ^ 63 ∧ Nat.log2 m.toNat ≤ 62 := by
  have hL := (Nat.log2_lt (Nat.ne_of_gt h0)).2 h
  have h1 := Nat.log2_self_le (Nat.ne_of_gt h0)
  have h2 := @Nat.lt_log2_self m.toNat
  have hs : (62 - log2U m) = (62 - Nat.log2 m.toNat).toUInt64 := by
    apply UInt64.toNat_inj.1
    rw [sub_toNat_of_le _ _ (by rw [toNat_log2U]; simp; lia), toNat_log2U,
      toNat_toUInt64_of_lt (by lia)]; rfl
  have lo : 2 ^ 62 ≤ m.toNat * 2 ^ (62 - Nat.log2 m.toNat) := by
    have := Nat.mul_le_mul_right (2 ^ (62 - Nat.log2 m.toNat)) h1
    rw [← Nat.pow_add, show Nat.log2 m.toNat + (62 - Nat.log2 m.toNat) = 62 by lia] at this
    exact this
  have hi : m.toNat * 2 ^ (62 - Nat.log2 m.toNat) < 2 ^ 63 := by
    have := Nat.mul_lt_mul_of_pos_right h2 (Nat.two_pow_pos (62 - Nat.log2 m.toNat))
    rw [← Nat.pow_add, show Nat.log2 m.toNat + 1 + (62 - Nat.log2 m.toNat) = 63 by lia] at this
    exact this
  have e : (norm62 m).toNat = m.toNat * 2 ^ (62 - Nat.log2 m.toNat) := by
    unfold norm62; rw [hs, shl_toNat _ _ (by lia) (Nat.lt_trans hi (by decide))]
  exact ⟨e, e ▸ lo, e ▸ hi, by lia⟩

end Fast
end IEEEFloat
