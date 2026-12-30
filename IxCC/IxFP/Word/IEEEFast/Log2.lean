/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import Init.Data.UInt.Log2
import Init.Data.Fin.Log2

/-!
# A fast `UInt64.log2`

The compiled `UInt64.log2` of Lean core (`lean_uint64_log2`) is a loop of
one iteration per bit, up to 63 for the significands the fast code
normalises.  `log2U` is a branch-light binary search (five steps and a
final shift).  The fast code calls `log2U` explicitly; `log2_eq_log2U`
(and `log2U_eq`, pointwise) prove the two equal, for the proofs.  There is
deliberately no global `` replacement of `UInt64.log2`: that would
change the compiled code of every importer, and Lean keeps only one
replacement per constant.
-/

namespace IEEEFloat
namespace Fast

/-- One binary-search step: the shift `w` if `x ≥ 2^w`, else `0`. -/
@[inline] def log2Step (w x : UInt64) : UInt64 := if x >>> w == 0 then 0 else w

/-- `⌊log₂ x⌋` (and `0` for `x = 0`) by binary search. -/
@[inline] def log2U (x : UInt64) : UInt64 :=
  let s0 := log2Step 32 x
  let x1 := x >>> s0
  let s1 := log2Step 16 x1
  let x2 := x1 >>> s1
  let s2 := log2Step 8 x2
  let x3 := x2 >>> s2
  let s3 := log2Step 4 x3
  let x4 := x3 >>> s3
  let s4 := log2Step 2 x4
  let x5 := x4 >>> s4
  s0 + s1 + s2 + s3 + s4 + (x5 >>> 1)

theorem nat_log2_split (n w : Nat) (h : 2 ^ w ≤ n) : Nat.log2 n = w + Nat.log2 (n / 2 ^ w) := by
  have hn : n ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos w) h)
  have hq : n / 2 ^ w ≠ 0 := by
    have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).2 (by rw [Nat.one_mul]; exact h)
    lia
  rw [Nat.log2_eq_iff hn]
  have h1 := Nat.log2_self_le hq
  have h2 := @Nat.lt_log2_self (n / 2 ^ w)
  constructor
  · rw [Nat.pow_add, Nat.mul_comm]
    exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos w)).1 h1
  · rw [show w + Nat.log2 (n / 2 ^ w) + 1 = (Nat.log2 (n / 2 ^ w) + 1) + w by lia, Nat.pow_add]
    exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).1 h2

private theorem shr_toNat' (x k : UInt64) (hk : k.toNat < 64) : (x >>> k).toNat = x.toNat / 2 ^ k.toNat := by
  rw [UInt64.toNat_shiftRight, Nat.mod_eq_of_lt hk, Nat.shiftRight_eq_div_pow]

private theorem log2Step_spec (x w : UInt64) (hw : w.toNat < 64) (hx : x.toNat < 2 ^ (2 * w.toNat)) :
    Nat.log2 x.toNat = (log2Step w x).toNat + Nat.log2 (x >>> log2Step w x).toNat ∧
      (x >>> log2Step w x).toNat < 2 ^ w.toNat ∧ (log2Step w x).toNat ≤ w.toNat := by
  have e := shr_toNat' x w hw
  unfold log2Step
  by_cases h : x.toNat < 2 ^ w.toNat
  · have : x >>> w = 0 := UInt64.toNat_inj.1 (by rw [e, Nat.div_eq_of_lt h]; rfl)
    have h0 : x >>> (0 : UInt64) = x := UInt64.toNat_inj.1 (by rw [shr_toNat' x 0 (by decide)]; simp)
    simp only [this, beq_self_eq_true, ite_true, h0]
    simp only [UInt64.toNat_zero, Nat.zero_add, Nat.zero_le, and_true]
    exact ⟨trivial, h⟩
  · have hne : (x >>> w == 0) = false := by
      have := (Nat.le_div_iff_mul_le (Nat.two_pow_pos w.toNat)).2 (by lia : 1 * 2 ^ w.toNat ≤ x.toNat)
      apply beq_eq_false_iff_ne.2
      intro h'; have := congrArg UInt64.toNat h'; rw [e] at this; simp at this; lia
    simp only [hne, Bool.false_eq_true, ite_false, e]
    refine ⟨nat_log2_split _ _ (by lia), ?_, Nat.le_refl _⟩
    apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add, show w.toNat + w.toNat = 2 * w.toNat by lia]; exact hx

private theorem nat_log2_lt4 (n : Nat) (h : n < 4) : Nat.log2 n = n / 2 := by
  rcases (show n = 0 ∨ (1 ≤ n ∧ n < 2) ∨ (2 ≤ n ∧ n < 4) by lia) with rfl | h1 | h2
  · simp [Nat.log2_zero]
  · rw [show n / 2 = 0 by lia, Nat.log2_eq_iff (by lia)]; simp; lia
  · rw [show n / 2 = 1 by lia, Nat.log2_eq_iff (by lia)]; simp; lia

theorem toNat_log2U (x : UInt64) : (log2U x).toNat = Nat.log2 x.toNat := by
  unfold log2U
  dsimp only
  obtain ⟨a0, b0, c0⟩ := log2Step_spec x 32 (by decide) x.toNat_lt
  generalize log2Step 32 x = s0 at *
  generalize x >>> s0 = x1 at *
  obtain ⟨a1, b1, c1⟩ := log2Step_spec x1 16 (by decide) b0
  generalize log2Step 16 x1 = s1 at *
  generalize x1 >>> s1 = x2 at *
  obtain ⟨a2, b2, c2⟩ := log2Step_spec x2 8 (by decide) b1
  generalize log2Step 8 x2 = s2 at *
  generalize x2 >>> s2 = x3 at *
  obtain ⟨a3, b3, c3⟩ := log2Step_spec x3 4 (by decide) b2
  generalize log2Step 4 x3 = s3 at *
  generalize x3 >>> s3 = x4 at *
  obtain ⟨a4, b4, c4⟩ := log2Step_spec x4 2 (by decide) b3
  generalize log2Step 2 x4 = s4 at *
  generalize x4 >>> s4 = x5 at *
  have l5 := nat_log2_lt4 x5.toNat (by simpa using b4)
  have hx5 : (x5 >>> 1).toNat = x5.toNat / 2 := shr_toNat' x5 1 (by decide)
  simp only [UInt64.toNat_add, hx5]
  simp only [show (32 : UInt64).toNat = 32 from rfl, show (16 : UInt64).toNat = 16 from rfl,
    show (8 : UInt64).toNat = 8 from rfl, show (4 : UInt64).toNat = 4 from rfl,
    show (2 : UInt64).toNat = 2 from rfl] at *
  lia

theorem log2_eq_log2U : @UInt64.log2 = @log2U := by
  funext x; apply UInt64.toNat_inj.1; rw [toNat_log2U]; rfl

theorem log2U_eq (x : UInt64) : log2U x = x.log2 := by rw [log2_eq_log2U]

end Fast
end IEEEFloat
