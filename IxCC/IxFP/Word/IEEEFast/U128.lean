/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Core

/-!
# 128-bit unsigned integers as pairs of `UInt64`

Just the operations the fast multiplication and fused multiply-add need,
each with its `toNat` specification.
-/

namespace IEEEFloat
namespace Fast

structure U128 where
  hi : UInt64
  lo : UInt64

namespace U128

def toNat (v : U128) : Nat := v.hi.toNat * 2 ^ 64 + v.lo.toNat

theorem toNat_lt (v : U128) : v.toNat < 2 ^ 128 := by
  unfold toNat
  have := v.hi.toNat_lt; have := v.lo.toNat_lt
  have : v.hi.toNat * 2 ^ 64 + v.lo.toNat < (v.hi.toNat + 1) * 2 ^ 64 := by
    rw [Nat.succ_mul]; lia
  have := Nat.mul_le_mul_right (2 ^ 64) (show v.hi.toNat + 1 ≤ 2 ^ 64 by lia)
  lia

theorem lo_toNat_of_lt (v : U128) (h : v.toNat < 2 ^ 64) : v.lo.toNat = v.toNat := by
  unfold toNat at *
  have : v.hi.toNat = 0 := by
    false_or_by_contra; rename_i h'
    have : 2 ^ 64 ≤ v.hi.toNat * 2 ^ 64 := Nat.le_mul_of_pos_left _ (by lia)
    lia
  rw [this]; simp

/-- Exact 64 × 64 → 128-bit product, by 32-bit halves. -/
@[inline] def mul64 (x y : UInt64) : U128 :=
  let m : UInt64 := 0xFFFFFFFF
  let x0 := x &&& m
  let x1 := x >>> 32
  let y0 := y &&& m
  let y1 := y >>> 32
  let p00 := x0 * y0
  let p01 := x0 * y1
  let p10 := x1 * y0
  let p11 := x1 * y1
  let mid := (p00 >>> 32) + (p01 &&& m) + (p10 &&& m)
  ⟨p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32), (mid <<< 32) + (p00 &&& m)⟩

theorem mask32 (x : UInt64) : (x &&& 0xFFFFFFFF).toNat = x.toNat % 2 ^ 32 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod _ 32

theorem shr32 (x : UInt64) : (x >>> 32).toNat = x.toNat / 2 ^ 32 := by
  rw [UInt64.toNat_shiftRight]; simp [Nat.shiftRight_eq_div_pow]

theorem mul_toNat_of_lt (a b : UInt64) (h : a.toNat * b.toNat < 2 ^ 64) :
    (a * b).toNat = a.toNat * b.toNat := by
  rw [UInt64.toNat_mul, Nat.mod_eq_of_lt h]

theorem mul_split (x1 x0 y1 y0 : Nat) :
    let p00 := x0 * y0; let p01 := x0 * y1; let p10 := x1 * y0; let p11 := x1 * y1
    let mid := p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32
    (p11 + p01 / 2 ^ 32 + p10 / 2 ^ 32 + mid / 2 ^ 32) * 2 ^ 64 + ((mid % 2 ^ 32) * 2 ^ 32 + p00 % 2 ^ 32)
      = (x1 * 2 ^ 32 + x0) * (y1 * 2 ^ 32 + y0) := by
  intro p00 p01 p10 p11 mid
  have e1 := Nat.div_add_mod p00 (2 ^ 32)
  have e2 := Nat.div_add_mod p01 (2 ^ 32)
  have e3 := Nat.div_add_mod p10 (2 ^ 32)
  have e4 := Nat.div_add_mod mid (2 ^ 32)
  have hm : mid = p00 / 2 ^ 32 + p01 % 2 ^ 32 + p10 % 2 ^ 32 := rfl
  generalize p00 / 2 ^ 32 = a1 at e1 hm
  generalize p00 % 2 ^ 32 = a0 at e1 ⊢
  generalize p01 / 2 ^ 32 = b1 at e2 ⊢
  generalize p01 % 2 ^ 32 = b0 at e2 hm
  generalize p10 / 2 ^ 32 = c1 at e3 ⊢
  generalize p10 % 2 ^ 32 = c0 at e3 hm
  generalize mid / 2 ^ 32 = d1 at e4 ⊢
  generalize mid % 2 ^ 32 = d0 at e4 ⊢
  simp only [p00, p01, p10, p11] at *
  grind

theorem mul32_lt (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : a * b < 2 ^ 64 := by
  have := Nat.mul_le_mul (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hb)
  have : (2 ^ 32 - 1) * (2 ^ 32 - 1) < 2 ^ 64 := by decide
  have h2 : Nat.succ (2 ^ 32 - 1) = 2 ^ 32 := by decide
  lia

theorem mul64_toNat (x y : UInt64) : (mul64 x y).toNat = x.toNat * y.toNat := by
  have hx := x.toNat_lt
  have hy := y.toNat_lt
  have ex := Nat.div_add_mod x.toNat (2 ^ 32)
  have ey := Nat.div_add_mod y.toNat (2 ^ 32)
  have hx0 := Nat.mod_lt x.toNat (show 0 < 2 ^ 32 by decide)
  have hy0 := Nat.mod_lt y.toNat (show 0 < 2 ^ 32 by decide)
  have e64 : (2 : Nat) ^ 32 * 2 ^ 32 = 2 ^ 64 := by decide
  have hx1 : x.toNat / 2 ^ 32 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact hx)
  have hy1 : y.toNat / 2 ^ 32 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact hy)
  have h00 : ((x &&& (0xFFFFFFFF : UInt64)) * (y &&& (0xFFFFFFFF : UInt64))).toNat = (x.toNat % 2 ^ 32) * (y.toNat % 2 ^ 32) := by
    rw [mul_toNat_of_lt] <;> rw [mask32, mask32]; exact mul32_lt _ _ hx0 hy0
  have h01 : ((x &&& (0xFFFFFFFF : UInt64)) * (y >>> 32)).toNat = (x.toNat % 2 ^ 32) * (y.toNat / 2 ^ 32) := by
    rw [mul_toNat_of_lt] <;> rw [mask32, shr32]; exact mul32_lt _ _ hx0 hy1
  have h10 : ((x >>> 32) * (y &&& (0xFFFFFFFF : UInt64))).toNat = (x.toNat / 2 ^ 32) * (y.toNat % 2 ^ 32) := by
    rw [mul_toNat_of_lt] <;> rw [shr32, mask32]; exact mul32_lt _ _ hx1 hy0
  have h11 : ((x >>> 32) * (y >>> 32)).toNat = (x.toNat / 2 ^ 32) * (y.toNat / 2 ^ 32) := by
    rw [mul_toNat_of_lt] <;> rw [shr32, shr32]; exact mul32_lt _ _ hx1 hy1
  have hsplit := mul_split (x.toNat / 2 ^ 32) (x.toNat % 2 ^ 32) (y.toNat / 2 ^ 32) (y.toNat % 2 ^ 32)
  simp only at hsplit
  have ex' : x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 = x.toNat := Nat.div_add_mod' _ _
  have ey' : y.toNat / 2 ^ 32 * 2 ^ 32 + y.toNat % 2 ^ 32 = y.toNat := Nat.div_add_mod' _ _
  rw [ex', ey'] at hsplit
  unfold mul64 toNat
  simp only
  generalize (x &&& (0xFFFFFFFF : UInt64)) * (y &&& (0xFFFFFFFF : UInt64)) = p00 at h00 ⊢
  generalize (x &&& (0xFFFFFFFF : UInt64)) * (y >>> 32) = p01 at h01 ⊢
  generalize (x >>> 32) * (y &&& (0xFFFFFFFF : UInt64)) = p10 at h10 ⊢
  generalize (x >>> 32) * (y >>> 32) = p11 at h11 ⊢
  rw [← h00, ← h01, ← h10, ← h11] at hsplit
  have hm : ((p00 >>> 32) + (p01 &&& (0xFFFFFFFF : UInt64)) + (p10 &&& (0xFFFFFFFF : UInt64))).toNat =
      p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 + p10.toNat % 2 ^ 32 := by
    have a1 : p00.toNat / 2 ^ 32 < 2 ^ 32 :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [e64]; exact p00.toNat_lt)
    have a2 := Nat.mod_lt p01.toNat (show 0 < 2 ^ 32 by decide)
    have a3 := Nat.mod_lt p10.toNat (show 0 < 2 ^ 32 by decide)
    have s1 : ((p00 >>> 32) + (p01 &&& (0xFFFFFFFF : UInt64))).toNat =
        p00.toNat / 2 ^ 32 + p01.toNat % 2 ^ 32 := by
      rw [add_toNat_of_lt _ _ (by rw [shr32, mask32]; lia), shr32, mask32]
    rw [add_toNat_of_lt _ _ (by rw [s1, mask32]; lia), s1, mask32]
  generalize (p00 >>> 32) + (p01 &&& (0xFFFFFFFF : UInt64)) + (p10 &&& (0xFFFFFFFF : UInt64)) = mid at hm ⊢
  rw [← hm] at hsplit
  have hlo : ((mid <<< 32) + (p00 &&& (0xFFFFFFFF : UInt64))).toNat = (mid.toNat % 2 ^ 32) * 2 ^ 32 + p00.toNat % 2 ^ 32 := by
    have e : (mid <<< 32).toNat = (mid.toNat % 2 ^ 32) * 2 ^ 32 := by
      rw [UInt64.toNat_shiftLeft]
      show mid.toNat <<< 32 % 2 ^ 64 = _
      rw [Nat.shiftLeft_eq, show (2 : Nat) ^ 64 = 2 ^ 32 * 2 ^ 32 by decide, Nat.mul_mod_mul_right]
    have := Nat.mod_lt mid.toNat (show 0 < 2 ^ 32 by decide)
    have := Nat.mod_lt p00.toNat (show 0 < 2 ^ 32 by decide)
    rw [add_toNat_of_lt, e, mask32]
    rw [e, mask32]
    have : mid.toNat % 2 ^ 32 * 2 ^ 32 ≤ (2 ^ 32 - 1) * 2 ^ 32 := Nat.mul_le_mul_right _ (by lia)
    lia
  rw [hlo]
  have hxy : x.toNat * y.toNat < 2 ^ 128 := by
    have := Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by lia)
    simpa using this
  have hH : p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 + mid.toNat / 2 ^ 32 < 2 ^ 64 := by
    false_or_by_contra; rename_i h
    have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt h)
    have : (2 : Nat) ^ 64 * 2 ^ 64 = 2 ^ 128 := by decide
    lia
  have t1 : (p11 + (p01 >>> 32)).toNat = p11.toNat + p01.toNat / 2 ^ 32 := by
    rw [add_toNat_of_lt _ _ (by rw [shr32]; lia), shr32]
  have t2 : (p11 + (p01 >>> 32) + (p10 >>> 32)).toNat =
      p11.toNat + p01.toNat / 2 ^ 32 + p10.toNat / 2 ^ 32 := by
    rw [add_toNat_of_lt _ _ (by rw [t1, shr32]; lia), t1, shr32]
  rw [add_toNat_of_lt _ _ (by rw [t2, shr32]; lia), t2, shr32]
  lia

theorem toNat_mk (h l : UInt64) : (U128.mk h l).toNat = h.toNat * 2 ^ 64 + l.toNat := rfl

/-! ### Addition, subtraction, comparison -/

@[inline] def add (a b : U128) : U128 :=
  let lo := a.lo + b.lo
  ⟨a.hi + b.hi + (if lo < a.lo then 1 else 0), lo⟩

theorem add_toNat (a b : U128) (h : a.toNat + b.toNat < 2 ^ 128) :
    (add a b).toNat = a.toNat + b.toNat := by
  unfold add toNat at *
  simp only
  have := a.lo.toNat_lt; have := b.lo.toNat_lt; have := a.hi.toNat_lt; have := b.hi.toNat_lt
  have e128 : (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 := by decide
  rw [e128] at h
  by_cases hc : a.lo.toNat + b.lo.toNat < 2 ^ 64
  · have hlo : (a.lo + b.lo).toNat = a.lo.toNat + b.lo.toNat := add_toNat_of_lt _ _ hc
    have : ¬ (a.lo + b.lo < a.lo) := by rw [UInt64.lt_iff_toNat_lt, hlo]; lia
    simp only [this, ite_false, UInt64.add_zero, hlo]
    have hh : a.hi.toNat + b.hi.toNat < 2 ^ 64 := by
      false_or_by_contra; rename_i h'
      have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt h'); grind
    rw [add_toNat_of_lt _ _ hh]; grind
  · have hlo : (a.lo + b.lo).toNat = a.lo.toNat + b.lo.toNat - 2 ^ 64 := by
      rw [UInt64.toNat_add]; lia
    have : (a.lo + b.lo < a.lo) := by rw [UInt64.lt_iff_toNat_lt, hlo]; generalize 2 ^ 64 = M at *; lia
    simp only [this, ite_true, hlo]
    have hh : a.hi.toNat + b.hi.toNat + 1 < 2 ^ 64 := by
      false_or_by_contra; rename_i h'
      have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt h'); grind
    have h1 : (a.hi + b.hi).toNat = a.hi.toNat + b.hi.toNat := add_toNat_of_lt _ _ (by lia)
    rw [add_toNat_of_lt _ _ (by rw [h1]; simp; lia), h1]; simp only [UInt64.toNat_one]; grind

@[inline] def sub (a b : U128) : U128 :=
  ⟨a.hi - b.hi - (if a.lo < b.lo then 1 else 0), a.lo - b.lo⟩

theorem sub_toNat (a b : U128) (h : b.toNat ≤ a.toNat) :
    (sub a b).toNat = a.toNat - b.toNat := by
  unfold sub toNat at *
  simp only
  have := a.lo.toNat_lt; have := b.lo.toNat_lt; have := a.hi.toNat_lt; have := b.hi.toNat_lt
  by_cases hc : a.lo < b.lo
  · rw [UInt64.lt_iff_toNat_lt] at hc
    have hh : b.hi.toNat + 1 ≤ a.hi.toNat := by
      false_or_by_contra; rename_i h'
      have := Nat.mul_le_mul_right (2 ^ 64) (show a.hi.toNat ≤ b.hi.toNat by lia); lia
    have hlo : (a.lo - b.lo).toNat = a.lo.toNat + 2 ^ 64 - b.lo.toNat := by
      rw [UInt64.toNat_sub]; lia
    have h1 : (a.hi - b.hi).toNat = a.hi.toNat - b.hi.toNat :=
      sub_toNat_of_le _ _ (by lia)
    simp only [show a.lo < b.lo from UInt64.lt_iff_toNat_lt.2 hc, ite_true]
    rw [sub_toNat_of_le _ _ (by rw [h1]; simp; lia), h1, hlo]; simp only [UInt64.toNat_one]
    rw [Nat.sub_sub, Nat.sub_mul, Nat.add_mul, Nat.one_mul]
    have := Nat.mul_le_mul_right (2 ^ 64) hh
    rw [Nat.add_mul, Nat.one_mul] at this
    lia
  · rw [UInt64.lt_iff_toNat_lt] at hc
    have hh : b.hi.toNat ≤ a.hi.toNat := by
      false_or_by_contra; rename_i h'
      have := Nat.mul_le_mul_right (2 ^ 64) (show a.hi.toNat + 1 ≤ b.hi.toNat by lia)
      rw [Nat.add_mul, Nat.one_mul] at this; lia
    have hlo : (a.lo - b.lo).toNat = a.lo.toNat - b.lo.toNat := sub_toNat_of_le _ _ (by lia)
    simp only [show ¬ a.lo < b.lo from fun h' => hc (UInt64.lt_iff_toNat_lt.1 h'), ite_false,
      UInt64.sub_zero]
    rw [sub_toNat_of_le _ _ hh, hlo, Nat.sub_mul]
    have := Nat.mul_le_mul_right (2 ^ 64) hh
    lia

/-- `a ≤ b`. -/
@[inline] def ble (a b : U128) : Bool := a.hi < b.hi || (a.hi == b.hi && a.lo ≤ b.lo)

theorem ble_eq (a b : U128) : ble a b = decide (a.toNat ≤ b.toNat) := by
  unfold ble toNat
  have := a.lo.toNat_lt; have := b.lo.toNat_lt
  rw [beq_toNat]
  by_cases h1 : a.hi.toNat < b.hi.toNat
  · have := Nat.mul_le_mul_right (2 ^ 64) (show a.hi.toNat + 1 ≤ b.hi.toNat by lia)
    rw [Nat.add_mul, Nat.one_mul] at this
    simp [UInt64.lt_iff_toNat_lt, h1]; lia
  · by_cases h2 : a.hi.toNat = b.hi.toNat
    · simp [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, h2]
    · have := Nat.mul_le_mul_right (2 ^ 64) (show b.hi.toNat + 1 ≤ a.hi.toNat by lia)
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [show (a.hi.toNat == b.hi.toNat) = false from beq_eq_false_iff_ne.2 h2]
      simp [UInt64.lt_iff_toNat_lt, h1]; lia

theorem isZero_eq (v : U128) : (v.hi == 0 && v.lo == 0) = decide (v.toNat = 0) := by
  unfold toNat
  rw [beq_zero, beq_zero]
  by_cases h1 : v.hi.toNat = 0
  · simp only [h1, Nat.zero_mul, Nat.zero_add, beq_self_eq_true, Bool.true_and]
    by_cases h2 : v.lo.toNat = 0
    · simp [h2]
    · rw [show (v.lo.toNat == 0) = false from beq_eq_false_iff_ne.2 h2]; simp [h2]
  · rw [show (v.hi.toNat == 0) = false from beq_eq_false_iff_ne.2 h1]
    have := Nat.le_mul_of_pos_left (2 ^ 64) (show 0 < v.hi.toNat by lia)
    simp; lia

/-! ### Shifts -/

/-- Doubling (for `v < 2^127`). -/
@[inline] def shl1 (v : U128) : U128 := ⟨(v.hi <<< 1) + (v.lo >>> 63), v.lo <<< 1⟩

theorem shl1_toNat (v : U128) (h : v.toNat < 2 ^ 127) : (shl1 v).toNat = 2 * v.toNat := by
  unfold shl1 toNat at *
  simp only
  have hl := v.lo.toNat_lt
  have hhi : v.hi.toNat < 2 ^ 63 := by
    false_or_by_contra; rename_i h'
    have := Nat.mul_le_mul_right (2 ^ 64) (Nat.le_of_not_lt h')
    have : (2 : Nat) ^ 63 * 2 ^ 64 = 2 ^ 127 := by decide
    lia
  have e1 : (v.hi <<< 1).toNat = 2 * v.hi.toNat := by
    rw [UInt64.toNat_shiftLeft]; show v.hi.toNat <<< 1 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by lia)]; lia
  have e2 : (v.lo >>> 63).toNat = v.lo.toNat / 2 ^ 63 := by
    rw [UInt64.toNat_shiftRight]; show v.lo.toNat >>> 63 = _; rw [Nat.shiftRight_eq_div_pow]
  have e3 : (v.lo <<< 1).toNat = 2 * v.lo.toNat % 2 ^ 64 := by
    rw [UInt64.toNat_shiftLeft]; show v.lo.toNat <<< 1 % 2 ^ 64 = _
    rw [Nat.shiftLeft_eq]; lia
  have hq : v.lo.toNat / 2 ^ 63 < 2 := (Nat.div_lt_iff_lt_mul (by decide)).2 (by lia)
  rw [add_toNat_of_lt _ _ (by rw [e1, e2]; lia), e1, e2, e3]
  have := Nat.div_add_mod v.lo.toNat (2 ^ 63)
  have := Nat.mod_lt v.lo.toNat (show 0 < 2 ^ 63 by decide)
  lia

/-- `v / 2^d` for `d < 128`. -/
@[inline] def shr (v : U128) (d : Nat) : U128 :=
  if d = 0 then v
  else if d < 64 then
    ⟨v.hi >>> d.toUInt64, (v.lo >>> d.toUInt64) + (v.hi <<< (64 - d).toUInt64)⟩
  else ⟨0, v.hi >>> (d - 64).toUInt64⟩

/-- Whether `v mod 2^d ≠ 0`, for `d < 128`. -/
@[inline] def lowNZ (v : U128) (d : Nat) : Bool :=
  if d < 64 then (v.lo &&& ((1 <<< d.toUInt64) - 1)) != 0
  else v.lo != 0 || (v.hi &&& ((1 <<< (d - 64).toUInt64) - 1)) != 0

theorem shr_nat (h l : Nat) (hl : l < 2 ^ 64) (d : Nat) (hd : d < 64) :
    (h * 2 ^ 64 + l) / 2 ^ d = h / 2 ^ d * 2 ^ 64 + (l / 2 ^ d + h % 2 ^ d * 2 ^ (64 - d)) ∧
    l / 2 ^ d + h % 2 ^ d * 2 ^ (64 - d) < 2 ^ 64 ∧
    (h * 2 ^ 64 + l) % 2 ^ d = l % 2 ^ d := by
  have hP : 0 < 2 ^ d := Nat.two_pow_pos d
  have e : (2 : Nat) ^ 64 = 2 ^ d * 2 ^ (64 - d) := by rw [← Nat.pow_add]; congr 1; lia
  have ea := Nat.div_add_mod h (2 ^ d)
  have eb := Nat.div_add_mod l (2 ^ d)
  have hb := Nat.mod_lt h hP
  have hr := Nat.mod_lt l hP
  have hc : l / 2 ^ d < 2 ^ (64 - d) := (Nat.div_lt_iff_lt_mul hP).2 (by rw [Nat.mul_comm, ← e]; exact hl)
  rw [e]
  generalize 2 ^ d = P at *
  generalize 2 ^ (64 - d) = Q at *
  generalize h / P = a at *
  generalize h % P = b at *
  generalize l / P = c at *
  generalize l % P = r at *
  subst ea eb
  refine ⟨?_, ?_, ?_⟩
  · have : (P * a + b) * (P * Q) + (P * c + r) = (a * (P * Q) + (c + b * Q)) * P + r := by grind
    rw [this, Nat.add_comm _ r, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hr, Nat.zero_add]
  · have : b * Q + Q ≤ P * Q := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hb
    lia
  · have : (P * a + b) * (P * Q) + (P * c + r) = r + P * ((P * a + b) * Q + c) := by grind
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

theorem shr_toNat (v : U128) (d : Nat) (hd : d < 128) : (shr v d).toNat = v.toNat / 2 ^ d := by
  unfold shr
  have hl := v.lo.toNat_lt
  have hh := v.hi.toNat_lt
  split
  · rename_i h; subst h; simp
  · rename_i h0
    split
    · rename_i h
      have hs : ∀ k : Nat, k < 64 → (k.toUInt64).toNat % 64 = k := fun k hk => by
        rw [toNat_toUInt64_of_lt (by lia)]; exact Nat.mod_eq_of_lt hk
      have e1 : (v.hi >>> d.toUInt64).toNat = v.hi.toNat / 2 ^ d := by
        rw [UInt64.toNat_shiftRight, hs d h, Nat.shiftRight_eq_div_pow]
      have e2 : (v.lo >>> d.toUInt64).toNat = v.lo.toNat / 2 ^ d := by
        rw [UInt64.toNat_shiftRight, hs d h, Nat.shiftRight_eq_div_pow]
      have e3 : (v.hi <<< (64 - d).toUInt64).toNat = v.hi.toNat % 2 ^ d * 2 ^ (64 - d) := by
        rw [UInt64.toNat_shiftLeft, hs (64 - d) (by lia), Nat.shiftLeft_eq]
        have e : (2 : Nat) ^ 64 = 2 ^ d * 2 ^ (64 - d) := by rw [← Nat.pow_add]; congr 1; lia
        rw [e, Nat.mul_mod_mul_right]
      obtain ⟨n1, n2, -⟩ := shr_nat v.hi.toNat v.lo.toNat hl d h
      rw [toNat_mk, e1, add_toNat_of_lt _ _ (by rw [e2, e3]; exact n2), e2, e3]
      unfold toNat; rw [n1]
    · rename_i h
      have hs : ((d - 64).toUInt64).toNat % 64 = d - 64 := by
        rw [toNat_toUInt64_of_lt (by lia)]; exact Nat.mod_eq_of_lt (by lia)
      rw [toNat_mk, UInt64.toNat_shiftRight, hs, Nat.shiftRight_eq_div_pow]
      unfold toNat
      have e : (2 : Nat) ^ d = 2 ^ 64 * 2 ^ (d - 64) := by rw [← Nat.pow_add]; congr 1; lia
      have h64 : (v.hi.toNat * 2 ^ 64 + v.lo.toNat) / 2 ^ 64 = v.hi.toNat := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hl, Nat.zero_add]
      rw [e, ← Nat.div_div_eq_div_mul, h64]; simp

theorem mask_toNat (x : UInt64) (k : Nat) (hk : k < 64) :
    (x &&& ((1 <<< k.toUInt64) - 1)).toNat = x.toNat % 2 ^ k := by
  have hp := two_pow_toUInt64 k hk
  have hm : ((1 : UInt64) <<< k.toUInt64 - 1).toNat = 2 ^ k - 1 := by
    rw [sub_toNat_of_le _ _ (by rw [hp]; simp; exact Nat.one_le_two_pow), hp]; rfl
  rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem lowNZ_eq (v : U128) (d : Nat) (hd : d < 128) :
    lowNZ v d = decide (v.toNat % 2 ^ d ≠ 0) := by
  unfold lowNZ
  have hl := v.lo.toNat_lt
  split
  · rename_i h
    obtain ⟨-, -, n3⟩ := shr_nat v.hi.toNat v.lo.toNat hl d h
    rw [bne_zero, mask_toNat _ _ h]; unfold toNat; rw [n3]
    by_cases h' : v.lo.toNat % 2 ^ d = 0 <;> simp [h']
  · rename_i h
    rw [bne_zero, bne_zero, mask_toNat _ _ (by lia)]
    have e : (2 : Nat) ^ d = 2 ^ (d - 64) * 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; lia
    have em : v.toNat % 2 ^ d = v.hi.toNat % 2 ^ (d - 64) * 2 ^ 64 + v.lo.toNat := by
      unfold toNat
      have ea := Nat.div_add_mod v.hi.toNat (2 ^ (d - 64))
      have hr := Nat.mod_lt v.hi.toNat (Nat.two_pow_pos (d - 64))
      rw [e]
      generalize 2 ^ (d - 64) = P at *
      generalize v.hi.toNat / P = q at *
      generalize v.hi.toNat % P = r at *
      generalize v.lo.toNat = l at *
      generalize v.hi.toNat = H at *
      subst ea
      have hlt : r * 2 ^ 64 + l < P * 2 ^ 64 := by
        have := Nat.mul_le_mul_right (2 ^ 64) (show r + 1 ≤ P by lia)
        rw [Nat.add_mul, Nat.one_mul] at this; lia
      have : (P * q + r) * 2 ^ 64 + l = (r * 2 ^ 64 + l) + P * 2 ^ 64 * q := by grind
      rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
    rw [em]
    have hz : v.hi.toNat % 2 ^ (d - 64) * 2 ^ 64 = 0 ↔ v.hi.toNat % 2 ^ (d - 64) = 0 := by
      constructor
      · intro h'; rcases Nat.mul_eq_zero.1 h' with h' | h'
        · exact h'
        · exact absurd h' (Nat.ne_of_gt (Nat.two_pow_pos 64))
      · intro h'; rw [h', Nat.zero_mul]
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq, Nat.add_eq_zero_iff, hz]
    lia

/-- Set the last bit if `s` (sticky into an even value). -/
@[inline] def oddify (t : U128) (s : Bool) : U128 :=
  if s && (t.lo &&& 1) == 0 then ⟨t.hi, t.lo + 1⟩ else t

theorem oddify_toNat (t : U128) (s : Bool) :
    (oddify t s).toNat = if s = false ∨ t.toNat % 2 = 1 then t.toNat else t.toNat + 1 := by
  unfold oddify
  have hm : (t.lo &&& 1).toNat = t.lo.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hp : t.toNat % 2 = t.lo.toNat % 2 := by
    unfold toNat; lia
  rw [beq_zero, hm, hp]
  have := t.lo.toNat_lt
  cases s <;> by_cases h : t.lo.toNat % 2 = 0 <;> simp [h]
  · rw [toNat_mk, add_toNat_of_lt _ _ (by simp; lia)]; unfold toNat; simp; lia

/-- Round to odd of `v / 2^d`, any `d`. -/
@[inline] def shrSticky (v : U128) (d : Nat) : U128 :=
  if d < 128 then oddify (shr v d) (lowNZ v d)
  else ⟨0, if v.hi == 0 && v.lo == 0 then 0 else 1⟩

theorem shrSticky_toNat (v : U128) (d : Nat) : (shrSticky v d).toNat = rto v.toNat (2 ^ d) := by
  unfold shrSticky
  rw [rto_eq]
  split
  · rename_i h
    rw [oddify_toNat, shr_toNat _ _ h, lowNZ_eq _ _ h]
    by_cases h' : v.toNat % 2 ^ d = 0 <;> simp [h']
  · rename_i h
    have hlt : v.toNat < 2 ^ d := Nat.lt_of_lt_of_le v.toNat_lt (Nat.pow_le_pow_right (by decide) (by lia))
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, isZero_eq, toNat_mk]
    by_cases h' : v.toNat = 0 <;> simp [h']

theorem oddify_eq (t : U128) (s : Bool) : oddify t s = ⟨t.hi, t.lo ||| (if s then 1 else 0)⟩ := by
  unfold oddify
  have hm : (t.lo &&& 1).toNat = t.lo.toNat % 2 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 1
  have hor : (t.lo ||| 1).toNat = t.lo.toNat + (1 - t.lo.toNat % 2) := by
    rw [UInt64.toNat_or, show (1 : UInt64).toNat = 1 from rfl, lor_one]
  have hlt := t.lo.toNat_lt
  cases s
  · simp
  · by_cases h : t.lo.toNat % 2 = 0
    · rw [beq_zero, hm, h]
      simp only [Bool.true_and, beq_self_eq_true, ite_true]
      congr 1
      apply UInt64.toNat_inj.1
      rw [hor, h, add_toNat_of_lt _ _ (by simp; lia)]; rfl
    · rw [beq_zero, hm, show (t.lo.toNat % 2 == 0) = false from beq_eq_false_iff_ne.2 h]
      simp only [Bool.true_and, Bool.false_eq_true, ite_false, ite_true]
      show t = ⟨t.hi, t.lo ||| 1⟩
      have : t.lo ||| 1 = t.lo := UInt64.toNat_inj.1 (by rw [hor]; lia)
      rw [this]

/-- `shrSticky` with the constructor outermost: once inlined, the fields
are plain `UInt64` values and no `U128` is allocated. -/
@[inline] def shrStickyF (v : U128) (d : Nat) : U128 :=
  let sticky : Bool := if d < 128 then lowNZ v d else (v.hi != 0 || v.lo != 0)
  let hi := if d = 0 then v.hi else if d < 64 then v.hi >>> d.toUInt64 else 0
  let lo := if d = 0 then v.lo else if d < 64 then (v.lo >>> d.toUInt64) + (v.hi <<< (64 - d).toUInt64)
    else if d < 128 then v.hi >>> (d - 64).toUInt64 else 0
  ⟨hi, lo ||| (if sticky then 1 else 0)⟩

theorem shrStickyF_eq (v : U128) (d : Nat) : shrStickyF v d = shrSticky v d := by
  unfold shrStickyF shrSticky
  by_cases h : d < 128
  · simp only [h, ite_true]
    rw [oddify_eq]
    unfold shr
    by_cases h0 : d = 0
    · simp [h0]
    · by_cases h64 : d < 64 <;> simp [h0, h64]
  · simp only [h, ite_false]
    have h0 : d ≠ 0 := by lia
    have h64 : ¬ d < 64 := by lia
    simp only [h0, h64, ite_false, UInt64.zero_or]
    by_cases a : v.hi = 0 <;> by_cases b : v.lo = 0 <;> simp [a, b]

/-- `⌊log₂ v⌋` for `v ≠ 0`. -/
@[inline] def log2 (v : U128) : Nat :=
  if v.hi == 0 then (log2U v.lo).toNat else 64 + (log2U v.hi).toNat

theorem log2_eq (v : U128) : log2 v = Nat.log2 v.toNat := by
  unfold log2
  rw [beq_zero]
  by_cases h : v.hi.toNat = 0
  · simp [h, toNat, toNat_log2U]
  · simp only [h, beq_iff_eq, ite_false, toNat_log2U]
    have hn : v.toNat ≠ 0 := by
      unfold toNat; have := Nat.le_mul_of_pos_left (2 ^ 64) (show 0 < v.hi.toNat by lia); lia
    symm; rw [Nat.log2_eq_iff hn]
    have h1 := Nat.log2_self_le h
    have h2 := @Nat.lt_log2_self v.hi.toNat
    have hl := v.lo.toNat_lt
    unfold toNat
    have a : 2 ^ (64 + Nat.log2 v.hi.toNat) = 2 ^ Nat.log2 v.hi.toNat * 2 ^ 64 := by
      rw [Nat.pow_add, Nat.mul_comm]
    have b : 2 ^ (64 + Nat.log2 v.hi.toNat + 1) = 2 ^ (Nat.log2 v.hi.toNat + 1) * 2 ^ 64 := by
      rw [show 64 + Nat.log2 v.hi.toNat + 1 = (Nat.log2 v.hi.toNat + 1) + 64 by lia, Nat.pow_add]
    rw [a, b]
    constructor
    · exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ 64) h1) (Nat.le_add_right _ _)
    · have h3 : v.hi.toNat + 1 ≤ 2 ^ (Nat.log2 v.hi.toNat + 1) := h2
      have := Nat.mul_le_mul_right (2 ^ 64) h3
      rw [Nat.add_mul, Nat.one_mul] at this
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left hl _) this

end U128
end Fast
end IEEEFloat
