/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.RtoArith
import IxFP.Word.IEEEFast.RoundP
import IxFP.Word.IEEEFast.Unpack
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Fast addition and subtraction, under any policy

Both operands finite and nonzero: order them by magnitude, align the
smaller significand to the larger one's exponent with nine guard bits
and a sticky bit (`shrSticky64`, round to odd), add or subtract in
`UInt64`, and round with `roundCoreWith` at the policy's rounding choices
(`addCoreW`, `addFinW`).

Why the sticky bit is right: with `X = m₁ · 2^9` (even) the exact sum in
units of `2^(q₁ - 9)` is `X ± m₂ · 2^9 / 2^d`, and round-to-odd commutes
with adding or subtracting an even integer (`rto_add_even`,
`rto_sub_even`), so `X ± rto(m₂ · 2^9 / 2^d)` is the round-to-odd of the
exact sum.  If `d ≤ 9` nothing is shifted out and the sum is exact;
otherwise the larger operand is normal and the sum has at least `p + 2`
bits, so `roundBitsP_of_rto` applies.

`addCoreW_spec` and `addFinW_spec` prove the kernels equal to the
reference rounding `Ref.finiteIntP P` of the exact sum for every policy
`P`; `addUP_eq` proves the policy-generic operation `addUP` (the kernel on
finite nonzero operands that input flushing leaves alone, the reference
`Ref.add P` otherwise) equal to `Ref.add P`.  The x86 kernels
(`X86Float.Fast.addCore`, `addFin`) are the instances at the x86 choices.
-/

namespace IEEEFloat
namespace Fast

open Ref

theorem rto_le (N D : Nat) : rto N D ≤ N / D + 1 := by
  rw [rto_eq]; split <;> lia

theorem rto_eq_zero (N D : Nat) : rto N D = 0 ↔ N = 0 := by
  rw [rto_eq]
  have := Nat.div_add_mod N D
  constructor
  · intro h; split at h
    · rename_i h'; rcases h' with h' | h'
      · rw [h] at this; lia
      · lia
    · lia
  · intro h; subst h; simp

/-- Shift right by `d` with a sticky bit: round to odd of `v / 2^d`. -/
@[inline] def shrSticky64 (v : UInt64) (d : Nat) : UInt64 :=
  if d < 64 then
    let s := d.toUInt64
    let t := v >>> s
    if (v &&& ((1 <<< s) - 1)) != 0 then t ||| 1 else t
  else if v != 0 then 1 else 0

theorem shrSticky64_toNat (v : UInt64) (d : Nat) (hv : v.toNat < 2 ^ 63) :
    (shrSticky64 v d).toNat = rto v.toNat (2 ^ d) := by
  unfold shrSticky64
  rw [rto_eq]
  split
  · rename_i hlt
    simp only
    have hs : d.toUInt64.toNat = d := toNat_toUInt64_of_lt (by lia)
    have ht : (v >>> d.toUInt64).toNat = v.toNat / 2 ^ d := by
      rw [UInt64.toNat_shiftRight, hs, Nat.mod_eq_of_lt hlt, Nat.shiftRight_eq_div_pow]
    have hp := two_pow_toUInt64 d hlt
    have hm : ((1 : UInt64) <<< d.toUInt64 - 1).toNat = 2 ^ d - 1 := by
      rw [UInt64.toNat_sub_of_le, hp]; · rfl
      rw [UInt64.le_iff_toNat_le, hp]; simp; exact Nat.one_le_two_pow
    have hr : (v &&& ((1 : UInt64) <<< d.toUInt64 - 1)).toNat = v.toNat % 2 ^ d := by
      rw [UInt64.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
    rw [bne_zero, hr]
    by_cases h0 : v.toNat % 2 ^ d = 0
    · simp [h0, ht]
    · simp only [h0, bne_iff_ne, ne_eq, not_false_eq_true, ite_true, false_or]
      rw [UInt64.toNat_or, ht, UInt64.toNat_one, lor_one]
      split <;> lia
  · rename_i hge
    have hlt : v.toNat < 2 ^ d := Nat.lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by lia))
    rw [Nat.div_eq_of_lt hlt, Nat.mod_eq_of_lt hlt, bne_zero]
    by_cases h0 : v.toNat = 0 <;> simp [h0]

/-- Add (or subtract) the finite nonzero operands `(s₁, be₁, fr₁)` and
`(s₂, be₂, fr₂)`, the first of larger magnitude, rounding with the choices
`t`, `et`, `fl` (`roundCoreWith`). -/
@[inline] def addCoreW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags)
    (rm : RoundingMode) (s1 : Bool) (be1 fr1 : UInt64) (s2 : Bool) (be2 fr2 : UInt64) :
    UInt64 × Flags :=
  let m1 := sigU C be1 fr1
  let m2 := sigU C be2 fr2
  let q1 := qexpU C be1
  let d := (q1 - qexpU C be2).toNat
  let X := m1 <<< 9
  let Y := shrSticky64 (m2 <<< 9) d
  let S := if s1 == s2 then X + Y else X - Y
  if S = 0 then (if rm == .down then C.signBit else 0, {})
  else roundCoreWith C t et fl rm s1 S (q1 - 9)

/-- The sum of finite nonzero `ua` and `(-1)^negB · ub`; `dn`: raise the
denormal flag for a subnormal operand. -/
@[inline] def addFinW (C : Consts) (t : Tininess) (et : Bool) (fl : Option Flags) (dn : Bool)
    (rm : RoundingMode) (ua ub : UInt64) (negB : Bool) : UInt64 × Flags :=
  let bea := bexpU C ua
  let fra := fracU C ua
  let beb := bexpU C ub
  let frb := fracU C ub
  let sa := signU C ua
  let sb := signU C ub != negB
  let r := if beb < bea || (bea == beb && frb ≤ fra) then addCoreW C t et fl rm sa bea fra sb beb frb
    else addCoreW C t et fl rm sb beb frb sa bea fra
  (r.1, r.2 ||| { denormal := dn && (bea == 0 || beb == 0) })

/-- Addition (`negB = false`) or subtraction (`negB = true`) under the
policy `P` on encodings in `UInt64`: the kernel for finite nonzero operands
that input flushing leaves alone, the reference `Ref.add P` / `Ref.sub P`
otherwise. -/
@[inline] def addUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64)
    (negB : Bool) : UInt64 × Flags :=
  if fastGuard2 P f C ua ub then
    addFinW C P.tininess P.exactTinyUnderflow (P.flushOutput f) P.denormalOperand rm ua ub negB
  else
    let r := (if negB then Ref.sub P f rm else Ref.add P f rm)
      (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

/-- Ordering by `(bexp, frac)` orders the exponents and significands. -/
theorem order_facts (s1 s2 : Bool) (be1 m1 be2 m2 : Nat)
    (hm2 : m2 < 2 ^ f.fracBits) (hord : be2 < be1 ∨ (be1 = be2 ∧ m2 ≤ m1)) :
    let x : Value f := .finite s1 be1 m1
    let y : Value f := .finite s2 be2 m2
    y.qexp ≤ x.qexp ∧ (x.qexp = y.qexp → y.sig ≤ x.sig) ∧
      (y.qexp < x.qexp → 2 ^ f.fracBits ≤ x.sig) := by
  simp only [Value.qexp, Value.sig]
  refine ⟨?_, ?_, ?_⟩
  · lia
  · intro h; split <;> split <;> lia
  · intro h; split <;> lia

theorem sumExact_comm (x y : Value f) : sumExact f x y = sumExact f y x := by
  unfold sumExact; rw [Int.min_comm]; simp only; rw [Int.add_comm]

theorem pow_ratio (A d : Nat) :
    (scale A 1 (9 - (d : Int))).1 * 2 ^ d = A * 2 ^ 9 * (scale A 1 (9 - (d : Int))).2 := by
  rw [scale_eq]; simp only [Nat.one_mul]
  rw [Nat.mul_assoc, Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add]; congr 2; lia

theorem addCoreW_spec (P : Policy) (hf : Good f) (rm : RoundingMode) (s1 s2 : Bool) (a b : Bits f)
    (ha0 : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hb0 : b.bexp ≠ 0 ∨ b.frac ≠ 0)
    (hord : b.bexp < a.bexp ∨ (a.bexp = b.bexp ∧ b.frac ≤ a.frac)) :
    (BitVec.ofNat f.width (addCoreW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm s1 (bexpU (Consts.of f) a.toNat.toUInt64)
        (fracU (Consts.of f) a.toNat.toUInt64) s2 (bexpU (Consts.of f) b.toNat.toUInt64)
        (fracU (Consts.of f) b.toNat.toUInt64)).1.toNat,
      (addCoreW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) rm s1 (bexpU (Consts.of f) a.toNat.toUInt64)
        (fracU (Consts.of f) a.toNat.toUInt64) s2 (bexpU (Consts.of f) b.toNat.toUInt64)
        (fracU (Consts.of f) b.toNat.toUInt64)).2) =
    finiteIntP P f rm (sumExact f (.finite s1 a.bexp a.frac) (.finite s2 b.bexp b.frac)).1
      (sumExact f (.finite s1 a.bexp a.frac) (.finite s2 b.bexp b.frac)).2 (rm == .down) := by
  have hm1 := sigU_toNat hf a s1
  have hm2 := sigU_toNat hf b s2
  have hq1 := qexpU_eq hf a s1
  have hq2 := qexpU_eq hf b s2
  have hl1 := sigU_lt hf a
  have hl2 := sigU_lt hf b
  have hp1 := sig_pos_of_nz (f := f) s1 _ _ ha0
  have hp2 := sig_pos_of_nz (f := f) s2 _ _ hb0
  have ⟨o1, o2, o3⟩ := order_facts (f := f) s1 s2 a.bexp a.frac b.bexp b.frac
    (Bits.frac_lt b) hord
  unfold addCoreW finiteIntP sumExact sint Value.sign
  simp only [hq1, hq2]
  rw [← hm1, ← hm2] at *
  rw [← hm1] at hl1 hp1; rw [← hm2] at hl2 hp2
  generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) = M1 at *
  generalize sigU (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64) = M2 at *
  generalize (Value.finite s1 a.bexp a.frac : Value f).qexp = q1 at *
  generalize (Value.finite s2 b.bexp b.frac : Value f).qexp = q2 at *
  obtain ⟨d, rfl⟩ : ∃ d : Nat, q1 = q2 + d := ⟨(q1 - q2).toNat, by lia⟩
  have e1 : (q2 + (d : Int) - q2).toNat = d := by lia
  have e2 : min (q2 + (d : Int)) q2 = q2 := by lia
  simp only [e1, e2, Int.sub_self, Int.toNat_zero, Int.pow_zero, Int.mul_one]
  have hfb := hf.fb_le
  have h2p : 2 ^ f.p = 2 * 2 ^ f.fracBits := by rw [hf.p_eq, Nat.pow_succ]; lia
  have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  have hX : (M1 <<< 9).toNat = M1.toNat * 2 ^ 9 := by
    have := shl_toNat M1 9 (by decide) (by lia)
    simpa using this
  have hM2 : (M2 <<< 9).toNat = M2.toNat * 2 ^ 9 := by
    have := shl_toNat M2 9 (by decide) (by lia)
    simpa using this
  have hY : (shrSticky64 (M2 <<< 9) d).toNat = rto (M2.toNat * 2 ^ 9) (2 ^ d) := by
    rw [shrSticky64_toNat _ _ (by rw [hM2]; lia), hM2]
  generalize shrSticky64 (M2 <<< 9) d = Y at hY ⊢
  generalize M1 <<< 9 = X at hX ⊢
  generalize M1.toNat = m1 at *
  generalize M2.toNat = m2 at *
  have hT : 0 < 2 ^ d := Nat.two_pow_pos d
  have hm2le : m2 ≤ m1 * 2 ^ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0; simp; exact o2 (by lia)
    · have := o3 (by lia)
      have : 2 ≤ 2 ^ d := Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0)
      have := Nat.mul_le_mul (show 2 ^ f.fracBits ≤ m1 by lia) this
      lia
  -- the exact sum
  let A : Nat := if s1 == s2 then m1 * 2 ^ d + m2 else m1 * 2 ^ d - m2
  have hcast : (2 : Int) ^ d = ((2 ^ d : Nat) : Int) := by rw [Int.natCast_pow]; rfl
  have hs : (if s1 = true then -(m1 : Int) else m1) * 2 ^ d + (if s2 = true then -(m2 : Int) else m2)
      = if s1 = true then -(A : Int) else (A : Int) := by
    have := Int.natCast_mul m1 (2 ^ d)
    cases s1 <;> cases s2 <;> simp only [A, ite_true, ite_false, Bool.false_eq_true,
      beq_self_eq_true] <;> simp [Int.neg_mul] <;> (try rw [hcast]) <;> lia
  simp only [hs]
  -- the compressed sum
  have hYle : rto (m2 * 2 ^ 9) (2 ^ d) ≤ m1 * 2 ^ 9 := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      have h := o2 (by lia)
      rw [Nat.pow_zero, rto_eq]; simp only [Nat.mod_one, true_or, ite_true, Nat.div_one]
      exact Nat.mul_le_mul_right _ h
    · have h1 := rto_le (m2 * 2 ^ 9) (2 ^ d)
      have h2 : m2 * 2 ^ 9 / 2 ^ d ≤ m2 * 2 ^ 9 / 2 :=
        Nat.div_le_div_left (Nat.le_trans (by decide) (Nat.pow_le_pow_right (by decide) h0))
          (by decide)
      have := o3 (by lia)
      lia
  have hS : (if (s1 == s2) = true then X + Y else X - Y).toNat = rto (A * 2 ^ 9) (2 ^ d) := by
    by_cases hss : s1 = s2
    · subst hss
      simp only [beq_self_eq_true, ite_true, A]
      rw [add_toNat_of_lt _ _ (by rw [hX, hY]; lia), hX, hY]
      have : (m1 * 2 ^ d + m2) * 2 ^ 9 = m1 * 2 ^ 9 * 2 ^ d + m2 * 2 ^ 9 := by grind
      rw [this, rto_add_even _ _ _ hT (by simp [Nat.mul_mod])]
    · have hb : (s1 == s2) = false := by simp [hss]
      simp only [hb, A, Bool.false_eq_true, ite_false]
      rw [sub_toNat_of_le _ _ (by rw [hX, hY]; exact hYle), hX, hY]
      have : (m1 * 2 ^ d - m2) * 2 ^ 9 = m1 * 2 ^ 9 * 2 ^ d - m2 * 2 ^ 9 := by
        rw [Nat.sub_mul]; grind
      rw [this, rto_sub_even _ _ _ hT (by simp [Nat.mul_mod])
        (by have := Nat.mul_le_mul_right (2 ^ 9) hm2le; grind)]
  have hYub : rto (m2 * 2 ^ 9) (2 ^ d) ≤ m2 * 2 ^ 9 + 1 := by
    exact Nat.le_trans (rto_le _ _) (Nat.succ_le_succ (Nat.div_le_self _ _))
  have hS63 : (if (s1 == s2) = true then X + Y else X - Y).toNat < 2 ^ 63 := by
    split
    · rw [add_toNat_of_lt _ _ (by rw [hX, hY]; lia), hX, hY]; lia
    · rw [sub_toNat_of_le _ _ (by rw [hX, hY]; exact hYle), hX, hY]; lia
  have hbig : 10 ≤ d → 2 ^ (f.p + 1) ≤ (if (s1 == s2) = true then X + Y else X - Y).toNat := by
    intro hd
    have hm1 := o3 (by lia)
    have e4 : 2 ^ (f.p + 1) = 4 * 2 ^ f.fracBits := by rw [Nat.pow_succ]; lia
    have hdiv : m2 * 2 ^ 9 / 2 ^ d ≤ m2 * 2 ^ 9 / 2 ^ 10 :=
      Nat.div_le_div_left (Nat.pow_le_pow_right (by decide) hd) (by decide)
    have h2 : m2 * 2 ^ 9 / 2 ^ 10 = m2 / 2 := by
      rw [show (2 : Nat) ^ 10 = 2 ^ 9 * 2 by decide, ← Nat.div_div_eq_div_mul,
        Nat.mul_div_cancel _ (by decide)]
    have h3 := rto_le (m2 * 2 ^ 9) (2 ^ d)
    split
    · rw [add_toNat_of_lt _ _ (by rw [hX, hY]; lia), hX, hY]; lia
    · rw [sub_toNat_of_le _ _ (by rw [hX, hY]; exact hYle), hX, hY]; lia
  generalize (if (s1 == s2) = true then X + Y else X - Y) = S at hS hS63 hbig ⊢
  have hrto : S.toNat = rtoAt A 1 (q2 - (q2 + d - 9)) := by
    rw [hS]; unfold rtoAt
    have e : q2 - (q2 + (d : Int) - 9) = 9 - (d : Int) := by lia
    rw [e]
    exact rto_ratio hT (scale_den_pos _ _ _ Nat.one_pos) (pow_ratio A d).symm
  have hA0 : S = 0 ↔ A = 0 := by
    rw [← UInt64.toNat_inj, hS]; simp only [UInt64.toNat_zero]
    rw [rto_eq_zero]; simp only [Nat.mul_eq_zero]; simp
  by_cases hA : A = 0
  · have hS0 : S = 0 := hA0.2 hA
    simp only [hS0, ite_true, hA]
    have : (if s1 = true then -((0 : Nat) : Int) else ((0 : Nat) : Int)) = 0 := by cases s1 <;> rfl
    rw [this]; simp only [ite_true]
    simp only [encode_eq_encodeFields, encodeFields, Value.zero, ofFields_eq]
    congr 1
    cases (rm == RoundingMode.down) <;> simp [signBit_toNat hf]
  · have hS0 : ¬ S = 0 := fun h => hA (hA0.1 h)
    have hne : (if s1 = true then -(A : Int) else (A : Int)) ≠ 0 := by cases s1 <;> simp <;> lia
    have hneg : decide ((if s1 = true then -(A : Int) else (A : Int)) < 0) = s1 := by
      cases s1 <;> simp <;> lia
    have habs : (if s1 = true then -(A : Int) else (A : Int)).natAbs = A := by cases s1 <;> simp
    simp only [hS0, hne, ite_false, hneg, habs]
    rw [roundCoreWith_eqP P f hf rm s1 S _ (by have := Nat.pos_of_ne_zero (fun h => hS0 (UInt64.toNat_inj.1 (by simpa using h))); lia) hS63]
    symm
    apply roundBitsP_of_rto P f rm s1 A 1 S.toNat q2 _ Nat.one_pos (by have := hf.p3; lia) hrto
    by_cases hd : 10 ≤ d
    · exact Or.inl (hbig hd)
    · right
      have e : q2 - (q2 + (d : Int) - 9) = 9 - (d : Int) := by lia
      rw [e, scale_eq]
      have : (-(9 - (d : Int))).toNat = 0 := by lia
      simp [this, Nat.mod_one]

theorem isZero_finite_nz {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    (Value.finite s be m : Value f).isZero = false := by
  simp only [Value.isZero, Value.cls]
  by_cases hb : be = 0
  · have : m ≠ 0 := by lia
    simp [hb, this]
  · simp [hb]

theorem denormalFlag2 {a b : Bits f} {sa sb : Bool} (hda : decode a = .finite sa a.bexp a.frac)
    (hdb : decode b = .finite sb b.bexp b.frac) :
    Spec.denormalFlag f [a, b] = { denormal := (a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0) } := by
  simp [Spec.denormalFlag, isSubnormal_of_finite hda, isSubnormal_of_finite hdb]

private theorem order_eq (hf : Good f) (a b : Bits f) :
    (bexpU (Consts.of f) b.toNat.toUInt64 < bexpU (Consts.of f) a.toNat.toUInt64 ||
      (bexpU (Consts.of f) a.toNat.toUInt64 == bexpU (Consts.of f) b.toNat.toUInt64 &&
        fracU (Consts.of f) b.toNat.toUInt64 ≤ fracU (Consts.of f) a.toNat.toUInt64)) =
    decide (b.bexp < a.bexp ∨ (a.bexp = b.bexp ∧ b.frac ≤ a.frac)) := by
  rw [beq_toNat, bexpU_toNat hf, bexpU_toNat hf]
  simp only [UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, bexpU_toNat hf, fracU_toNat hf]
  by_cases h1 : b.bexp < a.bexp <;> by_cases h2 : a.bexp = b.bexp <;> simp [h1, h2]

/-- The fast sum, for finite nonzero operands, as `Ref` computes it. -/
theorem addFinW_spec (P : Policy) (dn : Bool) (hf : Good f) (rm : RoundingMode) (a b : Bits f) (negB : Bool)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (addFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn rm a.toNat.toUInt64 b.toNat.toUInt64 negB).1.toNat,
      (addFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f) dn rm a.toNat.toUInt64 b.toNat.toUInt64 negB).2) =
    ((finiteIntP P f rm (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).1
      (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).2
      (rm == .down)).1,
     (finiteIntP P f rm (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).1
      (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).2
      (rm == .down)).2 |||
      { denormal := dn && ((a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0)) }) := by
  unfold addFinW
  simp only [order_eq hf, signU_eq hf, subn_eq hf a hza, subn_eq hf b hzb]
  split
  · rename_i hord
    have := addCoreW_spec P hf rm a.sign (b.sign != negB) a b hza hzb (of_decide_eq_true hord)
    rw [← this]
  · rename_i hord
    have hord' : a.bexp < b.bexp ∨ (b.bexp = a.bexp ∧ a.frac ≤ b.frac) := by
      have := of_decide_eq_false (Bool.eq_false_iff.2 hord); lia
    have := addCoreW_spec P hf rm (b.sign != negB) a.sign b a hzb hza hord'
    rw [sumExact_comm, ← this]

/-- **Addition and subtraction under any policy with lawful NaN rules**:
`addUP` is `Ref.add P` / `Ref.sub P`. -/
theorem addUP_eq (P : Policy) (hN : P.nan.Lawful) (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (negB : Bool) :
    (BitVec.ofNat f.width (addUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 negB).1.toNat,
      (addUP P f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 negB).2) =
    (if negB then Ref.sub P f rm a b else Ref.add P f rm a b) := by
  have key : ∀ (h1 : finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) = true)
      (h2 : finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64) = true)
      (h3 : unflushedU P f (bexpU (Consts.of f) a.toNat.toUInt64) = true)
      (h4 : unflushedU P f (bexpU (Consts.of f) b.toNat.toUInt64) = true),
      (BitVec.ofNat f.width (addFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f)
          P.denormalOperand rm a.toNat.toUInt64 b.toNat.toUInt64 negB).1.toNat,
        (addFinW (Consts.of f) P.tininess P.exactTinyUnderflow (P.flushOutput f)
          P.denormalOperand rm a.toNat.toUInt64 b.toNat.toUInt64 negB).2) =
      (if negB then Ref.sub P f rm a b else Ref.add P f rm a b) := by
    intro h1 h2 h3 h4
    obtain ⟨hda, -, hza⟩ := finNZ_spec hf a h1
    obtain ⟨hdb, -, hzb⟩ := finNZ_spec hf b h2
    have hn := hN.nan2_none a b (isNaN_of_finite hda) (isNaN_of_finite hdb)
    rw [addFinW_spec P P.denormalOperand hf rm a b negB hza hzb]
    cases negB
    · simp only [Bool.false_eq_true, ite_false, Bool.bne_false]
      unfold Ref.add
      rw [unpack2_keep P _ a b (keep_of_unflushed P hf a h3) (keep_of_unflushed P hf b h4)]
      simp only [hn, hda, hdb, Spec.sumZeroSign, isZero_finite_nz hza, Bool.false_and, ite_false,
        Bool.false_eq_true, denormalFlag_finite P hda hdb]
    · simp only [ite_true, Bool.bne_true]
      unfold Ref.sub
      rw [unpack2_keep P _ a b (keep_of_unflushed P hf a h3) (keep_of_unflushed P hf b h4)]
      simp only [hn, hda, hdb, Spec.sumZeroSign, isZero_finite_nz hza, Bool.false_and, ite_false,
        Bool.false_eq_true, denormalFlag_finite P hda hdb]
  unfold addUP
  by_cases hg : fastGuard2 P f (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [fastGuard2, Bool.and_eq_true] at hg
    exact key hg.1.1 hg.1.2 hg.2.1 hg.2.2
  · rw [ite_eq_right hg]
    cases negB <;> simp [toU_toNat hf]
end

end Fast
end IEEEFloat
