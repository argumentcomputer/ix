/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Add
import IxFP.Word.X86Fast.Div
import IxFP.Word.X86Fast.Sqrt
import IxFP.Word.X86Fast.Mul
import IxFP.Word.X86Fast.Special
import IxFP.Word.X86Fast.Cmp

open IEEEFloat

/-!
# NaN, infinite and zero operands on the fast path

`addS`, `subS`, `mulS`, `divS`, `sqrtS` handle NaN operands (and, for the
square root, negative operands) in `UInt64`, then infinite and zero
operands (`addZI`, `mulZI`, `divZI`), and call the fast operation for
finite nonzero operands: no case falls back to the reference, except
`sqrtS`'s call of `sqrtU` for a positive operand whose root would be tiny,
which no binary16, binary32 or binary64 operand has.  `sqrtSN`, the square
root of the `F32`/`F64` API, has no such call: it runs the kernel directly,
proved correct where the fraction is at most `-emin` bits wide
(`IEEEFloat.Fast.sqrtExpOk_of`, `sqrtSN_eq`).
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- `ua + (-1)^negB · ub` when neither is a NaN and some operand is infinite
or zero.  A zero plus a finite nonzero value is that value, rounded
(exactly) by `roundCore`. -/
def addZI (C : Consts) (rm : RoundingMode) (ua ub : UInt64) (negB : Bool) : UInt64 × Flags :=
  let sa := signU C ua
  let sb := signU C ub != negB
  let dn : Flags := { denormal := isSubU C ua || isSubU C ub }
  if isInfU C ua then
    if isInfU C ub then (if sa == sb then (infU C sa, {}) else (defNaNU C, { invalid := true }))
    else (infU C sa, dn)
  else if isInfU C ub then (infU C sb, dn)
  else if isZeroU C ua then
    if isZeroU C ub then ((if (if sa == sb then sa else rm == .down) then C.signBit else 0), {})
    else
      let be := bexpU C ub
      let r := roundCore C rm sb (sigU C be (fracU C ub)) (qexpU C be)
      (r.1, r.2 ||| dn)
  else
    let be := bexpU C ua
    let r := roundCore C rm sa (sigU C be (fracU C ua)) (qexpU C be)
    (r.1, r.2 ||| dn)

def addS (_f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if isNaNU C ua || isNaNU C ub then nan2U C ua ub
  else if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    addFin C rm ua ub false
  else addZI C rm ua ub false
def subS (_f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if isNaNU C ua || isNaNU C ub then nan2U C ua ub
  else if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    addFin C rm ua ub true
  else addZI C rm ua ub true
/-- `ua · ub` when neither is a NaN and some operand is infinite or zero. -/
def mulZI (C : Consts) (ua ub : UInt64) : UInt64 × Flags :=
  let s := signU C ua != signU C ub
  let dn : Flags := { denormal := isSubU C ua || isSubU C ub }
  if isInfU C ua then
    if isZeroU C ub then (defNaNU C, { invalid := true }) else (infU C s, dn)
  else if isInfU C ub then
    if isZeroU C ua then (defNaNU C, { invalid := true }) else (infU C s, dn)
  else ((if s then C.signBit else 0), dn)

/-- `ua / ub` when neither is a NaN and some operand is infinite or zero. -/
def divZI (C : Consts) (ua ub : UInt64) : UInt64 × Flags :=
  let s := signU C ua != signU C ub
  let dn : Flags := { denormal := isSubU C ua || isSubU C ub }
  if isInfU C ua then
    if isInfU C ub then (defNaNU C, { invalid := true }) else (infU C s, dn)
  else if isInfU C ub then ((if s then C.signBit else 0), dn)
  else if isZeroU C ub then
    if isZeroU C ua then (defNaNU C, { invalid := true }) else (infU C s, { divByZero := true })
  else ((if s then C.signBit else 0), dn)

def mulS (_f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if isNaNU C ua || isNaNU C ub then nan2U C ua ub
  else if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    mulFin C rm ua ub
  else mulZI C ua ub
def divS (_f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if isNaNU C ua || isNaNU C ub then nan2U C ua ub
  else if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    divFin C rm ua ub
  else divZI C ua ub
def sqrtS (f : Format) (C : Consts) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  if isNaNU C ua then nan1U C ua
  else if isZeroU C ua then (ua, {})
  else if isInfU C ua then
    if signU C ua then (defNaNU C, { invalid := true }) else (infU C false, {})
  else if signU C ua then (defNaNU C, { invalid := true })
  else sqrtU f C rm ua

/-- `sqrtS` for a format with no tiny square root (`sqrtExpOk_of`: binary32
and binary64): the special cases in `UInt64`, then the kernel, with no
reference fallback (`sqrtSN_eq`). -/
def sqrtSN (C : Consts) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  if isNaNU C ua then nan1U C ua
  else if isZeroU C ua then (ua, {})
  else if isInfU C ua then
    if signU C ua then (defNaNU C, { invalid := true }) else (infU C false, {})
  else if signU C ua then (defNaNU C, { invalid := true })
  else IEEEFloat.Fast.sqrtFinW C true rm ua

section
variable {f : Format}

theorem denormalFlag_one (a : Bits f) : Spec.denormalFlag f [a] = { denormal := a.isSubnormal } := by
  simp [Spec.denormalFlag]

/-- A finite non-NaN, non-infinite operand, and the meaning of `finNZ` on it. -/
theorem fin_of (hf : Good f) (a : Bits f) (hn : a.isNaN = false) (hi : (decode a).isInf = false) :
    decode a = .finite a.sign a.bexp a.frac ∧
      finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) =
        !(decode a).isZero := by
  have hne := bexp_ne_of a hn hi
  have hd := decode_finite hne
  refine ⟨hd, ?_⟩
  unfold finNZ
  rw [maxBE_eq hf, bne_zero, bne_zero, bexpU_toNat hf, fracU_toNat hf, isZero_of_finite hd,
    show (a.bexp != f.maxBExp) = true from bne_iff_ne.2 hne, Bool.true_and]
  by_cases h0 : a.bexp = 0 <;> by_cases h1 : a.frac = 0 <;> simp [h0, h1] <;> rfl

theorem sig_of_zero {a : Bits f} (hd : decode a = .finite a.sign a.bexp a.frac)
    (hz : (decode a).isZero = true) : (decode a).sig = 0 := by
  rw [hd] at hz ⊢; exact sig_zero hz

theorem nz_of {a : Bits f} (hd : decode a = .finite a.sign a.bexp a.frac)
    (hz : (decode a).isZero = false) : a.bexp ≠ 0 ∨ a.frac ≠ 0 := by
  rw [isZero_of_finite hd] at hz; simp at hz; lia

private theorem addZI_add (hf : Good f) (rm : RoundingMode) (a b : Bits f) (hna : a.isNaN = false)
    (hnb : b.isNaN = false)
    (h : ¬ (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64)) = true) :
    (BitVec.ofNat f.width (addZI (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 false).1.toNat,
      (addZI (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 false).2) = Ref.add x86Policy f rm a b := by
  unfold addZI; rw [SSE.ref_add_eq_cases]
  rw [propagate2_none hna hnb]
  simp only [isInfU_eq hf, isZeroU_eq hf, signU_eq hf, isSubU_eq hf, Bool.bne_false]
  by_cases ia : (decode a).isInf = true
  · rw [ite_eq_left ia]
    by_cases ib : (decode b).isInf = true
    · rw [ite_eq_left ib, decode_inf ia, decode_inf ib]
      simp only
      by_cases hs : (a.sign == b.sign) = true
      · rw [ite_eq_left hs, ite_eq_left hs, infU_eq hf]
      · rw [ite_eq_right hs, ite_eq_right hs]; exact invalid_eq hf
    · simp only [Bool.not_eq_true] at ib
      rw [ite_eq_right (by simp [ib]), decode_inf ia, (fin_of hf b hnb ib).1]
      simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ia, Bool.false_or]
  rw [ite_eq_right ia]
  simp only [Bool.not_eq_true] at ia
  obtain ⟨hda, hfa⟩ := fin_of hf a hna ia
  by_cases ib : (decode b).isInf = true
  · rw [ite_eq_left ib, hda, decode_inf ib]
    simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ib, Bool.or_false]
  rw [ite_eq_right ib]
  simp only [Bool.not_eq_true] at ib
  obtain ⟨hdb, hfb⟩ := fin_of hf b hnb ib
  rw [hfa, hfb] at h
  have hsx : sint f (decode a) = if a.sign then -((decode a).sig : Int) else (decode a).sig := by
    rw [hda]; rfl
  have hsy : sint f (decode b) = if b.sign then -((decode b).sig : Int) else (decode b).sig := by
    rw [hdb]; rfl
  have hden := denormalFlag_two a b
  rw [hda, hdb]
  simp only
  rw [← hda, ← hdb]
  simp only [sumExact, hsx, hsy, hden]
  by_cases za : (decode a).isZero = true
  · rw [ite_eq_left za, sig_of_zero hda za]
    by_cases zb : (decode b).isZero = true
    · rw [ite_eq_left zb, sig_of_zero hdb zb]
      have h1 := isSubnormal_of_finite hda
      have h2 := isSubnormal_of_finite hdb
      rw [isZero_of_finite hda] at za; rw [isZero_of_finite hdb] at zb
      simp only [Bool.and_eq_true, beq_iff_eq] at za zb
      rw [h1, h2, zero_bits hf]
      unfold finiteInt Spec.sumZeroSign
      simp [za, zb, hda, hdb, Value.sign, Value.isZero, Value.cls]
      rfl
    · simp only [Bool.not_eq_true] at zb
      rw [ite_eq_right (by simp [zb])]
      have hk : Min.min (decode a).qexp (decode b).qexp ≤ (decode b).qexp := Int.min_le_right _ _
      simp only [Int.natCast_zero, Int.neg_zero, ite_self, Int.zero_mul, Int.zero_add]
      rw [finiteInt_shift rm b.sign _ (by rw [hdb]; exact sig_pos (nz_of hdb zb)) _ _ hk,
        ← roundCore_fin hf rm b.sign b hdb (nz_of hdb zb)]
  · simp only [Bool.not_eq_true] at za
    rw [ite_eq_right (by simp [za])]
    have zb : (decode b).isZero = true := by simp_all
    rw [sig_of_zero hdb zb]
    have hk : Min.min (decode a).qexp (decode b).qexp ≤ (decode a).qexp := Int.min_le_left _ _
    simp only [Int.natCast_zero, Int.neg_zero, ite_self, Int.zero_mul, Int.add_zero]
    rw [finiteInt_shift rm a.sign _ (by rw [hda]; exact sig_pos (nz_of hda za)) _ _ hk,
      ← roundCore_fin hf rm a.sign a hda (nz_of hda za)]

private theorem addZI_sub (hf : Good f) (rm : RoundingMode) (a b : Bits f) (hna : a.isNaN = false)
    (hnb : b.isNaN = false)
    (h : ¬ (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64)) = true) :
    (BitVec.ofNat f.width (addZI (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 true).1.toNat,
      (addZI (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 true).2) = Ref.sub x86Policy f rm a b := by
  unfold addZI; rw [SSE.ref_sub_eq_cases]
  rw [propagate2_none hna hnb]
  simp only [isInfU_eq hf, isZeroU_eq hf, signU_eq hf, isSubU_eq hf, Bool.bne_true]
  by_cases ia : (decode a).isInf = true
  · rw [ite_eq_left ia]
    by_cases ib : (decode b).isInf = true
    · rw [ite_eq_left ib, decode_inf ia, decode_inf ib]
      simp only
      have e : (a.sign == !b.sign) = (a.sign != b.sign) := by cases a.sign <;> cases b.sign <;> rfl
      rw [e]
      by_cases hs : (a.sign != b.sign) = true
      · rw [ite_eq_left hs, ite_eq_left hs, infU_eq hf]
      · rw [ite_eq_right hs, ite_eq_right hs]; exact invalid_eq hf
    · simp only [Bool.not_eq_true] at ib
      rw [ite_eq_right (by simp [ib]), decode_inf ia, (fin_of hf b hnb ib).1]
      simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ia, Bool.false_or]
  rw [ite_eq_right ia]
  simp only [Bool.not_eq_true] at ia
  obtain ⟨hda, hfa⟩ := fin_of hf a hna ia
  by_cases ib : (decode b).isInf = true
  · rw [ite_eq_left ib, hda, decode_inf ib]
    simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ib, Bool.or_false]
  rw [ite_eq_right ib]
  simp only [Bool.not_eq_true] at ib
  obtain ⟨hdb, hfb⟩ := fin_of hf b hnb ib
  rw [hfa, hfb] at h
  have hden := denormalFlag_two a b
  have hzx := isZero_of_finite hda
  have hzy := isZero_of_finite hdb
  rw [hzx, hzy] at h ⊢
  rw [hda, hdb]
  simp only [sumExact, hden]
  by_cases za : (a.bexp == 0 && a.frac == 0) = true
  · rw [ite_eq_left za]
    have hsx : sint f (Value.finite a.sign a.bexp a.frac : Value f) = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at za; simp [sint, Value.sig, za]
    rw [hsx, Int.zero_mul, Int.zero_add]
    by_cases zb : (b.bexp == 0 && b.frac == 0) = true
    · rw [ite_eq_left zb]
      have hsy : sint f (Value.finite (!b.sign) b.bexp b.frac : Value f) = 0 := by
        simp only [Bool.and_eq_true, beq_iff_eq] at zb; simp [sint, Value.sig, zb]
      rw [hsy, Int.zero_mul, isSubnormal_of_finite hda, isSubnormal_of_finite hdb, zero_bits hf]
      simp only [Bool.and_eq_true, beq_iff_eq] at za zb
      unfold finiteInt Spec.sumZeroSign
      simp [za, zb, Value.sign, Value.isZero, Value.cls]
      rfl
    · rw [ite_eq_right zb]
      have hnz : b.bexp ≠ 0 ∨ b.frac ≠ 0 := by simp at zb; lia
      have hsy : sint f (Value.finite (!b.sign) b.bexp b.frac : Value f) =
          if (!b.sign) then -((decode b).sig : Int) else (decode b).sig := by rw [hdb]; rfl
      have hq : (Value.finite (!b.sign) b.bexp b.frac : Value f).qexp = (decode b).qexp := by rw [hdb]; rfl
      rw [hsy, hq]
      have hc := roundCore_fin hf rm (!b.sign) b hdb hnz
      rw [finiteInt_shift rm (!b.sign) _ (by rw [hdb]; exact sig_pos hnz) _ _ (by
        rw [← hq]; exact Int.min_le_right _ _), ← hc]
  · rw [ite_eq_right za]
    have zb : (b.bexp == 0 && b.frac == 0) = true := by simp_all
    have hnz : a.bexp ≠ 0 ∨ a.frac ≠ 0 := by simp at za; lia
    have hsy : sint f (Value.finite (!b.sign) b.bexp b.frac : Value f) = 0 := by
      simp only [Bool.and_eq_true, beq_iff_eq] at zb; simp [sint, Value.sig, zb]
    rw [hsy, Int.zero_mul, Int.add_zero]
    have hsx : sint f (Value.finite a.sign a.bexp a.frac : Value f) =
        if a.sign then -((decode a).sig : Int) else (decode a).sig := by rw [hda]; rfl
    have hq : (Value.finite a.sign a.bexp a.frac : Value f).qexp = (decode a).qexp := by rw [hda]
    rw [hsx, hq]
    have hc := roundCore_fin hf rm a.sign a hda hnz
    rw [finiteInt_shift rm a.sign _ (by rw [hda]; exact sig_pos hnz) _ _ (by
      rw [← hq]; exact Int.min_le_left _ _), ← hc]

theorem addS_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (addS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (addS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.add x86Policy f rm a b := by
  unfold addS; rw [isNaNU_eq hf, isNaNU_eq hf]
  split
  · rename_i h; rw [SSE.ref_add_eq_cases]; rw [propagate2_some hf a b h]
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · rename_i h
      have := addU_eq hf rm a b; unfold addU at this; rw [ite_eq_left h] at this; exact this
    · rename_i h; exact addZI_add hf rm a b hn.1 hn.2 h

theorem subS_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (subS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (subS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.sub x86Policy f rm a b := by
  unfold subS; rw [isNaNU_eq hf, isNaNU_eq hf]
  split
  · rename_i h; rw [SSE.ref_sub_eq_cases]; rw [propagate2_some hf a b h]
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · rename_i h
      have := subU_eq hf rm a b; unfold subU at this; rw [ite_eq_left h] at this; exact this
    · rename_i h; exact addZI_sub hf rm a b hn.1 hn.2 h

private theorem zeroOne (_hf : Good f) {a b : Bits f} (hda : decode a = .finite a.sign a.bexp a.frac)
    (hdb : decode b = .finite b.sign b.bexp b.frac)
    (h : ¬ (!(decode a).isZero && !(decode b).isZero) = true) :
    (Value.finite a.sign a.bexp a.frac : Value f).sig * (Value.finite b.sign b.bexp b.frac : Value f).sig = 0 := by
  rw [← hda, ← hdb]
  by_cases za : (decode a).isZero = true
  · rw [sig_of_zero hda za, Nat.zero_mul]
  · have zb : (decode b).isZero = true := by simp_all
    rw [sig_of_zero hdb zb, Nat.mul_zero]

private theorem mulZI_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) (hna : a.isNaN = false)
    (hnb : b.isNaN = false)
    (h : ¬ (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64)) = true) :
    (BitVec.ofNat f.width (mulZI (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulZI (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.mul x86Policy f rm a b := by
  unfold mulZI; rw [SSE.ref_mul_eq_cases]
  rw [propagate2_none hna hnb]
  simp only [isInfU_eq hf, isZeroU_eq hf, signU_eq hf, isSubU_eq hf]
  by_cases ia : (decode a).isInf = true
  · rw [ite_eq_left ia]
    by_cases zb : (decode b).isZero = true
    · rw [ite_eq_left zb, decode_inf ia]; simp only; rw [ite_eq_left zb]; exact invalid_eq hf
    · rw [ite_eq_right zb, decode_inf ia]; simp only; rw [ite_eq_right zb]
      simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ia, Bool.false_or]
  rw [ite_eq_right ia]
  simp only [Bool.not_eq_true] at ia
  obtain ⟨hda, hfa⟩ := fin_of hf a hna ia
  by_cases ib : (decode b).isInf = true
  · rw [ite_eq_left ib]
    by_cases za : (decode a).isZero = true
    · rw [ite_eq_left za, hda, decode_inf ib]; simp only
      rw [hda] at za; rw [ite_eq_left za]; exact invalid_eq hf
    · rw [ite_eq_right za, hda, decode_inf ib]; simp only
      rw [hda] at za; rw [ite_eq_right za]
      simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ib, Bool.or_false]
  rw [ite_eq_right ib]
  simp only [Bool.not_eq_true] at ib
  obtain ⟨hdb, hfb⟩ := fin_of hf b hnb ib
  rw [hfa, hfb] at h
  have hp := zeroOne hf hda hdb h
  rw [hda, hdb]
  simp only [hp, ite_true, denormalFlag_two]
  rw [zero_bits hf]
  rfl

private theorem divZI_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) (hna : a.isNaN = false)
    (hnb : b.isNaN = false)
    (h : ¬ (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64) (fracU (Consts.of f) b.toNat.toUInt64)) = true) :
    (BitVec.ofNat f.width (divZI (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divZI (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div x86Policy f rm a b := by
  unfold divZI; rw [SSE.ref_div_eq_cases]
  rw [propagate2_none hna hnb]
  simp only [isInfU_eq hf, isZeroU_eq hf, signU_eq hf, isSubU_eq hf]
  by_cases ia : (decode a).isInf = true
  · rw [ite_eq_left ia]
    by_cases ib : (decode b).isInf = true
    · rw [ite_eq_left ib, decode_inf ia, decode_inf ib]; exact invalid_eq hf
    · rw [ite_eq_right ib, decode_inf ia]
      simp only [Bool.not_eq_true] at ib
      rw [(fin_of hf b hnb ib).1]
      simp only [infU_eq hf, denormalFlag_one, isSubnormal_of_inf ia, Bool.false_or]
  rw [ite_eq_right ia]
  simp only [Bool.not_eq_true] at ia
  obtain ⟨hda, hfa⟩ := fin_of hf a hna ia
  by_cases ib : (decode b).isInf = true
  · rw [ite_eq_left ib, hda, decode_inf ib]
    simp only [zero_bits hf, denormalFlag_one, isSubnormal_of_inf ib, Bool.or_false, Spec.zero]
  rw [ite_eq_right ib]
  simp only [Bool.not_eq_true] at ib
  obtain ⟨hdb, hfb⟩ := fin_of hf b hnb ib
  rw [hfa, hfb] at h
  by_cases zb : (decode b).isZero = true
  · rw [ite_eq_left zb]
    by_cases za : (decode a).isZero = true
    · rw [ite_eq_left za, hda, hdb]; simp only
      rw [hda] at za; rw [hdb] at zb
      rw [ite_eq_left zb, ite_eq_left za]; exact invalid_eq hf
    · rw [ite_eq_right za, hda, hdb]; simp only
      rw [hda] at za; rw [hdb] at zb
      rw [ite_eq_left zb, ite_eq_right za, infU_eq hf]
  · rw [ite_eq_right zb]
    have za : (decode a).isZero = true := by simp_all
    have hs := sig_of_zero hda za
    rw [hda, hdb]; simp only
    rw [hdb] at zb; rw [hda] at hs
    simp only [zb, Bool.false_eq_true, ite_false, hs, ite_true, denormalFlag_two]
    rw [zero_bits hf]
    rfl

theorem mulS_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (mulS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.mul x86Policy f rm a b := by
  unfold mulS; rw [isNaNU_eq hf, isNaNU_eq hf]
  split
  · rename_i h; rw [SSE.ref_mul_eq_cases]; rw [propagate2_some hf a b h]
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · rename_i h
      have := mulU_eq hf rm a b; unfold mulU at this; rw [ite_eq_left h] at this; exact this
    · rename_i h; exact mulZI_eq hf rm a b hn.1 hn.2 h

theorem divS_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (divS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divS f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div x86Policy f rm a b := by
  unfold divS; rw [isNaNU_eq hf, isNaNU_eq hf]
  split
  · rename_i h; rw [SSE.ref_div_eq_cases]; rw [propagate2_some hf a b h]
  · rename_i hn
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hn
    split
    · rename_i h
      have := divU_eq f hf rm a b; unfold divU at this; rw [ite_eq_left h] at this; exact this
    · rename_i h; exact divZI_eq hf rm a b hn.1 hn.2 h

theorem sqrtS_eq (hf : Good f) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtS f (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtS f (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt x86Policy f rm a := by
  unfold sqrtS; rw [isNaNU_eq hf]
  split
  · rename_i h; rw [SSE.ref_sqrt_eq_cases]; rw [propagate1_some hf a h]
  · rename_i hn
    simp only [Bool.not_eq_true] at hn
    simp only [isZeroU_eq hf, isInfU_eq hf, signU_eq hf]
    rw [SSE.ref_sqrt_eq_cases]
    rw [propagate1_none hn]
    simp only
    by_cases za : (decode a).isZero = true
    · rw [ite_eq_left za]
      have ia : (decode a).isInf = false := by
        cases h : (decode a).isInf
        · rfl
        · rw [isZero_of_inf h] at za; exact absurd za (by decide)
      obtain ⟨hda, -⟩ := fin_of hf a hn ia
      rw [hda]; rw [hda] at za; simp only [za, ite_true, ofNat_toU hf a]
    rw [ite_eq_right za]
    by_cases ia : (decode a).isInf = true
    · rw [ite_eq_left ia, decode_inf ia]
      cases hs : a.sign
      · simp only [Bool.false_eq_true, ite_false, infU_eq hf]
      · simp only [ite_true]; exact invalid_eq hf
    rw [ite_eq_right ia]
    simp only [Bool.not_eq_true] at ia za
    obtain ⟨hda, hfa⟩ := fin_of hf a hn ia
    split
    · rename_i hs
      rw [hda]; rw [hda] at za
      simp only [Value.sign, hs, ite_true]
      rw [hs] at za
      rw [ite_eq_right (by simp [za])]
      exact invalid_eq hf
    · rename_i hs
      have := sqrtU_eq hf rm a
      rw [SSE.ref_sqrt_eq_cases] at this
      rw [propagate1_none hn] at this
      exact this

/-- In a format with no tiny square root, `sqrtSN` is `sqrtS`. -/
private theorem sqrtSN_eq_sqrtS (hf : Good f) (hr : (f.fracBits : Int) ≤ -f.emin) (rm : RoundingMode)
    (a : Bits f) :
    sqrtSN (Consts.of f) rm a.toNat.toUInt64 = sqrtS f (Consts.of f) rm a.toNat.toUInt64 := by
  unfold sqrtSN sqrtS
  cases hn : isNaNU (Consts.of f) a.toNat.toUInt64 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  cases hz : isZeroU (Consts.of f) a.toNat.toUInt64 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  cases hi : isInfU (Consts.of f) a.toNat.toUInt64 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  cases hs : signU (Consts.of f) a.toNat.toUInt64 <;> simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [isNaNU_eq hf] at hn
  rw [isZeroU_eq hf] at hz
  rw [isInfU_eq hf] at hi
  obtain ⟨-, hfin⟩ := fin_of hf a hn hi
  rw [hz] at hfin
  unfold sqrtU
  rw [ite_eq_left (by rw [hfin, hs, sqrtExpOk_of hf hr a]; rfl)]

/-- **The square root without fallback** is the reference, in a format with
no tiny square root. -/
theorem sqrtSN_eq (hf : Good f) (hr : (f.fracBits : Int) ≤ -f.emin) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtSN (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtSN (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt x86Policy f rm a := by
  rw [sqrtSN_eq_sqrtS hf hr]; exact sqrtS_eq hf rm a

end

end Fast
end X86Float
