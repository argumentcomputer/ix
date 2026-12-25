/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Mul
import IxFP.Word.X86Fast.Cmp
import IxFP.Word.IEEEFast.RtoArith
import IxFP.Word.IEEEFast.Round
import IxFP.Spec.X86.Ref.Correct
import IxFP.Spec.X86.Policy
import IxFP.Word.IEEEFast.Fma

open IEEEFloat

/-!
# Fast fused multiply-add

`fmaU` computes all of `Ref.fma` in `UInt64` arithmetic (`fmaU_eq`), with
no fallback to the reference.  NaN, infinite and zero operands follow the
case split of `Ref.fma` (`fmaSpecU`): NaN propagation in the order `x`,
`y`, `z` with quieting, invalid only for a signalling operand (so
`0 × ∞ + qNaN` raises none, SDM Vol. 1 Table 14-17); `0 × ∞` and `∞ - ∞` give the
default NaN; a zero addend with a finite nonzero product is the rounded
product (the multiplication kernel `mulFin`, not `mulU`, whose fallback to
`Ref.mul` such operands never take).

With all three operands finite and nonzero, the kernel is the core's
policy-generic one (`IEEEFloat/Fast/Fma.lean`, which explains the exact
128-bit product, the alignment with a sticky bit and the compression) at
the x86 rounding choices: tininess after rounding, no exact-tiny
underflow, no output flushing, and the denormal flag (`fmaTail`,
`fmaFin`).  `fmaFin_spec` is the core `fmaFinW_spec` at `x86Policy`, whose
reference rounding `Ref.finiteIntP x86Policy` is `Ref.finiteInt` by
definition.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

-- `f` is unused since the zero-addend case calls `mulFin`; it keeps its name
-- for callers that pass it by name (`fmaSpecU (f := …)`)
set_option linter.unusedVariables false in
/-- Fused multiply-add when some operand is a NaN, an infinity or a zero:
the case split of `Ref.fma`, in `UInt64`.  A zero addend with a finite
nonzero product is the rounded product (`mulFin`); a zero product with a
finite nonzero addend is the addend, rounded (exactly) by `roundCore`. -/
def fmaSpecU (f : Format) (C : Consts) (rm : RoundingMode) (ux uy uz : UInt64) : UInt64 × Flags :=
  let zeroInf := (isZeroU C ux && isInfU C uy) || (isInfU C ux && isZeroU C uy)
  if isNaNU C ux || isNaNU C uy || isNaNU C uz then nan3U C ux uy uz
  else if zeroInf then (defNaNU C, { invalid := true })
  else
    let ps := signU C ux != signU C uy
    let dn : Flags := { denormal := isSubU C ux || isSubU C uy || isSubU C uz }
    if isInfU C ux || isInfU C uy then
      if isInfU C uz && signU C uz != ps then (defNaNU C, { invalid := true })
      else (infU C ps, dn)
    else if isInfU C uz then (infU C (signU C uz), dn)
    else if isZeroU C ux || isZeroU C uy then
      if isZeroU C uz then
        ((if (if ps == signU C uz then ps else rm == .down) then C.signBit else 0), dn)
      else
        let bez := bexpU C uz
        let r := roundCore C rm (signU C uz) (sigU C bez (fracU C uz)) (qexpU C bez)
        (r.1, r.2 ||| dn)
    else mulFin C rm ux uy

/-- The end of the main path: the core `fmaTailW` at the x86 rounding
choices.  A separate function with scalar arguments, so that the sum is
never allocated as a `U128`. -/
def fmaTail (C : Consts) (rm : RoundingMode) (neg : Bool) (hi lo : UInt64) (j : Int) (den : Bool) :
    UInt64 × Flags :=
  IEEEFloat.Fast.fmaTailW C .afterRounding false none rm neg hi lo j den

/-- Fused multiply-add of finite nonzero operands: the core kernel
(`fmaFinW`) at the x86 rounding choices, with the denormal flag, ending in
`fmaTail`. -/
@[inline] def fmaFin (C : Consts) (rm : RoundingMode) (ux uy uz : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.fmaFinWith C (fmaTail C rm) true ux uy uz

/-- Fused multiply-add `x · y + z` on `UInt64` images of encodings. -/
def fmaU (f : Format) (C : Consts) (rm : RoundingMode) (ux uy uz : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ux) (fracU C ux) && finNZ C (bexpU C uy) (fracU C uy) &&
      finNZ C (bexpU C uz) (fracU C uz) then
    fmaFin C rm ux uy uz
  else fmaSpecU f C rm ux uy uz

section
variable {f : Format}

/-- The fast fused multiply-add, for finite nonzero operands, as `Ref`
computes it. -/
theorem fmaFin_spec (hf : Good f) (rm : RoundingMode) (x y z : Bits f)
    (hnzx : x.bexp ≠ 0 ∨ x.frac ≠ 0) (hnzy : y.bexp ≠ 0 ∨ y.frac ≠ 0)
    (hnzz : z.bexp ≠ 0 ∨ z.frac ≠ 0) :
    (BitVec.ofNat f.width (fmaFin (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64
        z.toNat.toUInt64).1.toNat,
      (fmaFin (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).2) =
    ((finiteInt f rm (IEEEFloat.Fast.fmaExact f x y z).1 (IEEEFloat.Fast.fmaExact f x y z).2 (rm == .down)).1,
      (finiteInt f rm (IEEEFloat.Fast.fmaExact f x y z).1 (IEEEFloat.Fast.fmaExact f x y z).2 (rm == .down)).2 |||
        { denormal := (x.bexp == 0 && x.frac != 0) || (y.bexp == 0 && y.frac != 0) ||
          (z.bexp == 0 && z.frac != 0) }) := by
  exact IEEEFloat.Fast.fmaFinW_spec x86Policy true hf rm x y z hnzx hnzy hnzz

theorem fmaSpecU_eq (hf : Good f) (rm : RoundingMode) (x y z : Bits f)
    (hnf : (finNZ (Consts.of f) (bexpU (Consts.of f) x.toNat.toUInt64) (fracU (Consts.of f) x.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) y.toNat.toUInt64) (fracU (Consts.of f) y.toNat.toUInt64) &&
      finNZ (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64) (fracU (Consts.of f) z.toNat.toUInt64)) = false) :
    (BitVec.ofNat f.width
        (fmaSpecU f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).1.toNat,
      (fmaSpecU f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).2) =
      Ref.fma x86Policy f rm x y z := by
  unfold fmaSpecU
  simp only [isNaNU_eq hf, isZeroU_eq hf, isInfU_eq hf, signU_eq hf, isSubU_eq hf]
  rw [SSE.ref_fma_eq_cases]
  simp only [IEEEFloat.Ref.decode_sign]
  by_cases hn : (x.isNaN || y.isNaN || z.isNaN) = true
  · rw [ite_eq_left hn, propagate3_some hf x y z hn]
  · have hx : x.isNaN = false := by simp_all
    have hy : y.isNaN = false := by simp_all
    have hz : z.isNaN = false := by simp_all
    rw [ite_eq_right hn, propagate3_none hx hy hz]
    simp only
    by_cases hzi : (((decode x).isZero && (decode y).isInf) || ((decode x).isInf && (decode y).isZero)) = true
    · rw [ite_eq_left hzi, ite_eq_left hzi]; exact invalid_eq hf
    rw [ite_eq_right hzi, ite_eq_right hzi, denormalFlag_three]
    by_cases hi : ((decode x).isInf || (decode y).isInf) = true
    · rw [ite_eq_left hi, ite_eq_left hi]
      by_cases hzs : ((decode z).isInf && z.sign != (x.sign != y.sign)) = true
      · rw [ite_eq_left hzs, ite_eq_left hzs]; exact invalid_eq hf
      · rw [ite_eq_right hzs, ite_eq_right hzs, infU_eq hf]
    rw [ite_eq_right hi, ite_eq_right hi]
    by_cases hiz : (decode z).isInf = true
    · rw [ite_eq_left hiz, ite_eq_left hiz, infU_eq hf]
    rw [ite_eq_right hiz, ite_eq_right hiz]
    simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hi hiz
    have dx := decode_finite (bexp_ne_of x hx hi.1)
    have dy := decode_finite (bexp_ne_of y hy hi.2)
    have dz := decode_finite (bexp_ne_of z hz hiz)
    have hsint : sint f (decode z) = if z.sign then -((decode z).sig : Int) else (decode z).sig := by
      rw [dz]; rfl
    by_cases hpz : ((decode x).isZero || (decode y).isZero) = true
    · rw [ite_eq_left hpz]
      have hp : (decode x).sig * (decode y).sig = 0 := by
        rcases Bool.or_eq_true_iff.1 hpz with h | h
        · rw [dx] at h ⊢; rw [sig_zero h, Nat.zero_mul]
        · rw [dy] at h ⊢; rw [sig_zero h, Nat.mul_zero]
      simp only [hp]
      by_cases hzz : (decode z).isZero = true
      · rw [ite_eq_left hzz]
        have hz0 : (decode z).sig = 0 := by rw [dz] at hzz ⊢; exact sig_zero hzz
        rw [hsint, hz0, zero_bits hf]
        unfold finiteInt
        simp [hzz]
        rfl
      · rw [ite_eq_right hzz]
        have hmz := sigU_toNat hf z z.sign
        have hmzl := sigU_lt hf z
        have hqz := qexpU_eq hf z z.sign
        rw [← dz] at hmz hqz
        have hnz : z.bexp ≠ 0 ∨ z.frac ≠ 0 := by
          rw [isZero_of_finite dz] at hzz; simp at hzz; lia
        have hz0 : 0 < (decode z).sig := by rw [dz]; exact sig_pos hnz
        have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
        have hcore : (BitVec.ofNat f.width (roundCore (Consts.of f) rm z.sign
              (sigU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64) (fracU (Consts.of f) z.toNat.toUInt64))
              (qexpU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64))).1.toNat,
            (roundCore (Consts.of f) rm z.sign
              (sigU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64) (fracU (Consts.of f) z.toNat.toUInt64))
              (qexpU (Consts.of f) (bexpU (Consts.of f) z.toNat.toUInt64))).2) =
            Ref.roundBits f rm z.sign (decode z).sig 1 (decode z).qexp := by
          rw [← hmz, ← hqz]
          exact roundCore_eq f hf rm z.sign _ _ (by rw [hmz]; exact hz0)
            (by have : 2 ^ 53 < 2 ^ 63 := by decide
                lia)
        generalize hk : Min.min ((decode x).qexp + (decode y).qexp) (decode z).qexp = k
        have hkz : k ≤ (decode z).qexp := by rw [← hk]; exact Int.min_le_right _ _
        have hB : (0 : Int) < 2 ^ ((decode z).qexp - k).toNat := Int.pow_pos (by decide)
        have hs : (if (x.sign != y.sign) = true then -1 else 1) * ((0 : Nat) : Int) *
              2 ^ ((decode x).qexp + (decode y).qexp - k).toNat +
            sint f (decode z) * 2 ^ ((decode z).qexp - k).toNat =
            (if z.sign then -((decode z).sig : Int) else (decode z).sig) * 2 ^ ((decode z).qexp - k).toNat := by
          rw [hsint]; simp
        rw [hs]
        have hs0 : (if z.sign then -((decode z).sig : Int) else (decode z).sig) *
            2 ^ ((decode z).qexp - k).toNat ≠ 0 := by
          apply Int.mul_ne_zero _ (Int.ne_of_gt hB); cases z.sign <;> simp <;> lia
        have hneg : decide ((if z.sign then -((decode z).sig : Int) else (decode z).sig) *
            2 ^ ((decode z).qexp - k).toNat < 0) = z.sign := by
          cases hzs : z.sign
          · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not, Int.not_lt]
            exact Int.mul_nonneg (by lia) (Int.le_of_lt hB)
          · simp only [ite_true, decide_eq_true_eq]
            exact Int.mul_neg_of_neg_of_pos (by lia) hB
        have habs : ((if z.sign then -((decode z).sig : Int) else (decode z).sig) *
            2 ^ ((decode z).qexp - k).toNat).natAbs = (decode z).sig * 2 ^ ((decode z).qexp - k).toNat := by
          rw [Int.natAbs_mul, Int.natAbs_pow]; cases z.sign <;> simp
        unfold finiteInt
        rw [ite_eq_right hs0, hneg, habs]
        have hround : Ref.roundBits f rm z.sign ((decode z).sig * 2 ^ ((decode z).qexp - k).toNat) 1 k =
            Ref.roundBits f rm z.sign (decode z).sig 1 (decode z).qexp := by
          unfold Ref.roundBits
          rw [round_exact f rm _ _ 1 (decode z).sig k (decode z).qexp Nat.one_pos (by
            rw [scale_fst, scale_snd, show (k - (decode z).qexp).toNat = 0 by lia, Nat.pow_zero, Nat.mul_one,
              Nat.one_mul, show (-(k - (decode z).qexp)).toNat = ((decode z).qexp - k).toNat by lia])]
        rw [hround, ← hcore]
    · rw [ite_eq_right hpz]
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hpz
      have hnzx : x.bexp ≠ 0 ∨ x.frac ≠ 0 := by
        have := hpz.1; rw [isZero_of_finite dx] at this; simp at this; lia
      have hnzy : y.bexp ≠ 0 ∨ y.frac ≠ 0 := by
        have := hpz.2; rw [isZero_of_finite dy] at this; simp at this; lia
      have hfin : ∀ a : Bits f, a.bexp ≠ f.maxBExp →
          finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) =
            (a.bexp != 0 || a.frac != 0) := by
        intro a ha
        unfold finNZ
        rw [maxBE_eq hf, bne_zero, bne_zero, bexpU_toNat hf, fracU_toNat hf]
        simp [ha]
      rw [hfin x (bexp_ne_of x hx hi.1), hfin y (bexp_ne_of y hy hi.2), hfin z (bexp_ne_of z hz hiz)] at hnf
      have hz00 : z.bexp = 0 ∧ z.frac = 0 := by
        simp only [Bool.and_eq_false_iff, Bool.or_eq_false_iff, bne_eq_false_iff_eq] at hnf
        rcases hnf with (h | h) | h
        · lia
        · lia
        · exact h
      have hzsub : z.isSubnormal = false := by rw [isSubnormal_of_finite dz]; simp [hz00.1, hz00.2]
      have hzsig : (decode z).sig = 0 := by rw [dz]; simp [Value.sig, hz00.1, hz00.2]
      have hmu : mulFin (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 =
          mulU f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 := by
        unfold mulU
        rw [ite_eq_left (by
          rw [hfin x (bexp_ne_of x hx hi.1), hfin y (bexp_ne_of y hy hi.2)]
          simp only [Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne]
          exact ⟨hnzx, hnzy⟩)]
      rw [hmu, mulU_eq hf]
      rw [SSE.ref_mul_eq_cases]
      rw [propagate2_none hx hy]
      simp only [dx, dy, hsint, hzsig, denormalFlag_two, hzsub, Bool.or_false]
      have hx0 := sig_pos (f := f) (s := x.sign) hnzx
      have hy0 := sig_pos (f := f) (s := y.sign) hnzy
      generalize (Value.finite x.sign x.bexp x.frac : Value f).sig = mx at hx0 ⊢
      generalize (Value.finite y.sign y.bexp y.frac : Value f).sig = my at hy0 ⊢
      have hp : mx * my ≠ 0 := Nat.mul_ne_zero (by lia) (by lia)
      generalize hkp : (Value.finite x.sign x.bexp x.frac : Value f).qexp +
        (Value.finite y.sign y.bexp y.frac : Value f).qexp = kp
      generalize hk : Min.min kp (decode z).qexp = k
      have hkk : k ≤ kp := by rw [← hk]; exact Int.min_le_left _ _
      have hB : (0 : Int) < 2 ^ (kp - k).toNat := Int.pow_pos (by decide)
      have hs : (if (x.sign != y.sign) = true then -1 else 1) * ((mx * my : Nat) : Int) *
            2 ^ (kp - k).toNat + (if z.sign = true then -((0 : Nat) : Int) else ((0 : Nat) : Int)) *
            2 ^ ((decode z).qexp - k).toNat =
          (if (x.sign != y.sign) = true then -1 else 1) * ((mx * my : Nat) : Int) * 2 ^ (kp - k).toNat := by
        cases z.sign <;> simp
      rw [hs, ite_eq_right hp]
      have hs0 : (if (x.sign != y.sign) = true then -1 else 1) * ((mx * my : Nat) : Int) *
          2 ^ (kp - k).toNat ≠ 0 := by
        apply Int.mul_ne_zero _ (Int.ne_of_gt hB); cases (x.sign != y.sign) <;> simp <;> lia
      have hneg : decide ((if (x.sign != y.sign) = true then -1 else 1) * ((mx * my : Nat) : Int) *
          2 ^ (kp - k).toNat < 0) = (x.sign != y.sign) := by
        have : (0 : Int) < ((mx * my : Nat) : Int) := by lia
        cases (x.sign != y.sign)
        · simp only [Bool.false_eq_true, ite_false, Int.one_mul, decide_eq_false_iff_not, Int.not_lt]
          exact Int.mul_nonneg (by lia) (Int.le_of_lt hB)
        · simp only [ite_true, decide_eq_true_eq]
          exact Int.mul_neg_of_neg_of_pos (by lia) hB
      have habs : ((if (x.sign != y.sign) = true then -1 else 1) * ((mx * my : Nat) : Int) *
          2 ^ (kp - k).toNat).natAbs = mx * my * 2 ^ (kp - k).toNat := by
        rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_natCast]
        cases (x.sign != y.sign) <;> simp
      unfold finiteInt
      rw [ite_eq_right hs0, hneg, habs]
      have hround : Ref.roundBits f rm (x.sign != y.sign) (mx * my * 2 ^ (kp - k).toNat) 1 k =
          Ref.roundBits f rm (x.sign != y.sign) (mx * my) 1 kp := by
        unfold Ref.roundBits
        rw [round_exact f rm _ _ 1 (mx * my) k kp Nat.one_pos (by
          rw [scale_fst, scale_snd, show (k - kp).toNat = 0 by lia, Nat.pow_zero, Nat.mul_one,
            Nat.one_mul, show (-(k - kp)).toNat = (kp - k).toNat by lia])]
      rw [hround]

theorem fmaU_eq (hf : Good f) (rm : RoundingMode) (x y z : Bits f) :
    (BitVec.ofNat f.width
        (fmaU f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).1.toNat,
      (fmaU f (Consts.of f) rm x.toNat.toUInt64 y.toNat.toUInt64 z.toNat.toUInt64).2) =
      Ref.fma x86Policy f rm x y z := by
  unfold fmaU
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hdx, -, hnzx⟩ := finNZ_spec hf x h.1.1
    obtain ⟨hdy, -, hnzy⟩ := finNZ_spec hf y h.1.2
    obtain ⟨hdz, -, hnzz⟩ := finNZ_spec hf z h.2
    rw [fmaFin_spec hf rm x y z hnzx hnzy hnzz]
    rw [SSE.ref_fma_eq_cases]
    rw [propagate3_none (isNaN_of_finite hdx) (isNaN_of_finite hdy) (isNaN_of_finite hdz),
      denormalFlag_three, isSubnormal_of_finite hdx, isSubnormal_of_finite hdy,
      isSubnormal_of_finite hdz, hdx, hdy, hdz]
    simp only [isInf_finite, IEEEFloat.Fast.isZero_finite_nz hnzx,
      IEEEFloat.Fast.isZero_finite_nz hnzy, Bool.and_false, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
    have hp0 : ((if (x.sign != y.sign) = true then -1 else 1) *
        (((Value.finite x.sign x.bexp x.frac : Value f).sig *
          (Value.finite y.sign y.bexp y.frac : Value f).sig : Nat) : Int)) ≠ 0 := by
      have := sig_pos (f := f) (s := x.sign) hnzx
      have := sig_pos (f := f) (s := y.sign) hnzy
      have : ((Value.finite x.sign x.bexp x.frac : Value f).sig *
          (Value.finite y.sign y.bexp y.frac : Value f).sig : Nat) ≠ 0 :=
        Nat.mul_ne_zero (by lia) (by lia)
      split <;> lia
    rw [show (Value.finite x.sign x.bexp x.frac : Value f).sign = x.sign from rfl,
      show (Value.finite y.sign y.bexp y.frac : Value f).sign = y.sign from rfl]
    simp only [hp0, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rfl
  · rename_i h
    exact fmaSpecU_eq hf rm x y z (by simpa using h)

end
end Fast
end X86Float

