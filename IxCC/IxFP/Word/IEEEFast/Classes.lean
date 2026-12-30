/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Spec.IEEE.Ref.Basic

/-!
# Operand classes in `UInt64`, and exact results

NaN, signalling-NaN, zero, infinity and quiet-NaN tests on `UInt64`
encodings, the quiet bit and quieting (`isNaNU`, `isSNaNU`, `isZeroU`,
`isInfU`, `isQNaNU`, `qbitU`, `quietU`) and the infinity encodings
(`infU`), with their meaning on `Bits` (`*_eq`); and the two halves of an
exactly representable result: `finiteInt_shift` (the reference rounds
`±m · 2^q`, given at a finer exponent `k ≤ q`, as `±m · 2^q`) and
`roundCore_fin` (`roundCore` on the fields of a finite nonzero operand is
that rounding).  Architecture-neutral: the NaN rules (which NaN, which
default NaN) are the architectures' (`X86Float.Fast.nan2U`, …).
-/

namespace IEEEFloat
namespace Fast

open Ref

section
variable {f : Format}

/-- The quiet bit `2^(fb-1)`. -/
@[inline] def qbitU (C : Consts) : UInt64 := C.hidden >>> 1

@[inline] def isNaNU (C : Consts) (u : UInt64) : Bool := bexpU C u == C.maxBE && fracU C u != 0

@[inline] def isSNaNU (C : Consts) (u : UInt64) : Bool := isNaNU C u && fracU C u < qbitU C

@[inline] def quietU (C : Consts) (u : UInt64) : UInt64 := u ||| qbitU C

theorem qbitU_toNat (hf : Good f) : (qbitU (Consts.of f)).toNat = Value.quietBit f := by
  unfold qbitU Value.quietBit
  rw [UInt64.toNat_shiftRight, hidden_toNat hf]
  simp only [UInt64.toNat_one, Nat.one_mod, Nat.shiftRight_eq_div_pow, Nat.pow_one]
  have : f.fracBits = (f.fracBits - 1) + 1 := by have := hf.p3; unfold Format.fracBits; lia
  conv => lhs; rw [this, Nat.pow_succ]
  simp

theorem isNaNU_eq (hf : Good f) (a : Bits f) : isNaNU (Consts.of f) a.toNat.toUInt64 = a.isNaN := by
  unfold isNaNU
  rw [beq_toNat, bne_zero, bexpU_toNat hf, fracU_toNat hf, maxBE_toNat hf]
  cases h : a.isNaN
  · have := mt (Bits.isNaN_iff a).2 (by simp [h])
    simp only [Format.maxBExp] at this
    by_cases h1 : a.bexp = 2 ^ f.e - 1 <;> simp_all
  · have := (Bits.isNaN_iff a).1 h
    simp only [Format.maxBExp] at this
    simp [this.1, this.2]

theorem isSNaNU_eq (hf : Good f) (a : Bits f) : isSNaNU (Consts.of f) a.toNat.toUInt64 = a.isSNaN := by
  unfold isSNaNU
  rw [isNaNU_eq hf]
  have hq := qbitU_toNat hf (f := f)
  have hl := Bits.frac_lt a
  have h2 : 2 ^ f.fracBits = 2 * Value.quietBit f := by
    unfold Value.quietBit; rw [← Nat.pow_succ']; congr 1; have := hf.p3; unfold Format.fracBits; lia
  have hqp : 0 < Value.quietBit f := Nat.two_pow_pos _
  cases h : a.isSNaN
  · have hs := mt (Bits.isSNaN_iff a).2 (by simp [h])
    cases hn : a.isNaN
    · rfl
    · have := (Bits.isNaN_iff a).1 hn
      simp only [Bool.true_and, decide_eq_false_iff_not, UInt64.lt_iff_toNat_lt, fracU_toNat hf, hq]
      intro hlt
      apply hs
      refine ⟨this.1, this.2, ?_⟩
      rw [Nat.div_eq_of_lt hlt]
  · have := (Bits.isSNaN_iff a).1 h
    have hn : a.isNaN = true := (Bits.isNaN_iff a).2 ⟨this.1, this.2.1⟩
    simp only [hn, Bool.true_and, decide_eq_true_eq, UInt64.lt_iff_toNat_lt, fracU_toNat hf, hq]
    have h3 := this.2.2
    false_or_by_contra; rename_i hge
    have : a.frac / Value.quietBit f = 1 := by
      apply Nat.div_eq_of_lt_le <;> lia
    lia

@[inline] def isZeroU (C : Consts) (u : UInt64) : Bool := bexpU C u == 0 && fracU C u == 0

@[inline] def isInfU (C : Consts) (u : UInt64) : Bool := bexpU C u == C.maxBE && fracU C u == 0

@[inline] def isQNaNU (C : Consts) (u : UInt64) : Bool := isNaNU C u && !isSNaNU C u

/-- The infinity of sign `s`. -/
@[inline] def infU (C : Consts) (s : Bool) : UInt64 := (if s then C.signBit else 0) + C.infBits

theorem zero_bits (hf : Good f) (s : Bool) :
    BitVec.ofNat f.width (if s then (Consts.of f).signBit else 0).toNat = encode (Value.zero s : Value f) := by
  rw [sgn_toNat hf, Value.zero, encode_eq_encodeFields, encodeFields]; rw [ofFields_eq]; simp

theorem isZeroU_eq (hf : Good f) (a : Bits f) :
    isZeroU (Consts.of f) a.toNat.toUInt64 = (decode a).isZero := by
  unfold isZeroU
  rw [beq_zero, beq_zero, bexpU_toNat hf, fracU_toNat hf]
  by_cases hm : a.bexp = f.maxBExp
  · have h0 : a.bexp ≠ 0 := fun h => Bits.zero_ne_maxBExp (f := f) (by have := hf.e2; lia) (h ▸ hm)
    have hb : (a.bexp == 0) = false := by simp [h0]
    simp only [decode_eq_decodeFields, decodeFields]; rw [ite_eq_left hm, hb, Bool.false_and]
    split
    · rfl
    · simp only [Value.isZero, Value.cls]; split <;> rfl
  · rw [isZero_of_finite (decode_finite hm)]

theorem isInfU_eq (hf : Good f) (a : Bits f) :
    isInfU (Consts.of f) a.toNat.toUInt64 = (decode a).isInf := by
  unfold isInfU
  rw [beq_toNat, bexpU_toNat hf, maxBE_toNat hf, beq_zero, fracU_toNat hf]
  have e : f.maxBExp = 2 ^ f.e - 1 := rfl
  simp only [decode_eq_decodeFields, decodeFields]
  by_cases hm : a.bexp = f.maxBExp
  · rw [ite_eq_left hm, ← e, hm]
    by_cases h0 : a.frac = 0 <;> simp [h0, Value.isInf]
  · rw [ite_eq_right hm, ← e]; simp [hm, Value.isInf]

theorem isQNaN_decode (a : Bits f) : (decode a).isQNaN = (a.isNaN && !a.isSNaN) := by
  unfold Bits.isNaN Bits.isSNaN
  generalize decode a = v
  cases v with
  | nan s m => simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]; split <;> rfl
  | inf s => rfl
  | finite s be m => simp only [Value.isQNaN, Value.isSNaN, Value.isNaN, Value.cls]; split <;> (try split) <;> rfl

theorem isQNaNU_eq (hf : Good f) (a : Bits f) :
    isQNaNU (Consts.of f) a.toNat.toUInt64 = (decode a).isQNaN := by
  unfold isQNaNU; rw [isNaNU_eq hf, isSNaNU_eq hf, isQNaN_decode]

theorem infU_eq (hf : Good f) (s : Bool) :
    BitVec.ofNat f.width (infU (Consts.of f) s).toNat = Spec.inf f s := by
  unfold infU Spec.inf
  have hi := infBits_lt (f := f)
  have hs := sgn_le (f := f) s
  have h2 : 2 ^ (f.e + f.fracBits) * 2 ≤ 2 ^ 64 := by
    rw [← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) (by have := hf.e_fb; lia)
  rw [add_toNat_of_lt _ _ (by rw [sgn_toNat hf, infBits_toNat hf]; lia), sgn_toNat hf, infBits_toNat hf]
  rw [encode_eq_encodeFields, encodeFields, ofFields_eq]; simp [Format.maxBExp]

theorem bexp_ne_of (a : Bits f) (hn : a.isNaN = false) (hi : (decode a).isInf = false) :
    a.bexp ≠ f.maxBExp := by
  intro hm
  unfold Bits.isNaN at hn; simp only [decode_eq_decodeFields, decodeFields] at hn
  simp only [decode_eq_decodeFields, decodeFields] at hi
  rw [ite_eq_left hm] at hn hi
  by_cases h0 : a.frac = 0
  · rw [ite_eq_left h0] at hi; simp [Value.isInf] at hi
  · rw [ite_eq_right h0] at hn; simp [Value.isNaN] at hn

theorem sig_zero {s : Bool} {be m : Nat} (h : (Value.finite s be m : Value f).isZero = true) :
    (Value.finite s be m : Value f).sig = 0 := by
  simp only [Value.isZero, Value.cls] at h
  by_cases hb : be = 0
  · by_cases hm : m = 0
    · simp [Value.sig, hb, hm]
    · simp [hb, hm] at h
  · simp [hb] at h

theorem decode_inf {a : Bits f} (h : (decode a).isInf = true) : decode a = .inf a.sign := by
  simp only [decode_eq_decodeFields, decodeFields] at h ⊢
  by_cases h1 : a.bexp = f.maxBExp
  · by_cases h2 : a.frac = 0
    · simp [h1, h2]
    · simp [h1, h2, Value.isInf] at h
  · simp [h1, Value.isInf] at h

theorem isNaN_of_inf {a : Bits f} (h : (decode a).isInf = true) : a.isNaN = false := by
  unfold Bits.isNaN; rw [decode_inf h]; rfl

theorem isSubnormal_of_inf {a : Bits f} (h : (decode a).isInf = true) : a.isSubnormal = false := by
  unfold Bits.isSubnormal; rw [decode_inf h]; rfl

theorem isZero_of_inf {a : Bits f} (h : (decode a).isInf = true) : (decode a).isZero = false := by
  rw [decode_inf h]; rfl

/-- The reference rounds `±m · 2^q`, written at the exponent `k ≤ q`, as `±m · 2^q`. -/
theorem finiteInt_shift (rm : RoundingMode) (s : Bool) (m : Nat) (hm : 0 < m) (q k : Int) (hk : k ≤ q)
    (zs : Bool) :
    finiteInt f rm ((if s then -(m : Int) else m) * 2 ^ (q - k).toNat) k zs = Ref.roundBits f rm s m 1 q := by
  have hB : (0 : Int) < 2 ^ (q - k).toNat := Int.pow_pos (by decide)
  have hs0 : (if s then -(m : Int) else m) * 2 ^ (q - k).toNat ≠ 0 := by
    apply Int.mul_ne_zero _ (Int.ne_of_gt hB); cases s <;> simp <;> lia
  have hneg : decide ((if s then -(m : Int) else m) * 2 ^ (q - k).toNat < 0) = s := by
    cases s
    · simp only [Bool.false_eq_true, ite_false, decide_eq_false_iff_not, Int.not_lt]
      exact Int.mul_nonneg (by lia) (Int.le_of_lt hB)
    · simp only [ite_true, decide_eq_true_eq]
      exact Int.mul_neg_of_neg_of_pos (by lia) hB
  have habs : ((if s then -(m : Int) else m) * 2 ^ (q - k).toNat).natAbs = m * 2 ^ (q - k).toNat := by
    rw [Int.natAbs_mul, Int.natAbs_pow]; cases s <;> simp
  unfold finiteInt
  rw [ite_eq_right hs0, hneg, habs]
  unfold Ref.roundBits
  rw [round_exact f rm _ _ 1 m k q Nat.one_pos (by
    rw [scale_fst, scale_snd, show (k - q).toNat = 0 by lia, Nat.pow_zero, Nat.mul_one,
      Nat.one_mul, show (-(k - q)).toNat = (q - k).toNat by lia])]

/-- `roundCore` on the fields of a finite nonzero operand rounds its value. -/
theorem roundCore_fin (hf : Good f) (rm : RoundingMode) (s : Bool) (a : Bits f)
    (hd : decode a = .finite a.sign a.bexp a.frac) (hnz : a.bexp ≠ 0 ∨ a.frac ≠ 0) :
    (BitVec.ofNat f.width (roundCore (Consts.of f) rm s
          (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64))
          (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64))).1.toNat,
        (roundCore (Consts.of f) rm s
          (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64))
          (qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64))).2) =
      Ref.roundBits f rm s (decode a).sig 1 (decode a).qexp := by
  have hm := sigU_toNat hf a a.sign
  have hml := sigU_lt hf a
  have hq := qexpU_eq hf a a.sign
  rw [← hd] at hm hq
  have h0 : 0 < (decode a).sig := by
    rw [hd]; simp only [Value.sig]; have := Nat.two_pow_pos f.fracBits; split <;> lia
  have hp53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  rw [← hm, ← hq]
  exact roundCore_eq f hf rm s _ _ (by rw [hm]; exact h0)
    (by have : 2 ^ 53 < 2 ^ 63 := by decide
        lia)

/-- Quieting a NaN in `UInt64` is `Bits.quiet`. -/
theorem quietU_toBits (hf : Good f) (a : Bits f) :
    BitVec.ofNat f.width (quietU (Consts.of f) a.toNat.toUInt64).toNat = a.quiet := by
  unfold quietU Bits.quiet Bits.quietMask
  apply BitVec.eq_of_toNat_eq
  have hq : Value.quietBit f < 2 ^ f.width := by
    unfold Value.quietBit Format.width
    exact Nat.pow_lt_pow_right (by decide) (by lia)
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    UInt64.toNat_or, toU_toNat hf, qbitU_toNat hf]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt hq)

end

end Fast
end IEEEFloat
