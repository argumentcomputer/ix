/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Basic
import IxFP.Word.IEEEFast.Unpack
import IxFP.Spec.IEEE.Ref.Generic

/-!
# Fast conversion to integers, under any policy

`toIntUP P f C rm signed w ua` converts the encoding `ua` to a `w`-bit
integer (`1 ≤ w ≤ 64`, signed or not), rounding in mode `rm`, and returns
its `w`-bit two's-complement pattern zero-extended to `UInt64`.  For a
finite operand that input flushing leaves alone (`toIntGuard`), the magnitude
`sig · 2^qexp` is rounded to an integer by `shiftRoundInt` (an exact left
shift when `qexp ≥ 0` and the result fits in 64 bits, a rounding right
shift otherwise) and checked against the range by one comparison
(`toIntLim`, `toIntInRange`); the kernel `toIntFinW` returns the pattern,
raising precision when inexact.  NaNs,
infinities, flushed operands and out-of-range results take the reference
`Ref.toInt P` (which returns the policy's `intInvalid`).  `toIntUP_eq`
proves it equal to `Ref.toInt P` for every policy, format with
`Fast.Good f`, rounding mode, signedness and width.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- `2^w - 1` (`1 ≤ w ≤ 64`). -/
@[inline] def maskU (w : Nat) : UInt64 := (0 - 1 : UInt64) >>> (64 - w).toUInt64

/-- The largest magnitude of sign `neg` in the range of a `w`-bit integer,
`signed` or not (`1 ≤ w ≤ 64`). -/
@[inline] def toIntLim (signed : Bool) (w : Nat) (neg : Bool) : UInt64 :=
  if signed then ((1 : UInt64) <<< (w - 1).toUInt64) - (if neg then 0 else 1)
  else if neg then 0 else maskU w

/-- The `w`-bit two's-complement pattern of `(-1)^neg · t`, zero-extended. -/
@[inline] def toIntPat (w : Nat) (neg : Bool) (t : UInt64) : UInt64 :=
  if neg then (0 - t) &&& maskU w else t

/-- The finite encoding `ua` rounds (mode `rm`) to an integer in the range
of a `w`-bit integer, `signed` or not: it is zero, or its rounded magnitude
fits in 64 bits (`⌊log₂ sig⌋ + qexp < 64`) and is at most `toIntLim`. -/
@[inline] def toIntInRange (C : Consts) (rm : RoundingMode) (signed : Bool) (w : Nat)
    (ua : UInt64) : Bool :=
  let be := bexpU C ua
  let s := sigU C be (fracU C ua)
  let q := qexpU C be
  let neg := signU C ua
  s == 0 || (decide (((log2U s).toNat : Int) + q < 64) &&
    (shiftRoundInt rm neg s (-q)).1 ≤ toIntLim signed w neg)

/-- The fast-path guard of `toIntUP`: `1 ≤ w ≤ 64`, a finite operand that
input flushing leaves alone (a zero is never flushed), and an in-range
rounded result (`toIntInRange`). -/
@[inline] def toIntGuard (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (signed : Bool)
    (w : Nat) (ua : UInt64) : Bool :=
  let be := bexpU C ua
  decide (1 ≤ w) && decide (w ≤ 64) && be != C.maxBE && (unflushedU P f be || fracU C ua == 0) &&
    toIntInRange C rm signed w ua

/-- The `w`-bit pattern (zero-extended) and flags of the finite encoding
`ua` rounded (mode `rm`) to an integer, assuming `toIntInRange`. -/
@[inline] def toIntFinW (C : Consts) (rm : RoundingMode) (w : Nat) (ua : UInt64) :
    UInt64 × Flags :=
  let be := bexpU C ua
  let s := sigU C be (fracU C ua)
  if s == 0 then (0, {}) else
  let neg := signU C ua
  let r := shiftRoundInt rm neg s (-qexpU C be)
  (toIntPat w neg r.1, { precision := r.2 })

/-- Float to a `w`-bit integer (`signed` or not) under the policy `P`,
rounding in mode `rm`, on encodings in `UInt64`: the kernel when
`toIntGuard` holds, the reference `Ref.toInt P` otherwise; the result is
the `w`-bit pattern, zero-extended. -/
@[inline] def toIntUP (P : Policy) (f : Format) (C : Consts) (rm : RoundingMode) (signed : Bool)
    (w : Nat) (ua : UInt64) : UInt64 × Flags :=
  if toIntGuard P f C rm signed w ua then toIntFinW C rm w ua
  else
    let r := Ref.toInt P f rm signed w (BitVec.ofNat _ ua.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

private theorem maskU_toNat (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) : (maskU w).toNat = 2 ^ w - 1 := by
  unfold maskU
  rw [UInt64.toNat_shiftRight, toNat_toUInt64_of_lt (by lia),
    Nat.mod_eq_of_lt (show 64 - w < 64 by lia), Nat.shiftRight_eq_div_pow]
  have h0 : (0 - 1 : UInt64).toNat = 2 ^ 64 - 1 := rfl
  have e : 2 ^ w * 2 ^ (64 - w) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; lia
  have := Nat.one_le_two_pow (n := 64 - w)
  have := Nat.one_le_two_pow (n := w)
  rw [h0]
  apply Nat.div_eq_of_lt_le
  · rw [Nat.sub_mul, e, Nat.one_mul]; lia
  · rw [Nat.sub_add_cancel Nat.one_le_two_pow, e]; lia

theorem toIntLim_toNat (signed : Bool) (w : Nat) (neg : Bool) (h1 : 1 ≤ w) (h2 : w ≤ 64) :
    (toIntLim signed w neg).toNat =
      if signed then 2 ^ (w - 1) - (if neg then 0 else 1) else if neg then 0 else 2 ^ w - 1 := by
  unfold toIntLim
  have hp := two_pow_toUInt64 (w - 1) (by lia)
  have := Nat.one_le_two_pow (n := w - 1)
  cases signed <;> cases neg <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · exact maskU_toNat w h1 h2
  · rfl
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hp]; exact this), hp]; rfl
  · rw [UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, hp]; simp), hp]; rfl

/-- The range test of `Ref.toInt` as a bound on the magnitude. -/
theorem toInt_range_iff (signed : Bool) (w : Nat) (neg : Bool) (n : Nat) (h1 : 1 ≤ w) :
    ((bif signed then -(2 ^ (w - 1) : Int) else 0) ≤ (if neg then -(n : Int) else n) ∧
      (if neg then -(n : Int) else n) ≤ (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1)) ↔
      n ≤ if signed then 2 ^ (w - 1) - (if neg then 0 else 1) else if neg then 0 else 2 ^ w - 1 := by
  have hp : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
  have hc : ((2 ^ (w - 1) : Nat) : Int) = 2 ^ (w - 1) := by simp
  have hc' : ((2 ^ w : Nat) : Int) = 2 ^ w := by simp
  have e : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; lia
  cases signed <;> cases neg <;> simp only [Bool.cond_true, Bool.cond_false, Bool.false_eq_true, ite_true,
    ite_false] <;> lia

theorem toIntPat_eq (w : Nat) (neg : Bool) (t : UInt64) (h1 : 1 ≤ w) (h2 : w ≤ 64)
    (ht : t.toNat < 2 ^ w) :
    toIntPat w neg t = (BitVec.ofInt w (if neg then -(t.toNat : Int) else t.toNat)).toNat.toUInt64 := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h2
  apply UInt64.toNat_inj.1
  rw [toNat_toUInt64_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hw)]
  unfold toIntPat
  cases neg
  · simp only [Bool.false_eq_true, ite_false, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt ht).symm
  · simp only [ite_true, BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.toNat_neg,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ht]
    rw [UInt64.toNat_and, maskU_toNat w h1 h2, Nat.and_two_pow_sub_one_eq_mod, UInt64.toNat_sub]
    simp only [UInt64.toNat_zero, Nat.add_zero]
    have e : 2 ^ w * 2 ^ (64 - w) = 2 ^ 64 := by rw [← Nat.pow_add]; congr 1; lia
    by_cases h0 : t.toNat = 0
    · simp [h0]
    · rw [Nat.mod_eq_of_lt (show 2 ^ 64 - t.toNat < 2 ^ 64 by lia)]
      have := Nat.one_le_two_pow (n := 64 - w)
      have e2 : 2 ^ 64 - t.toNat = 2 ^ w * (2 ^ (64 - w) - 1) + (2 ^ w - t.toNat) := by
        rw [Nat.mul_sub, e, Nat.mul_one]; lia
      rw [e2, Nat.mul_add_mod]

section
variable {f : Format}

/-- A finite operand that `unflushedU` accepts, or with zero fraction, is not flushed. -/
private theorem keep_of_unflushed_or (P : Policy) (hf : Good f) (a : Bits f)
    (h : (unflushedU P f (bexpU (Consts.of f) a.toNat.toUInt64) ||
      fracU (Consts.of f) a.toNat.toUInt64 == 0) = true) :
    P.flushInput f = none ∨ a.isSubnormal = false := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · exact keep_of_unflushed P hf a h
  · right
    have h0 : a.frac = 0 := by rw [beq_zero, fracU_toNat hf] at h; simpa using h
    simp only [Bits.isSubnormal, Value.isSubnormal]
    simp only [decode_eq_decodeFields, decodeFields]; split <;> (try split) <;> simp_all [Value.cls] <;> split <;> simp

private theorem roundDiv_snd' (rm : RoundingMode) (neg : Bool) (N D : Nat) :
    (roundDiv rm neg N D).2 = (N % D != 0) := by
  unfold roundDiv; cases rm <;> rfl

/-- **Float to integer under any policy**: `toIntUP` is `Ref.toInt P`, as
the zero-extended bit pattern. -/
theorem toIntUP_eq (P : Policy) (hf : Good f) (rm : RoundingMode) (signed : Bool) (w : Nat)
    (a : Bits f) :
    toIntUP P f (Consts.of f) rm signed w a.toNat.toUInt64 =
      ((Ref.toInt P f rm signed w a).1.toNat.toUInt64, (Ref.toInt P f rm signed w a).2) := by
  unfold toIntUP
  by_cases hg : toIntGuard P f (Consts.of f) rm signed w a.toNat.toUInt64 = true
  · rw [ite_eq_left hg]
    simp only [toIntGuard, Bool.and_eq_true, decide_eq_true_eq] at hg
    obtain ⟨⟨⟨⟨hw1, hw2⟩, hbe⟩, hk⟩, hr⟩ := hg
    rw [maxBE_eq hf] at hbe
    have hm : a.bexp ≠ f.maxBExp := by simpa using hbe
    have hd := decode_finite hm
    unfold Ref.toInt
    rw [unpack1_keep P _ a (keep_of_unflushed_or P hf a hk)]
    unfold toIntRoundI? roundIntI isIntI toIntFinW
    unfold toIntInRange at hr
    simp only [hd]
    simp only at hr
    have hsigN := sigU_toNat hf a a.sign
    have hq := qexpU_eq hf a a.sign
    have hsl := sigU_lt hf a
    rw [signU_eq hf, hq]
    rw [signU_eq hf, hq] at hr
    rw [← hsigN]
    generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) = s at hsl hr ⊢
    generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = q at hr ⊢
    generalize a.sign = neg at hr ⊢
    simp only [Value.sign]
    have hp : 0 < 2 ^ (w - 1) := Nat.two_pow_pos _
    split
    · rename_i hs0
      have hs : s.toNat = 0 := by rw [beq_zero] at hs0; simpa using hs0
      rw [hs, scale_eq]
      simp only [Nat.zero_mul, Nat.one_mul, Nat.zero_mod]
      have hr : (roundDiv rm neg 0 (2 ^ (-q).toNat)).1 = 0 := by
        unfold roundDiv; have := Nat.two_pow_pos (-q).toNat
        cases rm <;> simp <;> lia
      rw [hr]
      have hin := (toInt_range_iff signed w neg 0 hw1).2 (Nat.zero_le _)
      rw [ite_eq_left hin]
      simp
    · rename_i hs0
      have hs : 0 < s.toNat := by
        rw [beq_zero] at hs0; have : s.toNat ≠ 0 := by simpa using hs0
        lia
      simp only [hs0, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hr
      obtain ⟨hL, hin⟩ := hr
      have h53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
      rw [toNat_log2U] at hL
      have hL2 := @Nat.lt_log2_self s.toNat
      have hR := shiftRoundInt_spec rm neg s (-q) hs (by lia) (by
        intro h
        have e : (- -q).toNat = q.toNat := by lia
        rw [e]
        have := Nat.mul_lt_mul_of_pos_right hL2 (Nat.two_pow_pos q.toNat)
        rw [← Nat.pow_add] at this
        have : 2 ^ (Nat.log2 s.toNat + 1 + q.toNat) ≤ 2 ^ 64 :=
          Nat.pow_le_pow_right (by decide) (by lia)
        lia)
      rw [Int.neg_neg] at hR
      generalize shiftRoundInt rm neg s (-q) = r at hR hin ⊢
      generalize hND : scale s.toNat 1 q = ND at hR ⊢
      obtain ⟨N, D⟩ := ND
      simp only at hR ⊢
      have hx : (!(N % D == 0)) = r.2 := by
        have := congrArg Prod.snd hR; simp only at this; rw [← this, roundDiv_snd']; rfl
      simp only [hx]
      rw [UInt64.le_iff_toNat_le, toIntLim_toNat signed w neg hw1 hw2] at hin
      have hR1 : (roundDiv rm neg N D).1 = r.1.toNat := by rw [hR]
      simp only [hR1]
      rw [ite_eq_left ((toInt_range_iff signed w neg _ hw1).2 hin)]
      have hlt : r.1.toNat < 2 ^ w := by
        have e : 2 ^ w = 2 * 2 ^ (w - 1) := by rw [← Nat.pow_succ']; congr 1; lia
        cases signed <;> cases neg <;> simp at hin <;> lia
      rw [toIntPat_eq w neg r.1 hw1 hw2 hlt]
  · rw [ite_eq_right hg]
    simp only [toU_toNat hf, ofNat_toNat_bits]

end

end Fast
end IEEEFloat
