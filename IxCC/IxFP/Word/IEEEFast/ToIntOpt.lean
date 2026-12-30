/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.ToInt
import IxFP.Spec.IEEE.C.Permitted

/-!
# Fast ordinary-C float to integer, in `UInt64`

`toIntOptU C signed w ua` is the ordinary-C conversion `Spec.toInt?`
(truncation; `none` for a NaN, an infinity or a value whose integral part is
out of the range of a `w`-bit integer, signed or not) on an encoding in
`UInt64`, returning the `w`-bit two's-complement pattern zero-extended to
`UInt64`.  It is the range test and the kernel of `toIntUP` in round toward
zero (`toIntInRange`, `toIntFinW`), with no fallback: `toIntInRange_false`
shows that a finite operand outside that test is out of range.
`toIntOptU_eq` proves it equal to the specification for every format with
`Fast.Good f` and every width `1 ≤ w ≤ 64`.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Float to a `w`-bit integer (`signed` or not), truncating, on encodings in
`UInt64`: `none` for NaNs, infinities and out-of-range values, otherwise the
`w`-bit pattern of the integer, zero-extended (`toIntOptU_eq`). -/
@[inline] def toIntOptU (C : Consts) (signed : Bool) (w : Nat) (ua : UInt64) : Option UInt64 :=
  if bexpU C ua != C.maxBE && toIntInRange C .towardZero signed w ua then
    some (toIntFinW C .towardZero w ua).1
  else none

section
variable {f : Format}

/-- A finite operand that fails the range test `toIntInRange` rounds to an
integer outside the range of a `w`-bit integer. -/
theorem toIntInRange_false (hf : Good f) (rm : RoundingMode) (signed : Bool) (w : Nat)
    (h1 : 1 ≤ w) (h2 : w ≤ 64) (a : Bits f) (hm : a.bexp ≠ f.maxBExp)
    (hr : toIntInRange (Consts.of f) rm signed w a.toNat.toUInt64 = false) :
    toIntRoundI? f rm (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a = none := by
  have hd := decode_finite hm
  unfold toIntRoundI? roundIntI
  unfold toIntInRange at hr
  simp only [hd]
  simp only at hr
  have hsigN := sigU_toNat hf a a.sign
  have hq := qexpU_eq hf a a.sign
  have hsl := sigU_lt hf a
  rw [signU_eq hf, hq] at hr
  rw [← hsigN]
  generalize sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
    (fracU (Consts.of f) a.toNat.toUInt64) = s at hsl hr ⊢
  generalize (Value.finite a.sign a.bexp a.frac : Value f).qexp = q at hr ⊢
  generalize a.sign = neg at hr ⊢
  simp only [Value.sign]
  have hs : 0 < s.toNat := by
    have : (s == 0) = false := by
      cases h : (s == 0)
      · rfl
      · rw [h, Bool.true_or] at hr; cases hr
    rw [beq_zero] at this; have : s.toNat ≠ 0 := by simpa using this
    lia
  have hs0 : (s == 0) = false := by rw [beq_zero]; simp; lia
  simp only [hs0, Bool.false_or] at hr
  have h53 : 2 ^ f.p ≤ 2 ^ 53 := Nat.pow_le_pow_right (by decide) hf.p53
  have hL2 := @Nat.lt_log2_self s.toNat
  -- the rounded magnitude `n` exceeds the bound
  suffices hn : (if signed then 2 ^ (w - 1) - (if neg then 0 else 1) else if neg then 0 else 2 ^ w - 1)
      < (roundDiv rm neg (scale s.toNat 1 q).1 (scale s.toNat 1 q).2).1 by
    exact ite_eq_right (fun hin => Nat.lt_irrefl _
      (Nat.lt_of_lt_of_le hn ((toInt_range_iff signed w neg _ h1).1 hin)))
  have hlim := toIntLim_toNat signed w neg h1 h2
  have hlim64 := (toIntLim signed w neg).toNat_lt
  by_cases hL : ((log2U s).toNat : Int) + q < 64
  · simp only [hL, decide_true, Bool.true_and, decide_eq_false_iff_not, UInt64.not_le] at hr
    rw [toNat_log2U] at hL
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
    rw [hR, ← hlim]
    exact UInt64.lt_iff_toNat_lt.1 hr
  · rw [toNat_log2U] at hL
    have hlog : Nat.log2 s.toNat < 53 := by
      have := (Nat.log2_lt (by lia)).2 (Nat.lt_of_lt_of_le hsl h53); exact this
    have hq0 : 0 ≤ q := by lia
    rw [scale_eq]
    have hpow : 2 ^ 64 ≤ s.toNat * 2 ^ q.toNat := by
      have := Nat.log2_self_le (n := s.toNat) (by lia)
      have := Nat.mul_le_mul_right (2 ^ q.toNat) this
      rw [← Nat.pow_add] at this
      have : 2 ^ 64 ≤ 2 ^ (Nat.log2 s.toNat + q.toNat) := Nat.pow_le_pow_right (by decide) (by lia)
      lia
    have : (-q).toNat = 0 := by lia
    rw [this, Nat.pow_zero, Nat.one_mul, roundDiv_one]
    lia

/-- **The ordinary-C conversion** (`Spec.toInt?`, truncation, `none` out of
range) is `toIntOptU`, as the zero-extended `w`-bit pattern. -/
theorem toIntOptU_eq (hf : Good f) (signed : Bool) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64)
    (a : Bits f) :
    toIntOptU (Consts.of f) signed w a.toNat.toUInt64 =
      (Spec.toInt? f (bif signed then -(2 ^ (w - 1) : Int) else 0)
        (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a).map
        (fun t => (BitVec.ofInt w t).toNat.toUInt64) := by
  rw [← Spec.toIntRound?_towardZero, ← toIntRoundI?_eq]
  unfold toIntOptU
  by_cases hm : a.bexp = f.maxBExp
  · have : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = false := by
      rw [maxBE_eq hf]; simp [hm]
    rw [this, Bool.false_and, ite_eq_right (by simp)]
    unfold toIntRoundI?; simp only [decode_eq_decodeFields, decodeFields]; simp only [hm, ite_true]
    by_cases h0 : a.frac = 0 <;> simp [h0]
  have hne : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = true := by
    rw [maxBE_eq hf]; simp [hm]
  rw [hne, Bool.true_and]
  cases hr : toIntInRange (Consts.of f) .towardZero signed w a.toNat.toUInt64
  · rw [toIntInRange_false hf .towardZero signed w h1 h2 a hm hr]; rfl
  · -- the guard of `toIntUP` holds at the reference policy, so it is the kernel
    have hg : toIntGuard C.refPolicy f (Consts.of f) .towardZero signed w a.toNat.toUInt64 = true := by
      unfold toIntGuard unflushedU
      simp [hne, hr, h1, h2, C.refPolicy]
    have hu := toIntUP_eq C.refPolicy hf .towardZero signed w a
    unfold toIntUP at hu
    rw [ite_eq_left hg] at hu
    unfold Ref.toInt at hu
    rw [unpack1_keep C.refPolicy _ a (Or.inl rfl)] at hu
    revert hu
    cases toIntRoundI? f .towardZero (bif signed then -(2 ^ (w - 1) : Int) else 0)
      (bif signed then 2 ^ (w - 1) - 1 else 2 ^ w - 1) a with
    | none =>
      intro hu
      have := congrArg (fun p => p.2.invalid) hu
      simp only [C.refPolicy] at this
      unfold toIntFinW at this
      dsimp only at this
      split at this <;> simp at this
    | some t =>
      intro hu
      have := congrArg Prod.fst hu
      simp only at this
      simp only [Option.map_some, this, ite_true]

/-! ## The four C integer types -/

/-- `toInt?` into `Int32`, `Int64`, `UInt32`, `UInt64` (C 6.3.1.4). -/
@[inline] def toInt32OptU (C : Consts) (ua : UInt64) : Option Int32 :=
  (toIntOptU C true 32 ua).map (fun u => u.toUInt32.toInt32)
@[inline] def toInt64OptU (C : Consts) (ua : UInt64) : Option Int64 :=
  (toIntOptU C true 64 ua).map (fun u => u.toInt64)
@[inline] def toUInt32OptU (C : Consts) (ua : UInt64) : Option UInt32 :=
  (toIntOptU C false 32 ua).map (fun u => u.toUInt32)
@[inline] def toUInt64OptU (C : Consts) (ua : UInt64) : Option UInt64 :=
  toIntOptU C false 64 ua

theorem toInt?_range {lo hi t : Int} {a : Bits f} (h : Spec.toInt? f lo hi a = some t) :
    lo ≤ t ∧ t ≤ hi := by
  unfold Spec.toInt? at h
  split at h
  · dsimp only at h; split at h
    · rename_i hc; cases h; exact hc
    · cases h
  · cases h

theorem pat_int32 (t : Int) : (BitVec.ofInt 32 t).toNat.toUInt64.toUInt32.toInt32 = Int32.ofInt t := by
  apply Int32.toBitVec_inj.1
  simp [Int32.toBitVec_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]
  exact Int.emod_lt_of_pos _ (by decide)
theorem pat_int64 (t : Int) : (BitVec.ofInt 64 t).toNat.toUInt64.toInt64 = Int64.ofInt t := by
  apply Int64.toBitVec_inj.1
  simp [Int64.toBitVec_ofInt]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ofInt]
  exact Int.emod_lt_of_pos _ (by decide)
theorem pat_uint32 (t : Int) (h : 0 ≤ t) :
    (BitVec.ofInt 32 t).toNat.toUInt64.toUInt32 = UInt32.ofNat t.toNat := by
  apply UInt32.toBitVec_inj.1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  apply BitVec.eq_of_toNat_eq
  simp
theorem pat_uint64 (t : Int) (h : 0 ≤ t) :
    (BitVec.ofInt 64 t).toNat.toUInt64 = UInt64.ofNat t.toNat := by
  apply UInt64.toBitVec_inj.1
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  apply BitVec.eq_of_toNat_eq
  simp

theorem toInt32OptU_eq (hf : Good f) (a : Bits f) :
    toInt32OptU (Consts.of f) a.toNat.toUInt64 = (Spec.toInt? f (-(2 ^ 31)) (2 ^ 31 - 1) a).map Int32.ofInt := by
  unfold toInt32OptU
  rw [toIntOptU_eq hf true 32 (by decide) (by decide), Option.map_map]
  congr 1; funext t; exact pat_int32 t
theorem toInt64OptU_eq (hf : Good f) (a : Bits f) :
    toInt64OptU (Consts.of f) a.toNat.toUInt64 = (Spec.toInt? f (-(2 ^ 63)) (2 ^ 63 - 1) a).map Int64.ofInt := by
  unfold toInt64OptU
  rw [toIntOptU_eq hf true 64 (by decide) (by decide), Option.map_map]
  congr 1; funext t; exact pat_int64 t
theorem toUInt32OptU_eq (hf : Good f) (a : Bits f) :
    toUInt32OptU (Consts.of f) a.toNat.toUInt64 =
      (Spec.toInt? f 0 (2 ^ 32 - 1) a).map (fun t => UInt32.ofNat t.toNat) := by
  unfold toUInt32OptU
  rw [toIntOptU_eq hf false 32 (by decide) (by decide), Option.map_map]
  simp only [Bool.cond_false]
  cases h : Spec.toInt? f 0 (2 ^ 32 - 1) a with
  | none => rfl
  | some t => exact congrArg some (pat_uint32 t (toInt?_range h).1)
theorem toUInt64OptU_eq (hf : Good f) (a : Bits f) :
    toUInt64OptU (Consts.of f) a.toNat.toUInt64 =
      (Spec.toInt? f 0 (2 ^ 64 - 1) a).map (fun t => UInt64.ofNat t.toNat) := by
  unfold toUInt64OptU
  rw [toIntOptU_eq hf false 64 (by decide) (by decide)]
  simp only [Bool.cond_false]
  cases h : Spec.toInt? f 0 (2 ^ 64 - 1) a with
  | none => rfl
  | some t => exact congrArg some (pat_uint64 t (toInt?_range h).1)

/-! ## The C11 Annex F unsigned conversion

C11 F.4: a conversion to an unsigned integer type whose integral part is out
of range (or of a NaN or an infinity) raises invalid with an unspecified
value; otherwise the result is the integral part, and this library raises
inexact for a non-integral operand.  The library's unspecified value is all
ones (`2^w - 1`).  `toUIntAnnexFU` is the range test and the kernel of
`toIntOptU` with those flags, with no fallback. -/

/-- The kernel of `toUIntAnnexFU`: the finite in-range operand `ua`
truncated (`toIntFinW`), as a `w`-bit vector, with precision when inexact. -/
@[inline] def toUIntAnnexFFinU (C : Consts) (w : Nat) (ua : UInt64) : BitVec w × Flags :=
  let r := toIntFinW C .towardZero w ua
  (BitVec.ofNat w r.1.toNat, r.2)

/-- C11 Annex F float to a `w`-bit unsigned integer, truncating, on
encodings in `UInt64` (`1 ≤ w ≤ 64`): all ones with invalid for NaNs,
infinities and values whose integral part is out of `[0, 2^w - 1]`, the
integral part otherwise (`toUIntAnnexFU_eq`). -/
def toUIntAnnexFU (C : Consts) (w : Nat) (ua : UInt64) : BitVec w × Flags :=
  if bexpU C ua != C.maxBE && toIntInRange C .towardZero false w ua then toUIntAnnexFFinU C w ua
  else (BitVec.allOnes w, { invalid := true })

theorem ofNat_ofInt_toNat (w : Nat) (h2 : w ≤ 64) (t : Int) (h : 0 ≤ t) :
    BitVec.ofNat w (BitVec.ofInt w t).toNat.toUInt64.toNat = BitVec.ofNat w t.toNat := by
  have hw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) h2
  rw [toNat_toUInt64_of_lt (Nat.lt_of_lt_of_le (BitVec.isLt _) hw)]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  apply BitVec.eq_of_toNat_eq
  simp

/-- **The Annex F unsigned conversion** is `toUIntAnnexFU`: on the range of
`Spec.toInt?`, the truncated value with precision when it differs from the
operand; elsewhere all ones with invalid. -/
theorem toUIntAnnexFU_eq (hf : Good f) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (a : Bits f) :
    toUIntAnnexFU (Consts.of f) w a.toNat.toUInt64 =
      match Spec.toInt? f 0 (2 ^ w - 1) a with
      | none => (BitVec.allOnes w, { invalid := true })
      | some t => (BitVec.ofNat w t.toNat, { precision := ((t : Rat) != (decode a).rat) }) := by
  unfold toUIntAnnexFU
  by_cases hm : a.bexp = f.maxBExp
  · have : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = false := by
      rw [maxBE_eq hf]; simp [hm]
    rw [this, Bool.false_and, ite_eq_right (by simp)]
    have hn : Spec.toInt? f 0 (2 ^ w - 1) a = none := by
      rw [← Spec.toIntRound?_towardZero, ← toIntRoundI?_eq]
      unfold toIntRoundI?; simp only [decode_eq_decodeFields, decodeFields]; simp only [hm, ite_true]
      by_cases h0 : a.frac = 0 <;> simp [h0]
    rw [hn]
  have hne : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = true := by
    rw [maxBE_eq hf]; simp [hm]
  rw [hne, Bool.true_and]
  cases hr : toIntInRange (Consts.of f) .towardZero false w a.toNat.toUInt64
  · have hn := toIntInRange_false hf .towardZero false w h1 h2 a hm hr
    simp only [Bool.cond_false] at hn
    rw [toIntRoundI?_eq, Spec.toIntRound?_towardZero] at hn
    rw [hn]; rfl
  · -- the guard of `toIntUP` holds at the reference policy, so it is the kernel
    have hg : toIntGuard C.refPolicy f (Consts.of f) .towardZero false w a.toNat.toUInt64 = true := by
      unfold toIntGuard unflushedU
      simp [hne, hr, h1, h2, C.refPolicy]
    have hu := toIntUP_eq C.refPolicy hf .towardZero false w a
    unfold toIntUP at hu
    rw [ite_eq_left hg, Ref.toInt_eq_spec] at hu
    unfold Spec.toInt at hu
    rw [unpack1_keep C.refPolicy _ a (Or.inl rfl)] at hu
    simp only [Bool.cond_false, Spec.toIntRound?_towardZero] at hu
    rw [ite_eq_left rfl]
    unfold toUIntAnnexFFinU
    revert hu
    cases h : Spec.toInt? f 0 (2 ^ w - 1) a with
    | none =>
      intro hu
      have := congrArg (fun p => p.2.invalid) hu
      simp only [C.refPolicy] at this
      unfold toIntFinW at this
      dsimp only at this
      split at this <;> simp at this
    | some t =>
      intro hu
      simp only [hu]
      rw [ofNat_ofInt_toNat w h2 t (toInt?_range h).1]

end

end Fast
end IEEEFloat
