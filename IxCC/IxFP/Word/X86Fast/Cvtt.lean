/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Special
import IxFP.Spec.IEEE.Ref.BasicCorrect
import IxFP.Word.IEEEFast.ToIntOpt

open IEEEFloat

/-!
# Fast truncating conversion to integers (`cvtt*2si`)

`cvttW` is the range test and the `UInt64` kernel of the ordinary-C
conversion `IEEEFloat.Fast.toIntOptU` (`toIntInRange`, `toIntFinW`), with the
integer indefinite value and invalid outside the range, and is proved equal
to the specification `Spec.toInt x86Policy f .towardZero true w`
(`cvttW_eq_spec`) for `1 ≤ w ≤ 64`.  Its result is the zero-extended
`w`-bit pattern, so no `Nat` is built.  `cvttRef` is an integer truncation
in exact arithmetic that tests exactness on the significand, a reference
for tests.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

/-- `cvtt*2si` to a `w`-bit integer (`1 ≤ w ≤ 64`) on an encoding in
`UInt64`: the truncated value as the zero-extended `w`-bit pattern, with
precision when inexact, or the integer indefinite value `2^(w-1)` with
invalid for a NaN, an infinity or an out-of-range value.  The range test
and the kernel are those of `toIntOptU`. -/
@[inline] def cvttW (C : Consts) (w : Nat) (ua : UInt64) : UInt64 × Flags :=
  if bexpU C ua != C.maxBE && toIntInRange C .towardZero true w ua then toIntFinW C .towardZero w ua
  else ((1 : UInt64) <<< (w - 1).toUInt64, { invalid := true })

section
variable {f : Format}

/-- Truncation to a `w`-bit integer in exact integer arithmetic, testing
exactness on the significand. -/
def cvttRef (w : Nat) (a : Bits f) : BitVec w × Flags :=
  let v := decode a
  match IEEEFloat.Ref.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => (intIndefinite w, { invalid := true })
  | some t =>
    let exact := 0 ≤ v.qexp || v.sig % 2 ^ (-v.qexp).toNat = 0
    (BitVec.ofInt w t, { precision := !exact })

theorem cvttRef_eq_spec (w : Nat) (a : Bits f) :
    cvttRef w a = Spec.toInt x86Policy f .towardZero true w a := by
  simp only [SSE.toInt_eq_toInt?]; unfold cvttRef
  rw [IEEEFloat.Ref.toInt?_eq_spec]
  cases h : Spec.toInt? f (-(2 ^ (w - 1) : Int)) (2 ^ (w - 1) - 1) a with
  | none => rfl
  | some t =>
    simp only
    have ht : t = Spec.truncate f (decode a) := by
      unfold Spec.toInt? at h
      split at h
      · simp only at h; split at h
        · cases h; rfl
        · cases h
      · cases h
    subst ht
    congr
    have := IEEEFloat.Ref.truncate_exact_iff f (decode a)
    cases hb : (0 ≤ (decode a).qexp || (decode a).sig % 2 ^ (-(decode a).qexp).toNat = 0) <;>
      rw [hb] at this <;> simp_all

theorem intIndefinite_toUInt64 (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) :
    (intIndefinite w).toNat.toUInt64 = (1 : UInt64) <<< (w - 1).toUInt64 := by
  apply UInt64.toNat_inj.1
  have hlt : 2 ^ (w - 1) < 2 ^ w := Nat.pow_lt_pow_right (by decide) (by lia)
  have h64 : 2 ^ (w - 1) < 2 ^ 64 := Nat.lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) h2)
  have hm : (w - 1) % 64 = w - 1 := Nat.mod_eq_of_lt (by lia)
  have hw : (w - 1).toUInt64.toNat = w - 1 := toNat_toUInt64_of_lt (by lia)
  simp only [intIndefinite, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, UInt64.toNat_shiftLeft,
    UInt64.toNat_one, hw, hm, Nat.one_shiftLeft]
  simp [Nat.mod_eq_of_lt h64]

/-- **`cvtt*2si`** is `cvttW`, as the zero-extended bit pattern. -/
theorem cvttW_eq_spec (hf : Good f) (w : Nat) (h1 : 1 ≤ w) (h2 : w ≤ 64) (a : Bits f) :
    cvttW (Consts.of f) w a.toNat.toUInt64 =
      ((Spec.toInt x86Policy f .towardZero true w a).1.toNat.toUInt64,
        (Spec.toInt x86Policy f .towardZero true w a).2) := by
  unfold cvttW
  by_cases hm : a.bexp = f.maxBExp
  · have : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = false := by
      rw [maxBE_eq hf]; simp [hm]
    rw [this, Bool.false_and, ite_eq_right (by simp)]
    have hn : Spec.toInt? f (-(2 ^ (w - 1))) (2 ^ (w - 1) - 1) a = none := by
      rw [← Spec.toIntRound?_towardZero, ← Ref.toIntRoundI?_eq]
      unfold Ref.toIntRoundI?; simp only [decode_eq_decodeFields, decodeFields]; simp only [hm, ite_true]
      by_cases h0 : a.frac = 0 <;> simp [h0]
    rw [SSE.toInt_eq_toInt?, hn, intIndefinite_toUInt64 w h1 h2]
  have hne : (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = true := by
    rw [maxBE_eq hf]; simp [hm]
  rw [hne, Bool.true_and]
  cases hr : toIntInRange (Consts.of f) .towardZero true w a.toNat.toUInt64
  · have hn := toIntInRange_false hf .towardZero true w h1 h2 a hm hr
    simp only [Bool.cond_true] at hn
    rw [Ref.toIntRoundI?_eq, Spec.toIntRound?_towardZero] at hn
    rw [SSE.toInt_eq_toInt?, hn, intIndefinite_toUInt64 w h1 h2]; rfl
  · -- the guard of `toIntUP` holds at `x86Policy`, so it is the kernel
    have hg : toIntGuard x86Policy f (Consts.of f) .towardZero true w a.toNat.toUInt64 = true := by
      unfold toIntGuard unflushedU
      simp [hne, hr, h1, h2, x86Policy]
    have hu := toIntUP_eq x86Policy hf .towardZero true w a
    unfold toIntUP at hu
    rw [ite_eq_left hg, Ref.toInt_eq_spec] at hu
    rw [ite_eq_left rfl, hu]

end

end Fast
end X86Float
