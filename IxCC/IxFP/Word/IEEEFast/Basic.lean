/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.IEEEFast.Core
import IxFP.Spec.IEEE.Spec.Bijection

/-!
# Unpacking encodings in `UInt64`

Field extraction on the `UInt64` image of an encoding, and its agreement
with `decode`, `Value.sig`, `Value.qexp` and the classification functions.
-/

namespace IEEEFloat
namespace Fast

open Ref

/-- Biased exponent field. -/
@[inline] def bexpU (C : Consts) (u : UInt64) : UInt64 := (u >>> C.fbU) &&& C.maxBE
/-- Fraction field. -/
@[inline] def fracU (C : Consts) (u : UInt64) : UInt64 := u &&& C.fracMask
/-- Sign bit. -/
@[inline] def signU (C : Consts) (u : UInt64) : Bool := (u >>> C.sgnSh) != 0
/-- Integer significand of a finite value. -/
@[inline] def sigU (C : Consts) (be fr : UInt64) : UInt64 := if be = 0 then fr else fr + C.hidden
/-- Exponent of the significand's last bit, `max be 1 - bias - fb`. -/
@[inline] def qexpU (C : Consts) (be : UInt64) : Int :=
  ((if be = 0 then 1 else be.toNat : Nat) : Int) - C.biasFb
/-- Finite and nonzero. -/
@[inline] def finNZ (C : Consts) (be fr : UInt64) : Bool := be != C.maxBE && (be != 0 || fr != 0)

section
variable {f : Format}

theorem width_le (hf : Good f) : f.width ≤ 64 := by
  have := hf.e_fb; unfold Format.width; lia

theorem toNat_lt64 (hf : Good f) (a : Bits f) : a.toNat < 2 ^ 64 :=
  Nat.lt_of_lt_of_le a.isLt (Nat.pow_le_pow_right (by decide) (width_le hf))

theorem toU_toNat (hf : Good f) (a : Bits f) : a.toNat.toUInt64.toNat = a.toNat :=
  toNat_toUInt64_of_lt (toNat_lt64 hf a)

theorem ofNat_toNat_bits (a : Bits f) : BitVec.ofNat f.width a.toNat = a := by simp

theorem maxBE_toNat (hf : Good f) : (Consts.of f).maxBE.toNat = 2 ^ f.e - 1 :=
  toNat_toUInt64_of_lt (by
    have : 2 ^ f.e ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by have := hf.e11; lia)
    lia)

theorem fracMask_toNat (hf : Good f) : (Consts.of f).fracMask.toNat = 2 ^ f.fracBits - 1 :=
  toNat_toUInt64_of_lt (by have := pow_lt_pow64 (k := f.fracBits) (by have := hf.fb_le; lia); lia)

private theorem sgnSh_toNat (hf : Good f) : (Consts.of f).sgnSh.toNat = f.e + f.fracBits :=
  toNat_toUInt64_of_lt (by have := hf.e_fb; lia)

theorem bexpU_toNat (hf : Good f) (a : Bits f) :
    (bexpU (Consts.of f) a.toNat.toUInt64).toNat = a.bexp := by
  unfold bexpU Bits.bexp
  rw [UInt64.toNat_and, UInt64.toNat_shiftRight, toU_toNat hf, fbU_toNat hf, maxBE_toNat hf,
    Nat.mod_eq_of_lt (by have := hf.fb_le; lia), Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow]

theorem fracU_toNat (hf : Good f) (a : Bits f) :
    (fracU (Consts.of f) a.toNat.toUInt64).toNat = a.frac := by
  unfold fracU Bits.frac
  rw [UInt64.toNat_and, toU_toNat hf, fracMask_toNat hf, Nat.and_two_pow_sub_one_eq_mod]

theorem signU_eq (hf : Good f) (a : Bits f) : signU (Consts.of f) a.toNat.toUInt64 = a.sign := by
  unfold signU Bits.sign
  have hlt := a.isLt
  rw [Bijection.two_pow_width, ← Bijection.two_pow_sign] at hlt
  have hq : a.toNat / 2 ^ (f.e + f.fracBits) < 2 :=
    (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2 (by lia)
  rw [bne_zero, UInt64.toNat_shiftRight, toU_toNat hf, sgnSh_toNat hf,
    Nat.mod_eq_of_lt (by have := hf.e_fb; lia), Nat.shiftRight_eq_div_pow]
  generalize a.toNat / 2 ^ (f.e + f.fracBits) = q at hq
  rcases (show q = 0 ∨ q = 1 by lia) with rfl | rfl <;> rfl

theorem decode_finite {a : Bits f} (h : a.bexp ≠ f.maxBExp) :
    decode a = .finite a.sign a.bexp a.frac := by
  simp only [decode_eq_decodeFields, decodeFields]; simp [h]

theorem maxBE_eq (hf : Good f) (a : Bits f) :
    (bexpU (Consts.of f) a.toNat.toUInt64 != (Consts.of f).maxBE) = (a.bexp != f.maxBExp) := by
  rw [bne, beq_toNat, bexpU_toNat hf, maxBE_toNat hf]; rfl

/-- What the fast path's finiteness test tells. -/
theorem finNZ_spec (hf : Good f) (a : Bits f)
    (h : finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64) = true) :
    decode a = .finite a.sign a.bexp a.frac ∧ a.bexp ≠ f.maxBExp ∧ (a.bexp ≠ 0 ∨ a.frac ≠ 0) := by
  unfold finNZ at h
  rw [maxBE_eq hf, bne_zero, bne_zero, bexpU_toNat hf, fracU_toNat hf] at h
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, Bool.or_eq_true] at h
  exact ⟨decode_finite h.1, h.1, h.2⟩

theorem sigU_toNat (hf : Good f) (a : Bits f) (s : Bool) :
    (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64)).toNat
      = (Value.finite s a.bexp a.frac : Value f).sig := by
  unfold sigU Value.sig
  have hb := bexpU_toNat hf a
  have hfr := fracU_toNat hf a
  have hlt := Bits.frac_lt a
  by_cases h0 : a.bexp = 0
  · have : bexpU (Consts.of f) a.toNat.toUInt64 = 0 := UInt64.toNat_inj.1 (by rw [hb, h0]; rfl)
    simp [this, h0, hfr]
  · have : ¬ bexpU (Consts.of f) a.toNat.toUInt64 = 0 := fun h' => h0 (by rw [← hb, h']; rfl)
    simp only [this, h0, ite_false]
    rw [add_toNat_of_lt, hfr, hidden_toNat hf, Nat.add_comm]
    rw [hfr, hidden_toNat hf]
    have := pow_lt_pow64 (k := f.fracBits + 1) (by have := hf.fb_le; lia)
    rw [Nat.pow_succ] at this; lia

theorem sigU_lt (hf : Good f) (a : Bits f) :
    (sigU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64) (fracU (Consts.of f) a.toNat.toUInt64)).toNat
      < 2 ^ f.p := by
  rw [sigU_toNat hf a false]; simp only [Value.sig]
  have := Bits.frac_lt a
  have : 2 ^ f.p = 2 * 2 ^ f.fracBits := by rw [hf.p_eq, Nat.pow_succ]; lia
  split <;> lia

theorem qexpU_eq (hf : Good f) (a : Bits f) (s : Bool) :
    qexpU (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      = (Value.finite s a.bexp a.frac : Value f).qexp := by
  unfold qexpU Value.qexp
  have hb := bexpU_toNat hf a
  simp only [Consts.of_biasFb]
  by_cases h0 : a.bexp = 0
  · have : bexpU (Consts.of f) a.toNat.toUInt64 = 0 := UInt64.toNat_inj.1 (by rw [hb, h0]; rfl)
    simp [this, h0]; lia
  · have : ¬ bexpU (Consts.of f) a.toNat.toUInt64 = 0 := fun h' => h0 (by rw [← hb, h']; rfl)
    simp only [this, ite_false, hb]; lia

theorem isNaN_of_finite {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    a.isNaN = false := by
  simp [Bits.isNaN, h, Value.isNaN]

theorem isSubnormal_of_finite {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    a.isSubnormal = (be == 0 && m != 0) := by
  simp only [Bits.isSubnormal, h, Value.isSubnormal, Value.cls]
  cases be <;> cases m <;> simp <;> decide

theorem isZero_of_finite {a : Bits f} {s : Bool} {be m : Nat} (h : decode a = .finite s be m) :
    (decode a).isZero = (be == 0 && m == 0) := by
  simp only [h, Value.isZero, Value.cls]
  cases be <;> cases m <;> simp <;> decide

theorem sig_pos_of_nz (s : Bool) (be m : Nat) (h : be ≠ 0 ∨ m ≠ 0) :
    0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  simp only [Value.sig]; split <;> lia

/-- The subnormal test in `UInt64`, given finite nonzero. -/
theorem subn_eq (hf : Good f) (a : Bits f) (hnz : a.bexp ≠ 0 ∨ a.frac ≠ 0) :
    (bexpU (Consts.of f) a.toNat.toUInt64 == 0) = (a.bexp == 0 && a.frac != 0) := by
  rw [beq_zero, bexpU_toNat hf]
  by_cases h : a.bexp = 0
  · have : a.frac ≠ 0 := by lia
    simp [h, this]
  · simp [h]

end

end Fast
end IEEEFloat
