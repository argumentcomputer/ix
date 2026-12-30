/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Basic
import IxFP.Word.IEEEFast.Classes

open IEEEFloat

/-!
# NaN operands and the default NaN in `UInt64`

`nan2U` / `nan1U` / `nan3U` compute `NaN.propagate` (the first NaN operand,
quieted; invalid iff some operand is signalling) on `UInt64` encodings, and
`defNaNU` is the x86 default NaN.  The NaN tests and quieting themselves
(`isNaNU`, `isSNaNU`, `quietU`) are the core's (`IEEEFloat.Fast.Classes`).
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

/-- The default NaN. -/
@[inline] def defNaNU (C : Consts) : UInt64 := C.signBit + C.infBits + qbitU C

@[inline] def nan1U (C : Consts) (ua : UInt64) : UInt64 × Flags :=
  (quietU C ua, { invalid := isSNaNU C ua })
@[inline] def nan2U (C : Consts) (ua ub : UInt64) : UInt64 × Flags :=
  (if isNaNU C ua then quietU C ua else quietU C ub, { invalid := isSNaNU C ua || isSNaNU C ub })
@[inline] def nan3U (C : Consts) (ua ub uc : UInt64) : UInt64 × Flags :=
  (if isNaNU C ua then quietU C ua else if isNaNU C ub then quietU C ub else quietU C uc,
    { invalid := isSNaNU C ua || isSNaNU C ub || isSNaNU C uc })

section
variable {f : Format}

theorem quietU_eq (hf : Good f) (a : Bits f) :
    BitVec.ofNat f.width (quietU (Consts.of f) a.toNat.toUInt64).toNat = NaN.quiet a := by
  unfold quietU NaN.quiet Bits.quiet Bits.quietMask
  apply BitVec.eq_of_toNat_eq
  have hq : Value.quietBit f < 2 ^ f.width := by
    unfold Value.quietBit Format.width
    exact Nat.pow_lt_pow_right (by decide) (by lia)
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq,
    UInt64.toNat_or, toU_toNat hf, qbitU_toNat hf]
  exact Nat.mod_eq_of_lt (Nat.or_lt_two_pow a.isLt hq)

theorem defNaNU_eq (hf : Good f) :
    BitVec.ofNat f.width (defNaNU (Consts.of f)).toNat = NaN.default f := by
  unfold defNaNU NaN.default
  simp only [IEEEFloat.encode_eq_encodeFields, IEEEFloat.encodeFields, ofFields_eq]
  have hq := qbitU_toNat hf (f := f)
  have hi := infBits_lt (f := f)
  have h2 := hf.two_pow_e_fb
  have hql : Value.quietBit f < 2 ^ f.fracBits := by
    unfold Value.quietBit; exact Nat.pow_lt_pow_right (by decide) (by have := hf.p3; unfold Format.fracBits; lia)
  congr 1
  rw [add_toNat_of_lt, add_toNat_of_lt, signBit_toNat hf, infBits_toNat hf, hq]
  · simp [Format.maxBExp]
  · rw [signBit_toNat hf, infBits_toNat hf]; lia
  · rw [add_toNat_of_lt, signBit_toNat hf, infBits_toNat hf, hq]
    · have : (2 ^ f.e - 1) * 2 ^ f.fracBits + Value.quietBit f < 2 ^ (f.e + f.fracBits) := by
        rw [Nat.pow_add, Nat.sub_mul, Nat.one_mul]
        have : 2 ^ f.fracBits ≤ 2 ^ f.e * 2 ^ f.fracBits :=
          Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
        lia
      lia
    · rw [signBit_toNat hf, infBits_toNat hf]; lia

theorem invalid_eq (hf : Good f) :
    (BitVec.ofNat f.width (defNaNU (Consts.of f)).toNat, ({ invalid := true } : Flags)) = NaN.invalid f := by
  rw [defNaNU_eq hf]; rfl

theorem propagate1_some (hf : Good f) (a : Bits f) (h : a.isNaN = true) :
    NaN.propagate [a] = some ((BitVec.ofNat f.width (nan1U (Consts.of f) a.toNat.toUInt64).1.toNat,
      (nan1U (Consts.of f) a.toNat.toUInt64).2)) := by
  simp [NaN.propagate, List.find?, h, nan1U, quietU_eq hf, isSNaNU_eq hf]

theorem propagate2_some (hf : Good f) (a b : Bits f) (h : (a.isNaN || b.isNaN) = true) :
    NaN.propagate [a, b] = some ((BitVec.ofNat f.width (nan2U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (nan2U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64).2)) := by
  unfold nan2U
  rw [isNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf]
  cases ha : a.isNaN
  · have hb : b.isNaN = true := by simpa [ha] using h
    simp [NaN.propagate, List.find?, ha, hb, quietU_eq hf]
  · simp [NaN.propagate, List.find?, ha, quietU_eq hf]

theorem propagate3_some (hf : Good f) (a b c : Bits f)
    (h : (a.isNaN || b.isNaN || c.isNaN) = true) :
    NaN.propagate [a, b, c] = some ((BitVec.ofNat f.width
      (nan3U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 c.toNat.toUInt64).1.toNat,
      (nan3U (Consts.of f) a.toNat.toUInt64 b.toNat.toUInt64 c.toNat.toUInt64).2)) := by
  unfold nan3U
  rw [isNaNU_eq hf, isNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf, isSNaNU_eq hf]
  cases ha : a.isNaN
  · cases hb : b.isNaN
    · have hc : c.isNaN = true := by simpa [ha, hb] using h
      simp [NaN.propagate, List.find?, ha, hb, hc, quietU_eq hf, Bool.or_assoc]
    · simp [NaN.propagate, List.find?, ha, hb, quietU_eq hf, Bool.or_assoc]
  · simp [NaN.propagate, List.find?, ha, quietU_eq hf, Bool.or_assoc]

end

end Fast
end X86Float
