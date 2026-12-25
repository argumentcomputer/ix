/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Basic
import IxFP.Word.IEEEFast.U128
import IxFP.Word.IEEEFast.Core
import IxFP.Word.IEEEFast.Round
import IxFP.Spec.X86.Ref.Correct
import IxFP.Word.IEEEFast.Log2
import IxFP.Spec.X86.Policy
import IxFP.Word.IEEEFast.Mul

open IEEEFloat

/-!
# Fast multiplication

The kernel is the core's policy-generic `IEEEFloat.Fast.mulFinW`
(`IEEEFloat/Fast/Mul.lean`, which explains the 128-bit product and its
compression) at the x86 rounding choices: tininess after rounding, no
exact-tiny underflow, no output flushing, and the denormal flag.  The x86
specification `mulFin_spec` is the core one at `x86Policy`, whose reference
rounding `Ref.roundBitsP x86Policy` is `Ref.roundBits` by definition.
Everything else goes to `Ref.mul`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- The product of finite nonzero operands: the core kernel at the x86
rounding choices, with the denormal flag. -/
@[inline] def mulFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.mulFinW C .afterRounding false none true rm ua ub

/-- Multiplication on `UInt64` images of encodings. -/
def mulU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    mulFin C rm ua ub
  else
    let r := Ref.mul x86Policy f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

section
variable {f : Format}

theorem sig_pos {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) : 0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  simp only [Value.sig]; split <;> lia

/-- The fast product, for finite nonzero operands, as `Ref` computes it. -/
theorem mulFin_spec (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (mulFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) =
    ((Ref.roundBits f rm (a.sign != b.sign)
        ((Value.finite a.sign a.bexp a.frac : Value f).sig * (Value.finite b.sign b.bexp b.frac : Value f).sig) 1
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp + (Value.finite b.sign b.bexp b.frac : Value f).qexp)).1,
     (Ref.roundBits f rm (a.sign != b.sign)
        ((Value.finite a.sign a.bexp a.frac : Value f).sig * (Value.finite b.sign b.bexp b.frac : Value f).sig) 1
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp + (Value.finite b.sign b.bexp b.frac : Value f).qexp)).2 |||
      { denormal := (a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0) }) := by
  exact IEEEFloat.Fast.mulFinW_spec x86Policy true hf rm a b hza hzb

theorem mulU_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (mulU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (mulU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.mul x86Policy f rm a b := by
  unfold mulU
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hda, -, hnza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hnzb⟩ := finNZ_spec hf b h.2
    have hx0 := sig_pos (f := f) (s := a.sign) hnza
    have hy0 := sig_pos (f := f) (s := b.sign) hnzb
    rw [mulFin_spec hf rm a b hnza hnzb]
    rw [SSE.ref_mul_eq_cases]
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, Nat.mul_ne_zero (Nat.ne_of_gt hx0) (Nat.ne_of_gt hy0), ite_false,
      denormalFlag_two, isSubnormal_of_finite hda, isSubnormal_of_finite hdb]
  · rw [ofNat_toU hf a, ofNat_toU hf b, fallback_eq hf]

end

end Fast
end X86Float
