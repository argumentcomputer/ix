/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Basic
import IxFP.Spec.X86.Policy
import IxFP.Word.IEEEFast.Div

open IEEEFloat

/-!
# Fast division

The kernel is the core's policy-generic `IEEEFloat.Fast.divFinW`
(`IEEEFloat/Fast/Div.lean`, which explains the long division and its
sticky bit) at the x86 rounding choices: tininess after rounding, no
exact-tiny underflow, no output flushing, and the denormal flag.  The x86
specification `divFin_spec` is the core one at `x86Policy`, whose reference
rounding `Ref.roundBitsP x86Policy` is `Ref.roundBits` by definition.
Everything else falls back to `Ref.div`.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- Division on `UInt64` encodings: the core kernel at the x86 rounding
choices, with the denormal flag. -/
@[inline] def divFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.divFinW C .afterRounding false none true rm ua ub

def divU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    divFin C rm ua ub
  else
    let r := Ref.div x86Policy f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

theorem sig_pos {f : Format} {s : Bool} {be m : Nat} (h : be ≠ 0 ∨ m ≠ 0) :
    0 < (Value.finite s be m : Value f).sig := by
  have := Nat.two_pow_pos f.fracBits
  simp only [Value.sig]; split <;> lia

/-- The fast quotient, for finite nonzero operands, as `Ref` computes it. -/
theorem divFin_spec {f : Format} (hf : Good f) (rm : RoundingMode) (a b : Bits f)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (divFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) =
    ((Ref.roundBits f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).1,
     (Ref.roundBits f rm (a.sign != b.sign)
        (Value.finite a.sign a.bexp a.frac : Value f).sig (Value.finite b.sign b.bexp b.frac : Value f).sig
        ((Value.finite a.sign a.bexp a.frac : Value f).qexp - (Value.finite b.sign b.bexp b.frac : Value f).qexp)).2 |||
      { denormal := (a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0) }) := by
  exact IEEEFloat.Fast.divFinW_spec x86Policy true hf rm a b hza hzb

theorem divU_eq (f : Format) (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (divU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.div x86Policy f rm a b := by
  unfold divU
  by_cases h : (finNZ (Consts.of f) (bexpU (Consts.of f) a.toNat.toUInt64)
      (fracU (Consts.of f) a.toNat.toUInt64) && finNZ (Consts.of f) (bexpU (Consts.of f) b.toNat.toUInt64)
      (fracU (Consts.of f) b.toNat.toUInt64)) = true
  · simp only [h, ite_true]
    rw [Bool.and_eq_true] at h
    obtain ⟨hda, -, hnza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hnzb⟩ := finNZ_spec hf b h.2
    have hxs := sig_pos (f := f) (s := a.sign) hnza
    rw [divFin_spec hf rm a b hnza hnzb]
    rw [SSE.ref_div_eq_cases]
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, isZero_finite_false hnzb, Nat.ne_of_gt hxs, ite_false, Bool.false_eq_true,
      Spec.denormalFlag, List.any, isSubnormal_of_finite hda, isSubnormal_of_finite hdb, Bool.or_false]
  · simp only [h, Bool.false_eq_true, ite_false, toU_toNat hf, ofNat_toNat_bits]

end Fast
end X86Float
