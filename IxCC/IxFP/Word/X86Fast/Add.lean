/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Basic
import IxFP.Word.IEEEFast.RtoArith
import IxFP.Word.IEEEFast.Round
import IxFP.Spec.X86.Ref.Correct
import IxFP.Spec.X86.Policy
import IxFP.Word.IEEEFast.Add

open IEEEFloat

/-!
# Fast addition and subtraction

The kernels are the core's policy-generic `IEEEFloat.Fast.addCoreW` and
`addFinW` (`IEEEFloat/Fast/Add.lean`, which explains the alignment with a
sticky bit) at the x86 rounding choices: tininess after rounding, no
exact-tiny underflow, no output flushing, and the denormal flag.  The x86
specifications `addCore_spec` and `addFin_spec` are the core ones at
`x86Policy`, whose reference rounding `Ref.finiteIntP x86Policy` is
`Ref.finiteInt` by definition.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- Add (or subtract) the finite nonzero operands `(s₁, be₁, fr₁)` and
`(s₂, be₂, fr₂)`, the first of larger magnitude: the core kernel at the x86
rounding choices. -/
@[inline] def addCore (C : Consts) (rm : RoundingMode) (s1 : Bool) (be1 fr1 : UInt64) (s2 : Bool)
    (be2 fr2 : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.addCoreW C .afterRounding false none rm s1 be1 fr1 s2 be2 fr2

/-- The sum of finite nonzero `ua` and `(-1)^negB · ub`: the core kernel at
the x86 rounding choices, with the denormal flag. -/
@[inline] def addFin (C : Consts) (rm : RoundingMode) (ua ub : UInt64) (negB : Bool) :
    UInt64 × Flags :=
  IEEEFloat.Fast.addFinW C .afterRounding false none true rm ua ub negB

/-- Addition on encodings in `UInt64`. -/
def addU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    addFin C rm ua ub false
  else
    let r := Ref.add x86Policy f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-- Subtraction on encodings in `UInt64`. -/
def subU (f : Format) (C : Consts) (rm : RoundingMode) (ua ub : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && finNZ C (bexpU C ub) (fracU C ub) then
    addFin C rm ua ub true
  else
    let r := Ref.sub x86Policy f rm (BitVec.ofNat _ ua.toNat) (BitVec.ofNat _ ub.toNat)
    (r.1.toNat.toUInt64, r.2)

/-! ## Correctness -/

section
variable {f : Format}

theorem addCore_spec (hf : Good f) (rm : RoundingMode) (s1 s2 : Bool) (a b : Bits f)
    (ha0 : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hb0 : b.bexp ≠ 0 ∨ b.frac ≠ 0)
    (hord : b.bexp < a.bexp ∨ (a.bexp = b.bexp ∧ b.frac ≤ a.frac)) :
    (BitVec.ofNat f.width (addCore (Consts.of f) rm s1 (bexpU (Consts.of f) a.toNat.toUInt64)
        (fracU (Consts.of f) a.toNat.toUInt64) s2 (bexpU (Consts.of f) b.toNat.toUInt64)
        (fracU (Consts.of f) b.toNat.toUInt64)).1.toNat,
      (addCore (Consts.of f) rm s1 (bexpU (Consts.of f) a.toNat.toUInt64)
        (fracU (Consts.of f) a.toNat.toUInt64) s2 (bexpU (Consts.of f) b.toNat.toUInt64)
        (fracU (Consts.of f) b.toNat.toUInt64)).2) =
    finiteInt f rm (sumExact f (.finite s1 a.bexp a.frac) (.finite s2 b.bexp b.frac)).1
      (sumExact f (.finite s1 a.bexp a.frac) (.finite s2 b.bexp b.frac)).2 (rm == .down) := by
  exact IEEEFloat.Fast.addCoreW_spec x86Policy hf rm s1 s2 a b ha0 hb0 hord

/-- The fast sum, for finite nonzero operands, as `Ref` computes it. -/
theorem addFin_spec (hf : Good f) (rm : RoundingMode) (a b : Bits f) (negB : Bool)
    (hza : a.bexp ≠ 0 ∨ a.frac ≠ 0) (hzb : b.bexp ≠ 0 ∨ b.frac ≠ 0) :
    (BitVec.ofNat f.width (addFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 negB).1.toNat,
      (addFin (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64 negB).2) =
    ((finiteInt f rm (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).1
      (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).2
      (rm == .down)).1,
     (finiteInt f rm (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).1
      (sumExact f (.finite a.sign a.bexp a.frac) (.finite (b.sign != negB) b.bexp b.frac)).2
      (rm == .down)).2 |||
      { denormal := (a.bexp == 0 && a.frac != 0) || (b.bexp == 0 && b.frac != 0) }) := by
  exact IEEEFloat.Fast.addFinW_spec x86Policy true hf rm a b negB hza hzb

theorem addU_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (addU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (addU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.add x86Policy f rm a b := by
  unfold addU
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hda, -, hza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hzb⟩ := finNZ_spec hf b h.2
    rw [SSE.ref_add_eq_cases]
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, Spec.sumZeroSign, isZero_finite_nz hza, Bool.false_and, ite_false,
      Bool.false_eq_true, denormalFlag2 hda hdb]
    have := addFin_spec hf rm a b false hza hzb
    simp only [Bool.bne_false] at this
    rw [this]
  · simp [toU_toNat hf]

theorem subU_eq (hf : Good f) (rm : RoundingMode) (a b : Bits f) :
    (BitVec.ofNat f.width (subU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).1.toNat,
      (subU f (Consts.of f) rm a.toNat.toUInt64 b.toNat.toUInt64).2) = Ref.sub x86Policy f rm a b := by
  unfold subU
  split
  · rename_i h
    simp only [Bool.and_eq_true] at h
    obtain ⟨hda, -, hza⟩ := finNZ_spec hf a h.1
    obtain ⟨hdb, -, hzb⟩ := finNZ_spec hf b h.2
    rw [SSE.ref_sub_eq_cases]
    rw [propagate2_none (isNaN_of_finite hda) (isNaN_of_finite hdb)]
    simp only [hda, hdb, Spec.sumZeroSign, isZero_finite_nz hza, Bool.false_and, ite_false,
      Bool.false_eq_true, denormalFlag2 hda hdb]
    have := addFin_spec hf rm a b true hza hzb
    simp only [Bool.bne_true] at this
    rw [this]
  · simp [toU_toNat hf]

end

end Fast
end X86Float
