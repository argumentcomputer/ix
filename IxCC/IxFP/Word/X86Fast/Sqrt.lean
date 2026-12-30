/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Basic
import IxFP.Spec.X86.Policy
import IxFP.Word.IEEEFast.Sqrt

open IEEEFloat

/-!
# Fast square root

The digit-by-digit square root (`sqrtLoop`, `sqrtPick`) and its kernel
`IEEEFloat.Fast.sqrtFinW` are in the core (`IEEEFloat/Fast/Sqrt.lean`).
The x86 `sqrtU` is the kernel with the denormal flag on the core's guard
without input flushing, the x86 reference otherwise; `sqrtU_eq` is the core
`sqrtFinW_spec` at `x86Policy`, whose
reference `Ref.sqrt x86Policy` is `Ref.sqrt` by definition.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- Fast square root on the `UInt64` image of an encoding. -/
def sqrtU (f : Format) (C : Consts) (rm : RoundingMode) (ua : UInt64) : UInt64 × Flags :=
  if finNZ C (bexpU C ua) (fracU C ua) && !signU C ua && IEEEFloat.Fast.sqrtExpOk C ua then
    IEEEFloat.Fast.sqrtFinW C true rm ua
  else
    let r := Ref.sqrt x86Policy f rm (BitVec.ofNat _ ua.toNat); (r.1.toNat.toUInt64, r.2)

private theorem sqrt_fallback_eq {f : Format} {rm : RoundingMode} (hf : Good f) (a : Bits f) (r : Bits f × Flags)
    (h : r = Ref.sqrt x86Policy f rm (BitVec.ofNat _ a.toNat.toUInt64.toNat)) :
    (BitVec.ofNat f.width r.1.toNat.toUInt64.toNat, r.2) = Ref.sqrt x86Policy f rm a := by
  rw [toU_toNat hf, ofNat_toNat_bits] at h
  subst h
  rw [toNat_toUInt64_of_lt (toNat_lt64 hf _), ofNat_toNat_bits]

/-- **Fast square root equals the reference.** -/
theorem sqrtU_eq {f : Format} (hf : Good f) (rm : RoundingMode) (a : Bits f) :
    (BitVec.ofNat f.width (sqrtU f (Consts.of f) rm a.toNat.toUInt64).1.toNat,
      (sqrtU f (Consts.of f) rm a.toNat.toUInt64).2) = Ref.sqrt x86Policy f rm a := by
  unfold sqrtU
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    exact IEEEFloat.Fast.sqrtFinW_spec x86Policy (fun _ h => propagate1_none h) hf rm a h.1.1 h.1.2
      h.2 rfl
  · exact sqrt_fallback_eq hf a _ rfl
