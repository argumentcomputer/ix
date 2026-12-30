/-
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Released under the Apache License 2.0; see LICENSE.
-/

import IxFP.Word.X86Fast.Add
import IxFP.Word.IEEEFast.Conv
import IxFP.Word.X86Fast.Wrap

open IEEEFloat

/-!
# Fast conversions: between formats, and from integers

The kernels are the core's policy-generic `IEEEFloat.Fast.convertFinW` and
`ofMagW` (`IEEEFloat/Fast/Conv.lean`) at the x86 rounding choices: tininess
after rounding, no exact-tiny underflow, no output flushing, and the
denormal flag.  The x86 specifications are the core ones at `x86Policy`,
whose references `Ref.convert x86Policy` and `Ref.finiteIntP x86Policy` are
`Ref.convert` and `Ref.finiteInt` by definition.  A conversion of a zero, an
infinity or a NaN is `convertZIN`, in integer code; no case runs the
reference.
-/

namespace X86Float
namespace Fast
open IEEEFloat.Fast

open Ref

/-- Format conversion of an operand outside `finNZ`, that is a zero, an
infinity or a NaN: a NaN by `NaN.convert` (an integer operation on the
payload), an infinity or a zero of the operand's sign.  It has no rounding
path: a finite nonzero operand gives a zero (`convertU` never passes one). -/
def convertZIN (src dst : Format) (Cs Cd : Consts) (ua : UInt64) : UInt64 × Flags :=
  if isNaNU Cs ua then
    let r := NaN.convert src dst (BitVec.ofNat src.width ua.toNat)
    (r.1.toNat.toUInt64, r.2)
  else if isInfU Cs ua then (infU Cd (signU Cs ua), {})
  else ((if signU Cs ua then Cd.signBit else 0), {})

/-- Format conversion on `UInt64` encodings: the kernel for a finite nonzero
operand, `convertZIN` for the others.  No case runs the reference. -/
def convertU (src dst : Format) (Cs Cd : Consts) (rm : RoundingMode) (ua : UInt64) :
    UInt64 × Flags :=
  if finNZ Cs (bexpU Cs ua) (fracU Cs ua) then
    IEEEFloat.Fast.convertFinW Cs Cd .afterRounding false none true rm ua
  else convertZIN src dst Cs Cd ua

/-- Round `(-1)^neg · mag` (`mag < 2^64`): the core kernel at the x86
rounding choices. -/
@[inline] def ofMagU (C : Consts) (rm : RoundingMode) (neg : Bool) (mag : UInt64) : UInt64 × Flags :=
  IEEEFloat.Fast.ofMagW C .afterRounding false none rm neg mag

/-- Integer to float: a magnitude below `2^64` directly, a larger one (from
128-bit integers) through the core's sticky compression to 63 bits
(`IEEEFloat.Fast.ofNatMagW`). -/
def ofIntU (_f : Format) (C : Consts) (rm : RoundingMode) (n : Int) : UInt64 × Flags :=
  if n.natAbs < 2 ^ 64 then ofMagU C rm (decide (n < 0)) n.natAbs.toUInt64
  else IEEEFloat.Fast.ofNatMagW C .afterRounding false none rm (decide (n < 0)) n.natAbs

section
variable {f : Format}

theorem convertU_eq {src dst : Format} (hs : Good src) (hd : Good dst) (rm : RoundingMode)
    (a : Bits src) :
    (BitVec.ofNat dst.width (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).1.toNat,
      (convertU src dst (Consts.of src) (Consts.of dst) rm a.toNat.toUInt64).2) =
      Ref.convert x86Policy rm src dst a := by
  unfold convertU
  split
  · rename_i h
    exact IEEEFloat.Fast.convertFinW_eq x86Policy hs hd rm a h rfl rfl
  · rename_i h
    unfold convertZIN; rw [SSE.ref_convert_eq_cases]
    rw [isNaNU_eq hs, isInfU_eq hs, signU_eq hs]
    by_cases hn : a.isNaN = true
    · rw [ite_eq_left hn]
      have hv : ∃ s m, decode a = .nan s m := by
        unfold Bits.isNaN at hn; revert hn; cases decode a <;> simp [Value.isNaN]
      obtain ⟨s, m, hv⟩ := hv
      rw [hv]
      simp only [toU_toNat hs, ofNat_toNat_bits]
      exact fallback_eq hd _
    rw [ite_eq_right hn]
    simp only [Bool.not_eq_true] at hn
    by_cases hi : (decode a).isInf = true
    · rw [ite_eq_left hi, decode_inf hi]
      simp only [infU_eq hd]; rfl
    rw [ite_eq_right hi]
    simp only [Bool.not_eq_true] at hi
    obtain ⟨hda, hfa⟩ := fin_of hs a hn hi
    rw [hfa] at h
    have hz : (decode a).isZero = true := by simpa using h
    rw [hda]
    rw [hda] at hz
    simp only [sig_zero hz, ite_true, zero_bits hd]
    have hz' := hz
    rw [← hda, isZero_of_finite hda] at hz'
    simp only [Bool.and_eq_true, beq_iff_eq] at hz'
    simp [Value.isSubnormal, Value.cls, Value.sign, hz'.1, hz'.2]; rfl

theorem ofMagU_eq (hf : Good f) (rm : RoundingMode) (neg : Bool) (mag : UInt64) :
    (BitVec.ofNat f.width (ofMagU (Consts.of f) rm neg mag).1.toNat, (ofMagU (Consts.of f) rm neg mag).2)
      = finiteInt f rm (if neg ∧ mag.toNat ≠ 0 then -(mag.toNat : Int) else mag.toNat) 0 false :=
  IEEEFloat.Fast.ofMagW_spec x86Policy hf rm neg mag

theorem ofIntU_eq (hf : Good f) (rm : RoundingMode) (n : Int) :
    (BitVec.ofNat f.width (ofIntU f (Consts.of f) rm n).1.toNat, (ofIntU f (Consts.of f) rm n).2)
      = Ref.ofInt x86Policy f rm n := by
  unfold ofIntU
  split
  · rename_i h
    rw [ofMagU_eq hf]
    rw [SSE.ref_ofInt_eq_finiteInt]
    congr 1
    rw [toNat_toUInt64_of_lt h]
    by_cases hn : n < 0
    · simp [hn]; lia
    · simp [hn]; lia
  · exact IEEEFloat.Fast.ofIntWP_eq x86Policy hf rm n

end

end Fast
end X86Float
