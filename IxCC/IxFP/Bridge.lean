/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
Bridge constants, TensorDType alignment, and bit-pattern lemmas matching
crates/ixon/src/tensor_blob.rs and IxCC.Recheck.BinaryCert.FpContract.
-/

import IxFP.Spec
import IxFP.Word

/-!
# IxFP Bridge to `IxCC` and `TensorBlobV1` (`0xE9 14`)

Connects `IxFP.Spec` / `IxFP.Word` cleanly to `IxCC` and the Rust `ixon` wire
format (`crates/ixon/src/tensor_blob.rs`):

* `mxcsrDefault = 0x1F80` (matching `ByteEval.State.mxcsr` and `ThreadShell`).
* `fpContractNoHwFp = 0x00`, `fpContractIeeeRne1f80Det = 0x01` (matching `E9 09 [0x01, 0x00]`).
* Canonical `+qNaN` constants matching `crates/ixon/src/tensor_blob.rs:42-47`:
  `0x7FC0_0000` (`F32`), `0x7FF8_0000_0000_0000` (`F64`), `0x7FC0` (`BF16`),
  `0x7E00` (`F16`), `0x7F` (`FP8_E4M3FN`), `0x7E` (`FP8_E5M2`), `0xFF` (`MX_E8M0`).
* `TensorDType` inductive matching `DType` (`0x01..0x08`, `0x10..0x12`), with
  round-trip proofs `fromCode?_code`, `code_fromCode?`, `toMLFormat?`,
  `elemBytes?`, and `isCanonicalElemBits` / `validateMaxAbsBits`.
* `Bits ↔ UInt32` / `UInt64` conversion lemmas and `noSNaN` canonical ingress
  helpers for `0xE9 14` `TensorBlobV1`.
-/

namespace IxFP
namespace Bridge

open IEEEFloat IxFP.Spec

/-! ## Contract & Control Constants -/

/-- Default deterministic x86-64 `MXCSR` control word (`0x1F80`). -/
abbrev mxcsrDefault : UInt32 := IxFP.Spec.mxcsrDefault

/-- `UnifiedBinaryCertV1` (`E9 09 [0x01, 0x00]`) `fpContract = 0x00` (`noHwFp`). -/
def fpContractNoHwFp : UInt8 := 0x00

/-- `UnifiedBinaryCertV1` (`E9 09 [0x01, 0x00]`) `fpContract = 0x01` (`ieeeRne1f80Det`). -/
def fpContractIeeeRne1f80Det : UInt8 := 0x01

/-- Canonical `+qNaN` bit patterns matching `crates/ixon/src/tensor_blob.rs`. -/
def f32CanonicalQNaN : UInt32 := 0x7FC0_0000
def f64CanonicalQNaN : UInt64 := 0x7FF8_0000_0000_0000
def bf16CanonicalQNaN : UInt16 := 0x7FC0
def f16CanonicalQNaN : UInt16 := 0x7E00
def e4m3CanonicalQNaN : UInt8 := 0x7F
def e5m2CanonicalQNaN : UInt8 := 0x7E
def e8m0CanonicalQNaN : UInt8 := 0xFF

theorem f32CanonicalQNaN_eq_spec : f32CanonicalQNaN.toBitVec = canonicalQNaNF32 := by decide
theorem f64CanonicalQNaN_eq_spec : f64CanonicalQNaN.toBitVec = canonicalQNaNF64 := by decide
theorem bf16CanonicalQNaN_eq_spec : bf16CanonicalQNaN.toBitVec = canonicalQNaNBF16 := by decide
theorem f16CanonicalQNaN_eq_spec : f16CanonicalQNaN.toBitVec = canonicalQNaNF16 := by decide
theorem e4m3CanonicalQNaN_eq_spec : e4m3CanonicalQNaN.toBitVec = canonicalQNaNE4M3 := by decide
theorem e5m2CanonicalQNaN_eq_spec : e5m2CanonicalQNaN.toBitVec = canonicalQNaNE5M2 := by decide
theorem e8m0CanonicalQNaN_eq_spec : e8m0CanonicalQNaN.toBitVec = canonicalQNaNE8M0 := by decide

theorem f32CanonicalQNaN_isQNaN :
    Bits.isQNaN (f := Format.binary32) f32CanonicalQNaN.toBitVec = true := by decide
theorem f32CanonicalQNaN_not_isSNaN :
    Bits.isSNaN (f := Format.binary32) f32CanonicalQNaN.toBitVec = false := by decide
theorem f64CanonicalQNaN_isQNaN :
    Bits.isQNaN (f := Format.binary64) f64CanonicalQNaN.toBitVec = true := by decide
theorem f64CanonicalQNaN_not_isSNaN :
    Bits.isSNaN (f := Format.binary64) f64CanonicalQNaN.toBitVec = false := by decide
theorem bf16CanonicalQNaN_isQNaN :
    Bits.isQNaN (f := Format.bfloat16) bf16CanonicalQNaN.toBitVec = true := by decide
theorem f16CanonicalQNaN_isQNaN :
    Bits.isQNaN (f := Format.binary16) f16CanonicalQNaN.toBitVec = true := by decide
theorem e5m2CanonicalQNaN_isQNaN :
    Bits.isQNaN (f := fp8E5m2Format) e5m2CanonicalQNaN.toBitVec = true := by decide

/-! ## `Bits ↔ UInt32` / `UInt64` Bridge Lemmas -/

def bitsOfUInt32 (u : UInt32) : Bits Format.binary32 := u.toBitVec
def uint32OfBits (b : Bits Format.binary32) : UInt32 := UInt32.ofBitVec b

def bitsOfUInt64 (u : UInt64) : Bits Format.binary64 := u.toBitVec
def uint64OfBits (b : Bits Format.binary64) : UInt64 := UInt64.ofBitVec b

theorem uint32OfBits_bitsOfUInt32 (u : UInt32) : uint32OfBits (bitsOfUInt32 u) = u := rfl
theorem bitsOfUInt32_uint32OfBits (b : Bits Format.binary32) : bitsOfUInt32 (uint32OfBits b) = b := rfl

theorem uint64OfBits_bitsOfUInt64 (u : UInt64) : uint64OfBits (bitsOfUInt64 u) = u := rfl
theorem bitsOfUInt64_uint64OfBits (b : Bits Format.binary64) : bitsOfUInt64 (uint64OfBits b) = b := rfl

theorem bitsOfUInt32_toNat_toUInt64 (u : UInt32) :
    (bitsOfUInt32 u).toNat.toUInt64 = u.toUInt64 := by
  apply UInt64.toNat_inj.mp
  have h : u.toNat < 2 ^ 32 := u.toBitVec.isLt
  have h64 : u.toNat < 2 ^ 64 := Nat.lt_trans h (by decide)
  simp only [bitsOfUInt32, Nat.toUInt64, UInt64.toNat_ofNat', UInt32.toNat_toUInt64]
  exact Nat.mod_eq_of_lt h64

theorem bitsOfUInt64_toNat_toUInt64 (u : UInt64) :
    (bitsOfUInt64 u).toNat.toUInt64 = u := by
  apply UInt64.toNat_inj.mp
  have h : u.toNat < 2 ^ 64 := u.toBitVec.isLt
  simp only [bitsOfUInt64, Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt h

/-! ## `TensorDType` matching `crates/ixon/src/tensor_blob.rs` (`0xE9 14`) -/

/-- Element dtype codes matching `Ix.TensorBlobV1.DType` and
`crates/ixon/src/tensor_blob.rs:50-108`. -/
inductive TensorDType where
  | f32        -- 0x01
  | f64        -- 0x02
  | bf16       -- 0x03
  | f16        -- 0x04
  | fp8E4m3fn  -- 0x05
  | fp8E5m2    -- 0x06
  | mxE8m0     -- 0x07
  | nvfp4E2m1  -- 0x08
  | i8         -- 0x10
  | i32        -- 0x11
  | i64        -- 0x12
  deriving DecidableEq, Repr, Inhabited

namespace TensorDType

def all : List TensorDType :=
  [.f32, .f64, .bf16, .f16, .fp8E4m3fn, .fp8E5m2, .mxE8m0, .nvfp4E2m1, .i8, .i32, .i64]

/-- Wire byte code matching `crates/ixon/src/tensor_blob.rs`. -/
def code : TensorDType → UInt8
  | .f32 => 0x01
  | .f64 => 0x02
  | .bf16 => 0x03
  | .f16 => 0x04
  | .fp8E4m3fn => 0x05
  | .fp8E5m2 => 0x06
  | .mxE8m0 => 0x07
  | .nvfp4E2m1 => 0x08
  | .i8 => 0x10
  | .i32 => 0x11
  | .i64 => 0x12

/-- Decode wire byte code (fail-closed on unknown bytes). -/
def fromCode? : UInt8 → Option TensorDType
  | 0x01 => some .f32
  | 0x02 => some .f64
  | 0x03 => some .bf16
  | 0x04 => some .f16
  | 0x05 => some .fp8E4m3fn
  | 0x06 => some .fp8E5m2
  | 0x07 => some .mxE8m0
  | 0x08 => some .nvfp4E2m1
  | 0x10 => some .i8
  | 0x11 => some .i32
  | 0x12 => some .i64
  | _ => none

/-- Exact element width in bytes (`none` for packed 4-bit `nvfp4E2m1`). -/
def elemBytes? : TensorDType → Option Nat
  | .f32 | .i32 => some 4
  | .f64 | .i64 => some 8
  | .bf16 | .f16 => some 2
  | .fp8E4m3fn | .fp8E5m2 | .mxE8m0 | .i8 => some 1
  | .nvfp4E2m1 => none

/-- Map `TensorDType` to `IxFP.Spec.MLFormat` (integer tensor weights `i8`/`i32`/`i64`
map `i32 → quireI32`, `i64 → quireI64`, `i8 → none`). -/
def toMLFormat? : TensorDType → Option MLFormat
  | .f32 => some .f32
  | .f64 => some .f64
  | .bf16 => some .bf16
  | .f16 => some .f16
  | .fp8E4m3fn => some .fp8E4m3fn
  | .fp8E5m2 => some .fp8E5m2
  | .mxE8m0 => some .mxE8m0
  | .nvfp4E2m1 => some .nvfp4E2m1
  | .i8 => none
  | .i32 => some .quireI32
  | .i64 => some .quireI64

theorem fromCode?_code (d : TensorDType) : fromCode? d.code = some d := by
  cases d <;> rfl

theorem code_fromCode? (b : UInt8) (d : TensorDType) (h : fromCode? b = some d) :
    d.code = b := by
  unfold fromCode? at h
  split at h <;> (try cases h) <;> rfl

/-- Check element validity under `TensorBlobV1` `canonicalQNaNOnly = 1` ingress contract. -/
def checkElemF32 (finiteOnly : Bool) (maxAbsBits : UInt64) (w : UInt32) : Bool :=
  if (w &&& 0x7F80_0000) == 0x7F80_0000 then
    if (w &&& 0x007F_FFFF) != 0 then
      !finiteOnly && w == f32CanonicalQNaN
    else
      !finiteOnly
  else
    !finiteOnly || ((w &&& 0x7FFF_FFFF).toUInt64 ≤ maxAbsBits)

def checkElemF64 (finiteOnly : Bool) (maxAbsBits : UInt64) (w : UInt64) : Bool :=
  if (w &&& 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000 then
    if (w &&& 0x000F_FFFF_FFFF_FFFF) != 0 then
      !finiteOnly && w == f64CanonicalQNaN
    else
      !finiteOnly
  else
    !finiteOnly || ((w &&& 0x7FFF_FFFF_FFFF_FFFF) ≤ maxAbsBits)

private theorem nat_and_pow_sub_one_eq_mod (x k : Nat) :
    x &&& (2 ^ k - 1) = x % 2 ^ k := Nat.and_two_pow_sub_one_eq_mod x k

private theorem nat_and_shifted_mask (x s m : Nat) :
    x &&& ((2 ^ m - 1) * 2 ^ s) = ((x / 2 ^ s) % 2 ^ m) * 2 ^ s := by
  apply Nat.eq_of_testBit_eq; intro i
  rw [Nat.testBit_and, ← Nat.shiftLeft_eq (2 ^ m - 1) s, ← Nat.shiftLeft_eq ((x / 2 ^ s) % 2 ^ m) s,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  by_cases hs : s ≤ i
  · simp only [decide_eq_true hs, Bool.true_and, Nat.testBit_two_pow_sub_one,
      Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
    by_cases hm : i - s < m
    · simp [hm, show s + (i - s) = i by omega]
    · simp [hm]
  · simp [hs]

private theorem bexp32_eq_mask (w : UInt32) :
    (w &&& 0x7F80_0000 == 0x7F80_0000) = ((bitsOfUInt32 w).bexp == Format.binary32.maxBExp) := by
  have hm := nat_and_shifted_mask w.toNat 23 8
  have hbe : (bitsOfUInt32 w).bexp = (w.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hmask : (w &&& 0x7F80_0000).toNat = (bitsOfUInt32 w).bexp * 2 ^ 23 := by
    rw [UInt32.toNat_and, hbe]
    exact hm
  have h1 : (w &&& 0x7F80_0000 == 0x7F80_0000) = ((w &&& 0x7F80_0000).toNat == 0x7F80_0000) := by
    cases h : (w &&& 0x7F80_0000) == 0x7F80_0000
    · simp [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt32.toNat_inj.mp he)
    · simp [beq_iff_eq] at h ⊢; exact congrArg UInt32.toNat h
  rw [h1, hmask]
  have hmax : Format.binary32.maxBExp = 255 := rfl
  rw [hmax]
  cases hb : (bitsOfUInt32 w).bexp == 255
  · simp only [beq_eq_false_iff_ne] at hb ⊢; omega
  · simp only [beq_iff_eq] at hb ⊢; omega

private theorem frac32_eq_zero_iff (w : UInt32) :
    ((w &&& 0x007F_FFFF) == 0) = ((bitsOfUInt32 w).frac == 0) := by
  have hfr : (bitsOfUInt32 w).frac = (w &&& 0x007F_FFFF).toNat := by
    rw [UInt32.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 23).symm
  rw [hfr]
  cases h : (w &&& 0x007F_FFFF) == 0
  · simp [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt32.toNat_inj.mp he)
  · simp [beq_iff_eq] at h ⊢; exact congrArg UInt32.toNat h

private theorem bexp64_eq_mask (w : UInt64) :
    (w &&& 0x7FF0_0000_0000_0000 == 0x7FF0_0000_0000_0000) =
      ((bitsOfUInt64 w).bexp == Format.binary64.maxBExp) := by
  have hm := nat_and_shifted_mask w.toNat 52 11
  have hbe : (bitsOfUInt64 w).bexp = (w.toNat / 2 ^ 52) % 2 ^ 11 := rfl
  have hmask : (w &&& 0x7FF0_0000_0000_0000).toNat = (bitsOfUInt64 w).bexp * 2 ^ 52 := by
    rw [UInt64.toNat_and, hbe]
    exact hm
  have h1 : (w &&& 0x7FF0_0000_0000_0000 == 0x7FF0_0000_0000_0000) =
      ((w &&& 0x7FF0_0000_0000_0000).toNat == 0x7FF0_0000_0000_0000) := by
    cases h : (w &&& 0x7FF0_0000_0000_0000) == 0x7FF0_0000_0000_0000
    · simp [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt64.toNat_inj.mp he)
    · simp [beq_iff_eq] at h ⊢; exact congrArg UInt64.toNat h
  rw [h1, hmask]
  have hmax : Format.binary64.maxBExp = 2047 := rfl
  rw [hmax]
  cases hb : (bitsOfUInt64 w).bexp == 2047
  · simp only [beq_eq_false_iff_ne] at hb ⊢; omega
  · simp only [beq_iff_eq] at hb ⊢; omega

private theorem frac64_eq_zero_iff (w : UInt64) :
    ((w &&& 0x000F_FFFF_FFFF_FFFF) == 0) = ((bitsOfUInt64 w).frac == 0) := by
  have hfr : (bitsOfUInt64 w).frac = (w &&& 0x000F_FFFF_FFFF_FFFF).toNat := by
    rw [UInt64.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod w.toNat 52).symm
  rw [hfr]
  cases h : (w &&& 0x000F_FFFF_FFFF_FFFF) == 0
  · simp [beq_eq_false_iff_ne] at h ⊢; intro he; exact h (UInt64.toNat_inj.mp he)
  · simp [beq_iff_eq] at h ⊢; exact congrArg UInt64.toNat h

/-- Accepted `F32` elements under `TensorBlobV1` ingress never encode a signaling NaN. -/
theorem checkElemF32_noSNaN (finiteOnly : Bool) (maxAbsBits : UInt64) (w : UInt32)
    (h : checkElemF32 finiteOnly maxAbsBits w = true) :
    (bitsOfUInt32 w).isSNaN = false := by
  unfold checkElemF32 at h
  rw [bexp32_eq_mask] at h
  cases hbe : (bitsOfUInt32 w).bexp == Format.binary32.maxBExp
  · simp only [hbe, Bool.false_eq_true, ite_false] at h
    have hbne : (bitsOfUInt32 w).bexp ≠ Format.binary32.maxBExp := beq_eq_false_iff_ne.mp hbe
    unfold Bits.isSNaN
    simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbne, Value.isSNaN, Value.cls]
    split <;> (try split) <;> decide
  · simp only [hbe, ite_true] at h
    cases hfr : (bitsOfUInt32 w).frac == 0
    · have hne : (w &&& 0x007F_FFFF != 0) = true := by
        simp [bne, frac32_eq_zero_iff, hfr]
      simp only [hne, ite_true, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.2]; exact f32CanonicalQNaN_not_isSNaN
    · have hfr0 : (bitsOfUInt32 w).frac = 0 := eq_of_beq hfr
      have hbeq : (bitsOfUInt32 w).bexp = Format.binary32.maxBExp := eq_of_beq hbe
      unfold Bits.isSNaN
      simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbeq, hfr0, Value.isSNaN, Value.cls]

/-- Accepted `F32` elements with `finiteOnly = true` are strictly finite (not NaN, not Inf). -/
theorem checkElemF32_finite (maxAbsBits : UInt64) (w : UInt32)
    (h : checkElemF32 true maxAbsBits w = true) :
    (bitsOfUInt32 w).isFinite = true := by
  unfold checkElemF32 at h
  rw [bexp32_eq_mask] at h
  cases hbe : (bitsOfUInt32 w).bexp == Format.binary32.maxBExp
  · have hbne : (bitsOfUInt32 w).bexp ≠ Format.binary32.maxBExp := beq_eq_false_iff_ne.mp hbe
    unfold Bits.isFinite
    simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbne, Value.isFinite]
  · simp only [hbe, ite_true] at h
    split at h <;> simp at h

/-- Accepted `F64` elements under `TensorBlobV1` ingress never encode a signaling NaN. -/
theorem checkElemF64_noSNaN (finiteOnly : Bool) (maxAbsBits : UInt64) (w : UInt64)
    (h : checkElemF64 finiteOnly maxAbsBits w = true) :
    (bitsOfUInt64 w).isSNaN = false := by
  unfold checkElemF64 at h
  rw [bexp64_eq_mask] at h
  cases hbe : (bitsOfUInt64 w).bexp == Format.binary64.maxBExp
  · simp only [hbe, Bool.false_eq_true, ite_false] at h
    have hbne : (bitsOfUInt64 w).bexp ≠ Format.binary64.maxBExp := beq_eq_false_iff_ne.mp hbe
    unfold Bits.isSNaN
    simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbne, Value.isSNaN, Value.cls]
    split <;> (try split) <;> decide
  · simp only [hbe, ite_true] at h
    cases hfr : (bitsOfUInt64 w).frac == 0
    · have hne : (w &&& 0x000F_FFFF_FFFF_FFFF != 0) = true := by
        simp [bne, frac64_eq_zero_iff, hfr]
      simp only [hne, ite_true, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.2]; exact f64CanonicalQNaN_not_isSNaN
    · have hfr0 : (bitsOfUInt64 w).frac = 0 := eq_of_beq hfr
      have hbeq : (bitsOfUInt64 w).bexp = Format.binary64.maxBExp := eq_of_beq hbe
      unfold Bits.isSNaN
      simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbeq, hfr0, Value.isSNaN, Value.cls]

end TensorDType

end Bridge
end IxFP
