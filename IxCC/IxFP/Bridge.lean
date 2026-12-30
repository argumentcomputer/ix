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

/-- Accepted `F64` elements with `finiteOnly = true` are strictly finite (not NaN, not Inf). -/
theorem checkElemF64_finite (maxAbsBits : UInt64) (w : UInt64)
    (h : checkElemF64 true maxAbsBits w = true) :
    (bitsOfUInt64 w).isFinite = true := by
  unfold checkElemF64 at h
  rw [bexp64_eq_mask] at h
  cases hbe : (bitsOfUInt64 w).bexp == Format.binary64.maxBExp
  · have hbne : (bitsOfUInt64 w).bexp ≠ Format.binary64.maxBExp := beq_eq_false_iff_ne.mp hbe
    unfold Bits.isFinite
    simp [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields, hbne, Value.isFinite]
  · simp only [hbe, ite_true] at h
    split at h <;> simp at h

/-- Accepted `F32` elements with `finiteOnly = true` satisfy `(w &&& 0x7FFF_FFFF).toUInt64 ≤ maxAbsBits`. -/
theorem checkElemF32_maxAbs (maxAbsBits : UInt64) (w : UInt32)
    (h : checkElemF32 true maxAbsBits w = true) :
    (w &&& 0x7FFF_FFFF).toUInt64 ≤ maxAbsBits := by
  unfold checkElemF32 at h
  split at h
  · split at h <;> simp at h
  · simpa using h

/-- Accepted `F64` elements with `finiteOnly = true` satisfy `(w &&& 0x7FFF_FFFF_FFFF_FFFF) ≤ maxAbsBits`. -/
theorem checkElemF64_maxAbs (maxAbsBits : UInt64) (w : UInt64)
    (h : checkElemF64 true maxAbsBits w = true) :
    (w &&& 0x7FFF_FFFF_FFFF_FFFF) ≤ maxAbsBits := by
  unfold checkElemF64 at h
  split at h
  · split at h <;> simp at h
  · simpa using h

end TensorDType

/-! ## `TensorBlobFlags` (`0xE9 14`) & `WholeNetFiniteNoNaN` Admission (`P0-3.2`) -/

namespace TensorBlobFlags

/-- `TensorBlobV1` (`0xE9 14`) header bit `0x01`: every element is finite and `|x| ≤ maxAbsBits`. -/
def FLAG_FINITE_ONLY : UInt8 := 0x01

/-- `TensorBlobV1` (`0xE9 14`) header bit `0x02`: any NaN must be canonical `+qNaN`. -/
def FLAG_CANONICAL_QNAN : UInt8 := 0x02

/-- Mandatory combined header flag mask (`0x03`) for `WholeNetFiniteNoNaN` admission:
both `FLAG_FINITE_ONLY` (`0x01`) AND `FLAG_CANONICAL_QNAN` (`0x02`) must be set so
`±∞`, `+qNaN`, and out-of-range finite weights can NEVER slip past `maxAbsBits`. -/
def wholeNetFiniteFlags : UInt8 := FLAG_FINITE_ONLY ||| FLAG_CANONICAL_QNAN

@[inline] def finiteOnly (flags : UInt8) : Bool :=
  (flags &&& FLAG_FINITE_ONLY) != 0

@[inline] def canonicalQNaNOnly (flags : UInt8) : Bool :=
  (flags &&& FLAG_CANONICAL_QNAN) != 0

/-- Required header flag gate for `WholeNetFiniteNoNaN`: `(flags &&& 0x03) == 0x03`. -/
@[inline] def checkTensorHeaderFinite (flags : UInt8) : Bool :=
  (flags &&& wholeNetFiniteFlags) == wholeNetFiniteFlags

theorem checkTensorHeaderFinite_iff (flags : UInt8) :
    checkTensorHeaderFinite flags = true ↔
      finiteOnly flags = true ∧ canonicalQNaNOnly flags = true := by
  have h03 : (flags &&& wholeNetFiniteFlags).toNat = flags.toNat % 4 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod flags.toNat 2
  have h01 : (flags &&& FLAG_FINITE_ONLY).toNat = flags.toNat % 2 := by
    rw [UInt8.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod flags.toNat 1
  have h02 : (flags &&& FLAG_CANONICAL_QNAN).toNat = ((flags.toNat / 2) % 2) * 2 := by
    rw [UInt8.toNat_and]
    change flags.toNat &&& 2 = ((flags.toNat / 2) % 2) * 2
    apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and]
    cases i with
    | zero =>
      have h1 : (2 : Nat).testBit 0 = false := rfl
      have h2 : (((flags.toNat / 2) % 2) * 2).testBit 0 = false := by
        rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_comm, Nat.and_one_is_mod]
        have : (((flags.toNat / 2) % 2) * 2) % 2 = 0 := by omega
        rw [this]; rfl
      rw [h1, h2, Bool.and_false]
    | succ k =>
      cases k with
      | zero =>
        have h1 : (2 : Nat).testBit 1 = true := rfl
        rw [h1, Bool.and_true, Nat.testBit, Nat.testBit,
            Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.pow_one]
        have hd : (((flags.toNat / 2) % 2) * 2) / 2 = (flags.toNat / 2) % 2 := by omega
        rw [hd, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, Nat.mod_mod]
      | succ m =>
        have h1 : (2 : Nat).testBit (m + 2) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt : 2 < 2 ^ (m + 2) := by omega
          rw [Nat.div_eq_of_lt hlt]; rfl
        have h2 : (((flags.toNat / 2) % 2) * 2).testBit (m + 2) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 2 ^ 2 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by decide) (by omega)
          have hlt : ((flags.toNat / 2) % 2) * 2 < 2 ^ (m + 2) := by omega
          rw [Nat.div_eq_of_lt hlt]; rfl
        rw [h1, h2, Bool.and_false]
  have hEq3 : ((flags &&& wholeNetFiniteFlags) == wholeNetFiniteFlags) = true ↔ flags.toNat % 4 = 3 := by
    rw [beq_iff_eq]
    constructor
    · intro h; have := congrArg UInt8.toNat h; rw [h03] at this; exact this
    · intro h; apply UInt8.toNat_inj.mp; rw [h03]; exact h
  have hNe01 : ((flags &&& FLAG_FINITE_ONLY) != 0) = true ↔ flags.toNat % 2 ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h hz; apply h; apply UInt8.toNat_inj.mp; rw [h01]; exact hz
    · intro h heq; apply h; have := congrArg UInt8.toNat heq; rw [h01] at this; exact this
  have hNe02 : ((flags &&& FLAG_CANONICAL_QNAN) != 0) = true ↔ ((flags.toNat / 2) % 2) * 2 ≠ 0 := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro h hz; apply h; apply UInt8.toNat_inj.mp; rw [h02]; exact hz
    · intro h heq; apply h; have := congrArg UInt8.toNat heq; rw [h02] at this; exact this
  unfold checkTensorHeaderFinite finiteOnly canonicalQNaNOnly
  rw [hEq3, hNe01, hNe02]
  omega

/-- `checkTensorHeaderFinite flags = true` proves BOTH `finiteOnly flags = true` AND
`canonicalQNaNOnly flags = true`. -/
theorem checkTensorHeaderFinite_implies_both (flags : UInt8)
    (h : checkTensorHeaderFinite flags = true) :
    finiteOnly flags = true ∧ canonicalQNaNOnly flags = true :=
  (checkTensorHeaderFinite_iff flags).mp h

/-- Negative control: `flags = 0x02` (`canonicalQNaNOnly` without `FLAG_FINITE_ONLY`) is rejected! -/
theorem checkTensorHeaderFinite_rejects_qnanOnly :
    checkTensorHeaderFinite FLAG_CANONICAL_QNAN = false := by decide

/-- Negative control: `flags = 0x01` (`FLAG_FINITE_ONLY` without `FLAG_CANONICAL_QNAN`) is rejected! -/
theorem checkTensorHeaderFinite_rejects_finiteOnlyAlone :
    checkTensorHeaderFinite FLAG_FINITE_ONLY = false := by decide

/-- `WholeNetFiniteNoNaN` gated `F32` element admission (header flags + element check). -/
@[inline] def checkWholeNetElemF32 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt32) : Bool :=
  checkTensorHeaderFinite flags && TensorDType.checkElemF32 (finiteOnly flags) maxAbsBits w

/-- `WholeNetFiniteNoNaN` gated `F64` element admission (header flags + element check). -/
@[inline] def checkWholeNetElemF64 (flags : UInt8) (maxAbsBits : UInt64) (w : UInt64) : Bool :=
  checkTensorHeaderFinite flags && TensorDType.checkElemF64 (finiteOnly flags) maxAbsBits w

/-- Any `F32` element admitted by `checkWholeNetElemF32` is strictly finite, non-NaN,
non-Inf, non-sNaN, and bounded by `maxAbsBits` (and header has both flags `0x03`). -/
theorem checkWholeNetElemF32_spec (flags : UInt8) (maxAbsBits : UInt64) (w : UInt32)
    (h : checkWholeNetElemF32 flags maxAbsBits w = true) :
    finiteOnly flags = true ∧
    canonicalQNaNOnly flags = true ∧
    (bitsOfUInt32 w).isFinite = true ∧
    (bitsOfUInt32 w).isNaN = false ∧
    (bitsOfUInt32 w).isInf = false ∧
    (w &&& 0x7FFF_FFFF).toUInt64 ≤ maxAbsBits := by
  unfold checkWholeNetElemF32 at h
  rw [Bool.and_eq_true] at h
  have ⟨hf, hc⟩ := checkTensorHeaderFinite_implies_both flags h.1
  have he := h.2
  rw [hf] at he
  have hfin := TensorDType.checkElemF32_finite maxAbsBits w he
  have hmax := TensorDType.checkElemF32_maxAbs maxAbsBits w he
  exact ⟨hf, hc, hfin,
    Bits.isNaN_eq_false_of_isFinite hfin,
    Bits.isInf_eq_false_of_isFinite hfin,
    hmax⟩

/-- Any `F64` element admitted by `checkWholeNetElemF64` is strictly finite, non-NaN,
non-Inf, non-sNaN, and bounded by `maxAbsBits` (and header has both flags `0x03`). -/
theorem checkWholeNetElemF64_spec (flags : UInt8) (maxAbsBits : UInt64) (w : UInt64)
    (h : checkWholeNetElemF64 flags maxAbsBits w = true) :
    finiteOnly flags = true ∧
    canonicalQNaNOnly flags = true ∧
    (bitsOfUInt64 w).isFinite = true ∧
    (bitsOfUInt64 w).isNaN = false ∧
    (bitsOfUInt64 w).isInf = false ∧
    (w &&& 0x7FFF_FFFF_FFFF_FFFF) ≤ maxAbsBits := by
  unfold checkWholeNetElemF64 at h
  rw [Bool.and_eq_true] at h
  have ⟨hf, hc⟩ := checkTensorHeaderFinite_implies_both flags h.1
  have he := h.2
  rw [hf] at he
  have hfin := TensorDType.checkElemF64_finite maxAbsBits w he
  have hmax := TensorDType.checkElemF64_maxAbs maxAbsBits w he
  exact ⟨hf, hc, hfin,
    Bits.isNaN_eq_false_of_isFinite hfin,
    Bits.isInf_eq_false_of_isFinite hfin,
    hmax⟩

end TensorBlobFlags

/-! ## Branchless Canonical Egress NaN Normalization (`P0-3.2`) -/

/-- Branchless `F32` egress canonicalizer: maps EVERY `NaN` (including x86 negative
indefinite `0xFFC0_0000`, signaling NaNs, and payload NaNs) to canonical `+qNaN`
(`0x7FC0_0000`), leaving every non-NaN value bit-for-bit identical. -/
@[inline] def canonicalizeEgressF32 (w : UInt32) : UInt32 :=
  if (w &&& 0x7FFF_FFFF) > 0x7F80_0000 then f32CanonicalQNaN else w

/-- Branchless `F64` egress canonicalizer: maps EVERY `NaN` (including x86 negative
indefinite `0xFFF8_0000_0000_0000`, signaling NaNs, and payload NaNs) to canonical `+qNaN`
(`0x7FF8_0000_0000_0000`), leaving every non-NaN value bit-for-bit identical. -/
@[inline] def canonicalizeEgressF64 (w : UInt64) : UInt64 :=
  if (w &&& 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000 then f64CanonicalQNaN else w

private theorem f32_abs_gt_inf_iff_isNaN (w : UInt32) :
    ((w &&& 0x7FFF_FFFF) > 0x7F80_0000) ↔ (bitsOfUInt32 w).isNaN = true := by
  have hmod : (w &&& 0x7FFF_FFFF).toNat = w.toNat % 2 ^ 31 := by
    rw [UInt32.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 31
  have hbe : (bitsOfUInt32 w).bexp = (w.toNat / 2 ^ 23) % 2 ^ 8 := rfl
  have hfr : (bitsOfUInt32 w).frac = w.toNat % 2 ^ 23 := rfl
  have hsplit : w.toNat % 2 ^ 31 = ((w.toNat / 2 ^ 23) % 2 ^ 8) * 2 ^ 23 + w.toNat % 2 ^ 23 := by
    omega
  have hgt : ((w &&& 0x7FFF_FFFF) > 0x7F80_0000) ↔ (w &&& 0x7FFF_FFFF).toNat > 0x7F80_0000 := by
    exact UInt32.lt_iff_toNat_lt
  rw [hgt, hmod, hsplit]
  unfold Bits.isNaN
  rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary32.maxBExp = 255 := rfl
  rw [hmax, hbe, hfr]
  have hblt : (w.toNat / 2 ^ 23) % 2 ^ 8 < 256 := Nat.mod_lt _ (by decide)
  have hflt : w.toNat % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by decide)
  split
  · rename_i hbeq
    split
    · rename_i hfr0
      simp [Value.isNaN, hbeq, hfr0]
    · rename_i hfrne
      simp only [Value.isNaN, iff_true]
      omega
  · rename_i hbne
    simp only [Value.isNaN, Bool.false_eq_true, iff_false]
    omega

private theorem f64_abs_gt_inf_iff_isNaN (w : UInt64) :
    ((w &&& 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000) ↔ (bitsOfUInt64 w).isNaN = true := by
  have hmod : (w &&& 0x7FFF_FFFF_FFFF_FFFF).toNat = w.toNat % 2 ^ 63 := by
    rw [UInt64.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod w.toNat 63
  have hbe : (bitsOfUInt64 w).bexp = (w.toNat / 2 ^ 52) % 2 ^ 11 := rfl
  have hfr : (bitsOfUInt64 w).frac = w.toNat % 2 ^ 52 := rfl
  have hsplit : w.toNat % 2 ^ 63 = ((w.toNat / 2 ^ 52) % 2 ^ 11) * 2 ^ 52 + w.toNat % 2 ^ 52 := by
    omega
  have hgt : ((w &&& 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000) ↔
      (w &&& 0x7FFF_FFFF_FFFF_FFFF).toNat > 0x7FF0_0000_0000_0000 := by
    exact UInt64.lt_iff_toNat_lt
  rw [hgt, hmod, hsplit]
  unfold Bits.isNaN
  rw [IEEEFloat.decode_eq_decodeFields, IEEEFloat.decodeFields]
  have hmax : Format.binary64.maxBExp = 2047 := rfl
  rw [hmax, hbe, hfr]
  have hblt : (w.toNat / 2 ^ 52) % 2 ^ 11 < 2048 := Nat.mod_lt _ (by decide)
  have hflt : w.toNat % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by decide)
  split
  · rename_i hbeq
    split
    · rename_i hfr0
      simp [Value.isNaN, hbeq, hfr0]
    · rename_i hfrne
      simp only [Value.isNaN, iff_true]
      omega
  · rename_i hbne
    simp only [Value.isNaN, Bool.false_eq_true, iff_false]
    omega

/-- On any non-NaN `F32` value (finite or `±∞`), `canonicalizeEgressF32` is the identity. -/
theorem canonicalizeEgressF32_eq_of_not_isNaN (w : UInt32)
    (h : (bitsOfUInt32 w).isNaN = false) :
    canonicalizeEgressF32 w = w := by
  unfold canonicalizeEgressF32
  have hnot : ¬((w &&& 0x7FFF_FFFF) > 0x7F80_0000) := by
    intro hgt; have := (f32_abs_gt_inf_iff_isNaN w).mp hgt; rw [h] at this; cases this
  simp [hnot]

/-- Under `WholeNetFiniteNoNaN`, `canonicalizeEgressF32` is the exact identity (0 instructions!). -/
theorem canonicalizeEgressF32_eq_of_finite (w : UInt32)
    (h : (bitsOfUInt32 w).isFinite = true) :
    canonicalizeEgressF32 w = w :=
  canonicalizeEgressF32_eq_of_not_isNaN w (Bits.isNaN_eq_false_of_isFinite h)

/-- On any `F32` NaN (including x86 `-qNaN` `0xFFC0_0000` and all `sNaN`s),
`canonicalizeEgressF32` emits canonical `+qNaN` (`0x7FC0_0000`). -/
theorem canonicalizeEgressF32_of_isNaN (w : UInt32)
    (h : (bitsOfUInt32 w).isNaN = true) :
    canonicalizeEgressF32 w = f32CanonicalQNaN := by
  unfold canonicalizeEgressF32
  have hgt : (w &&& 0x7FFF_FFFF) > 0x7F80_0000 := (f32_abs_gt_inf_iff_isNaN w).mpr h
  simp [hgt]

theorem canonicalizeEgressF32_nanRel (w : UInt32) :
    NaNRel (bitsOfUInt32 w) (bitsOfUInt32 (canonicalizeEgressF32 w)) := by
  cases hn : (bitsOfUInt32 w).isNaN
  · rw [canonicalizeEgressF32_eq_of_not_isNaN w hn]; exact NaNRel.refl _
  · rw [canonicalizeEgressF32_of_isNaN w hn]
    exact Or.inr ⟨hn, by decide⟩

/-- Cross-ISA determinism theorem: any two `~_qNaN`-equivalent `F32` outputs
(e.g. x86 `0xFFC0_0000` vs ARM/RISC-V/FastNN `0x7FC0_0000`) canonicalize to
BIT-IDENTICAL `UInt32` egress words! -/
theorem canonicalizeEgressF32_congr_nanRel {a b : UInt32}
    (h : NaNRel (bitsOfUInt32 a) (bitsOfUInt32 b)) :
    canonicalizeEgressF32 a = canonicalizeEgressF32 b := by
  cases ha : (bitsOfUInt32 a).isNaN
  · have hab : bitsOfUInt32 a = bitsOfUInt32 b := h.eq_of_not_isNaN ha
    have heq : a = b := by
      rw [← uint32OfBits_bitsOfUInt32 a, ← uint32OfBits_bitsOfUInt32 b, hab]
    rw [heq]
  · have hb : (bitsOfUInt32 b).isNaN = true := h.isNaN_eq ▸ ha
    rw [canonicalizeEgressF32_of_isNaN a ha, canonicalizeEgressF32_of_isNaN b hb]

theorem canonicalizeEgressF32_noSNaN (w : UInt32) :
    noSNaN (bitsOfUInt32 (canonicalizeEgressF32 w)) := by
  cases hn : (bitsOfUInt32 w).isNaN
  · rw [canonicalizeEgressF32_eq_of_not_isNaN w hn]
    exact Bits.isSNaN_of_not_isNaN hn
  · rw [canonicalizeEgressF32_of_isNaN w hn]
    exact f32CanonicalQNaN_not_isSNaN

theorem canonicalizeEgressF32_x86_default :
    canonicalizeEgressF32 0xFFC0_0000 = f32CanonicalQNaN := by decide

/-- On any non-NaN `F64` value (finite or `±∞`), `canonicalizeEgressF64` is the identity. -/
theorem canonicalizeEgressF64_eq_of_not_isNaN (w : UInt64)
    (h : (bitsOfUInt64 w).isNaN = false) :
    canonicalizeEgressF64 w = w := by
  unfold canonicalizeEgressF64
  have hnot : ¬((w &&& 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000) := by
    intro hgt; have := (f64_abs_gt_inf_iff_isNaN w).mp hgt; rw [h] at this; cases this
  simp [hnot]

/-- Under `WholeNetFiniteNoNaN`, `canonicalizeEgressF64` is the exact identity (0 instructions!). -/
theorem canonicalizeEgressF64_eq_of_finite (w : UInt64)
    (h : (bitsOfUInt64 w).isFinite = true) :
    canonicalizeEgressF64 w = w :=
  canonicalizeEgressF64_eq_of_not_isNaN w (Bits.isNaN_eq_false_of_isFinite h)

/-- On any `F64` NaN (including x86 `-qNaN` `0xFFF8_0000_0000_0000` and all `sNaN`s),
`canonicalizeEgressF64` emits canonical `+qNaN` (`0x7FF8_0000_0000_0000`). -/
theorem canonicalizeEgressF64_of_isNaN (w : UInt64)
    (h : (bitsOfUInt64 w).isNaN = true) :
    canonicalizeEgressF64 w = f64CanonicalQNaN := by
  unfold canonicalizeEgressF64
  have hgt : (w &&& 0x7FFF_FFFF_FFFF_FFFF) > 0x7FF0_0000_0000_0000 :=
    (f64_abs_gt_inf_iff_isNaN w).mpr h
  simp [hgt]

theorem canonicalizeEgressF64_nanRel (w : UInt64) :
    NaNRel (bitsOfUInt64 w) (bitsOfUInt64 (canonicalizeEgressF64 w)) := by
  cases hn : (bitsOfUInt64 w).isNaN
  · rw [canonicalizeEgressF64_eq_of_not_isNaN w hn]; exact NaNRel.refl _
  · rw [canonicalizeEgressF64_of_isNaN w hn]
    exact Or.inr ⟨hn, by decide⟩

theorem canonicalizeEgressF64_congr_nanRel {a b : UInt64}
    (h : NaNRel (bitsOfUInt64 a) (bitsOfUInt64 b)) :
    canonicalizeEgressF64 a = canonicalizeEgressF64 b := by
  cases ha : (bitsOfUInt64 a).isNaN
  · have hab : bitsOfUInt64 a = bitsOfUInt64 b := h.eq_of_not_isNaN ha
    have heq : a = b := by
      rw [← uint64OfBits_bitsOfUInt64 a, ← uint64OfBits_bitsOfUInt64 b, hab]
    rw [heq]
  · have hb : (bitsOfUInt64 b).isNaN = true := h.isNaN_eq ▸ ha
    rw [canonicalizeEgressF64_of_isNaN a ha, canonicalizeEgressF64_of_isNaN b hb]

theorem canonicalizeEgressF64_noSNaN (w : UInt64) :
    noSNaN (bitsOfUInt64 (canonicalizeEgressF64 w)) := by
  cases hn : (bitsOfUInt64 w).isNaN
  · rw [canonicalizeEgressF64_eq_of_not_isNaN w hn]
    exact Bits.isSNaN_of_not_isNaN hn
  · rw [canonicalizeEgressF64_of_isNaN w hn]
    exact f64CanonicalQNaN_not_isSNaN

theorem canonicalizeEgressF64_x86_default :
    canonicalizeEgressF64 0xFFF8_0000_0000_0000 = f64CanonicalQNaN := by decide

end Bridge
end IxFP
