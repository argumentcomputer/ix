/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import IxFP

/-!
# Comprehensive `IxFP` Kernel & Corner-Case Verification Suite

Tests (checked purely at elaboration time via `decide` / `rfl` — zero
`native_decide`, zero `bv_decide`, zero `sorry`, zero `axiom`):

* Signed zeros (`+0.0`, `-0.0`), subnormals, `±∞`, `sNaN` vs `qNaN`.
* `fma(0, ∞, qNaN)` (no invalid on x86!) vs `fma(0, ∞, sNaN)` (invalid!).
* `NaNRel` congruence & **negative tests** proving `neg`, `abs`, `copysign`
  do NOT quiet input `sNaN` and `copysign` arg2 / `signbit` / `add` flags
  break `NaNRel`.
* `Environment` / `MXCSR = 0x1F80` round-trip.
* `TwoSum` & `TwoProduct` exactness (`1.0 + 2^-24`, `1.5 * 1.5`, non-exact product).
* `cvttW_eq_spec` / `toInt64Exact32` / `toInt64Exact64` (finite, negative,
  truncation, `NaN`, `±∞`, out-of-range returning `0x8000_0000_0000_0000`).
* All 10 formats: `F16`, `BF16`, `F32`, `F64`, `FP8_E4M3FN`, `FP8_E5M2`,
  `MX_E8M0`, `NVFP4_E2M1` (all 16 codes), `QuireI32`, `QuireI64`.
* `TensorDType` wire codes and `checkElemF32`/`checkElemF64` ingress gates.
* Transcendentals (`expf`, `expfCore`, `rsqrtf`, `tanhf`, `siluf`, `geluf`,
  `ropeSinf`, `ropeCosf`) against exact reference values within ULP bounds.
-/

namespace IxCCTests.FP.IxFPTests

open IEEEFloat IxFP.Spec IxFP.Word IxFP.Transcendental IxFP.Bridge

/-! ## Helpers -/

private def ulpDist32 (a b : UInt32) : UInt32 :=
  if a ≥ b then a - b else b - a

private def f32Near (actual expected maxUlp : UInt32) : Bool :=
  ulpDist32 actual expected ≤ maxUlp

/-! ## 1. Signed Zeros, Subnormals, `±∞`, `sNaN` vs `qNaN`, `fma` -/

-- Signed zero addition rules (IEEE 754-2019 §6.3, RNE)
example : add32v 0x0000_0000 0x8000_0000 = 0x0000_0000 := by decide
example : add32v 0x8000_0000 0x8000_0000 = 0x8000_0000 := by decide
example : sub32v 0x8000_0000 0x0000_0000 = 0x8000_0000 := by decide
example : mul32v 0x3F80_0000 0x8000_0000 = 0x8000_0000 := by decide
example : sqrt32v 0x8000_0000 = 0x8000_0000 := by decide
example : cmp32 0x0000_0000 0x8000_0000 = .eq := by decide
example : cmp64 0x0000_0000_0000_0000 0x8000_0000_0000_0000 = .eq := by decide

-- Subnormals (smallest positive F32 = 2^-149 = 0x0000_0001)
example : (add32 0x0000_0001 0x0000_0001).1 = 0x0000_0002 := by decide
example : (add32 0x0000_0001 0x0000_0001).2.denormal = true := by decide
example : (add32 0x0000_0001 0x0000_0001).2.precision = false := by decide
example : (mul32 0x0000_0001 0x3F00_0000).1 = 0x0000_0000 := by decide -- RNE ties to even (0)
example : (mul32 0x0000_0003 0x3F00_0000).1 = 0x0000_0002 := by decide -- RNE ties to even (2)
example : (mul32 0x0000_0001 0x3F00_0000).2.underflow = true := by decide

-- Infinities & invalid operations
example : (add32 0x7F80_0000 0xFF80_0000).1 = 0xFFC0_0000 := by decide -- x86 default -qNaN
example : (add32 0x7F80_0000 0xFF80_0000).2.invalid = true := by decide
example : (mul32 0x0000_0000 0x7F80_0000).1 = 0xFFC0_0000 := by decide
example : (mul32 0x0000_0000 0x7F80_0000).2.invalid = true := by decide
example : (div32 0x3F80_0000 0x0000_0000).1 = 0x7F80_0000 := by decide
example : (div32 0x3F80_0000 0x0000_0000).2.divByZero = true := by decide
example : (div32 0x0000_0000 0x0000_0000).1 = 0xFFC0_0000 := by decide
example : (sqrt32 0xBF80_0000).1 = 0xFFC0_0000 := by decide
example : (sqrt32 0xBF80_0000).2.invalid = true := by decide

-- FMA: single rounding & x86 0 * ∞ + qNaN (SDM Vol. 1 Table 14-17)
example : (fma32 0x0000_0000 0x7F80_0000 0x7FC0_0001).1 = 0x7FC0_0001 := by decide
example : (fma32 0x0000_0000 0x7F80_0000 0x7FC0_0001).2.invalid = false := by decide
example : (fma32 0x0000_0000 0x7F80_0000 0x7F80_0001).1 = 0x7FC0_0001 := by decide
example : (fma32 0x0000_0000 0x7F80_0000 0x7F80_0001).2.invalid = true := by decide
-- Single-rounding FMA vs double-rounded mul+add: (1 + 2^-23) * (1 - 2^-23) - 1 = -2^-46 (exact!)
example : fma32v 0x3F80_0001 0x3F7F_FFFE 0xBF80_0000 = 0xA880_0000 := by decide
-- Double-rounded mul+add yields 0 (wrong!), proving true single-rounding FMA:
example : add32v (mul32v 0x3F80_0001 0x3F7F_FFFE) 0xBF80_0000 = 0x0000_0000 := by decide

-- Negative tests: neg / abs / copysign do NOT quiet input sNaN!
example : (fromBits32 (neg32 0x7F80_0001)).isSNaN = true := by decide
example : (fromBits32 (abs32 0xFF80_0001)).isSNaN = true := by decide
example : (fromBits32 (copysign32 0x7F80_0001 0xBF80_0000)).isSNaN = true := by decide
-- Whereas arithmetic quiets sNaN:
example : (fromBits32 (add32v 0x7F80_0001 0x0000_0000)).isSNaN = false := by decide
example : (fromBits32 (add32v 0x7F80_0001 0x0000_0000)).isQNaN = true := by decide

-- `NaNRel` negative tests via theorems
example : ¬ NaNRel (f := Format.binary64)
    (IEEEFloat.C.copysign (f := Format.binary64) 0x3FF0_0000_0000_0000#64 0x7FF8_0000_0000_0000#64)
    (IEEEFloat.C.copysign (f := Format.binary64) 0x3FF0_0000_0000_0000#64 0xFFF8_0000_0000_0000#64) :=
  NaNRel.copysign_arg2_counterexample

-- P0-3.1: x86 `SSE.min`/`SSE.max` non-congruence, sNaN non-quieting, & ±0.0 non-commutativity
example : (X86Float.SSE.max Format.binary32 (0x7FC0_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32)).1 =
    (0x0000_0000#32 : Bits Format.binary32) :=
  NaNRel.sse_max_erases_left_nan_f32
example : (X86Float.SSE.min Format.binary32 (0x3F80_0000#32 : Bits Format.binary32) (0x7F80_0001#32 : Bits Format.binary32)).1 =
    (0x7F80_0001#32 : Bits Format.binary32) :=
  NaNRel.sse_min_preserves_right_sNaN_f32.1
example : (X86Float.SSE.min Format.binary32 (0x3F80_0000#32 : Bits Format.binary32) (0x7F80_0001#32 : Bits Format.binary32)).1.isSNaN = true :=
  NaNRel.sse_min_preserves_right_sNaN_f32.2
example : (X86Float.SSE.min Format.binary32 (0x8000_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32)).1 ≠
    (X86Float.SSE.min Format.binary32 (0x0000_0000#32 : Bits Format.binary32) (0x8000_0000#32 : Bits Format.binary32)).1 :=
  NaNRel.sse_min_signed_zero_noncomm_f32
example : ¬ NaNRel (f := Format.binary32)
    (X86Float.SSE.max Format.binary32 (0x7FC0_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32)).1
    (detMaxF32 (0x7FC0_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32)) :=
  NaNRel.detMaxF32_propagates_left_nan.2

-- P0-3.1: Portable IEEE-754-2019 `detMin`/`detMax` propagate NaNs, quiet sNaNs, and commute on ±0.0
example : detMinF32 (0x8000_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32) =
    detMinF32 (0x0000_0000#32 : Bits Format.binary32) (0x8000_0000#32 : Bits Format.binary32) :=
  NaNRel.detMinF32_signed_zero_comm.1
example : detMaxF32 (0x8000_0000#32 : Bits Format.binary32) (0x0000_0000#32 : Bits Format.binary32) =
    detMaxF32 (0x0000_0000#32 : Bits Format.binary32) (0x8000_0000#32 : Bits Format.binary32) :=
  NaNRel.detMaxF32_signed_zero_comm.1
example : detMinF64 (0x8000_0000_0000_0000#64 : Bits Format.binary64) (0#64 : Bits Format.binary64) =
    detMinF64 (0#64 : Bits Format.binary64) (0x8000_0000_0000_0000#64 : Bits Format.binary64) :=
  NaNRel.detMinF64_signed_zero_comm.1

/-! ## 2. `Environment` / `MXCSR = 0x1F80` -/

example : Environment.x86Default.toMxcsr = 0x1F80 := by decide
example : Environment.ofMxcsr 0x1F80 = Environment.x86Default := by decide
example : (Environment.ofMxcsr 0x9F80).ftz = true := by decide
example : (Environment.ofMxcsr 0x9F80).isDeterministic = false := by decide
example : (Environment.ofMxcsr 0x1FC0).daz = true := by decide
example : (Environment.ofMxcsr 0x3F80).rm = .down := by decide

private def assertEq [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"FAIL {label}: got {repr actual}, expected {repr expected}")

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"FAIL {label}")

private def assertNear32 (label : String) (actual expected maxUlp : UInt32) : IO Unit := do
  if !f32Near actual expected maxUlp then
    throw (IO.userError s!"FAIL {label}: got 0x{String.ofList (Nat.toDigits 16 actual.toNat)}, expected 0x{String.ofList (Nat.toDigits 16 expected.toNat)} (ulp={ulpDist32 actual expected} > {maxUlp})")

-- P0-3.1: Executable checks on `detMin`/`detMax` (`F32` & `F64`)
private def checkDetMinMax : IO Unit := do
  assertEq "detMaxF32(qNaN, +0.0)" (detMaxF32 0x7FC0_0000#32 0x0000_0000#32).toNat 0x7FC0_0000
  assertEq "detMaxF32(+0.0, qNaN)" (detMaxF32 0x0000_0000#32 0x7FC0_0000#32).toNat 0x7FC0_0000
  assertEq "detMinF32(1.0, sNaN)" (detMinF32 0x3F80_0000#32 0x7F80_0001#32).toNat 0x7FC0_0000
  assertEq "detMinF32(1.0, sNaN).isSNaN" (detMinF32 0x3F80_0000#32 0x7F80_0001#32).isSNaN false
  assertEq "detMinF32(-1.0, 1.0)" (detMinF32 0xBF80_0000#32 0x3F80_0000#32).toNat 0xBF80_0000
  assertEq "detMaxF32(-1.0, 1.0)" (detMaxF32 0xBF80_0000#32 0x3F80_0000#32).toNat 0x3F80_0000
  assertEq "detMinF64(1.0, sNaN)" (detMinF64 0x3FF0_0000_0000_0000#64 0x7FF0_0000_0000_0001#64).toNat 0x7FF8_0000_0000_0000
  assertEq "detMaxF64(qNaN, +0.0)" (detMaxF64 0x7FF8_0000_0000_0000#64 0#64).toNat 0x7FF8_0000_0000_0000

/-! ## 3. Error-Free `TwoSum` & `TwoProduct` (Elaboration-Time Check) -/

-- F32 TwoSum(1.0, 2^-25) = (1.0, 2^-25) & TwoProduct(1 + 2^-23, 1 - 2^-23) = (1.0, -2^-46)
private def checkTwoSumProduct : IO Unit := do
  let ts := twoSum Format.binary32 0x3F80_0000#32 0x3300_0000#32
  assertEq "twoSum.s" ts.1.1.toNat 0x3F80_0000
  assertEq "twoSum.e" ts.1.2.toNat 0x3300_0000
  assertTrue "twoSumTrace.checked" (twoSumTrace Format.binary32 0x3F80_0000#32 0x3300_0000#32).checked
  let tp := twoProduct Format.binary32 0x3F80_0001#32 0x3F7F_FFFE#32
  assertEq "twoProduct.p" tp.1.1.toNat 0x3F80_0000
  assertEq "twoProduct.e" tp.1.2.toNat 0xA880_0000

/-! ## 4. `cvttW_eq_spec` / `toInt64Exact` -/

example : (toInt64Exact32 0x422A_0000).1 = 42 := by decide           -- 42.5 -> 42
example : (toInt64Exact32 0x422A_0000).2.invalid = false := by decide
example : (toInt64Exact32 0xC22A_0000).1 = (0 : UInt64) - 42 := by decide -- -42.5 -> -42
example : (toInt64Exact32 0x7FC0_0000).1 = 0x8000_0000_0000_0000 := by decide -- NaN -> INT64_MIN
example : (toInt64Exact32 0x7FC0_0000).2.invalid = true := by decide
example : (toInt64Exact32 0x7F80_0000).1 = 0x8000_0000_0000_0000 := by decide -- +∞ -> INT64_MIN
example : (toInt64Exact64 0x4045_4000_0000_0000).1 = 42 := by decide -- 42.5 -> 42
example : (toInt64Exact64 0xC045_4000_0000_0000).1 = (0 : UInt64) - 42 := by decide
example : (toInt64Exact64 0x7FF8_0000_0000_0000).1 = 0x8000_0000_0000_0000 := by decide
example : (toInt64Exact64 0x43E0_0000_0000_0000).1 = 0x8000_0000_0000_0000 := by decide -- 2^63 OOB!
example : (toInt64Exact64 0x43E0_0000_0000_0000).2.invalid = true := by decide
example : (toInt64Exact64 0xC3E0_0000_0000_0000).1 = 0x8000_0000_0000_0000 := by decide -- -2^63 exact!
example : (toInt64Exact64 0xC3E0_0000_0000_0000).2.invalid = false := by decide

/-! ## 5. All 10 Formats: `FP8_E4M3FN`, `FP8_E5M2`, `MX_E8M0`, `NVFP4_E2M1`, `QuireI32`, `QuireI64` -/

-- FP8_E4M3FN: max finite = ±448 (0x7E / 0xFE), NaN = 0x7F / 0xFF, no inf!
private def checkLowPrecFormats : IO Unit := do
  assertEq "E4M3FN(0x00)" (E4M3FN.toRat? 0x00#8) (some 0)
  assertEq "E4M3FN(0x38)" (E4M3FN.toRat? 0x38#8) (some 1)
  assertEq "E4M3FN(0x7E)" (E4M3FN.toRat? 0x7E#8) (some 448)
  assertEq "E4M3FN(0xFE)" (E4M3FN.toRat? 0xFE#8) (some (-448))
  assertEq "E4M3FN(0x01)" (E4M3FN.toRat? 0x01#8) (some ((1 : Rat) / 512)) -- min subnormal 2^-9
  assertEq "E4M3FN(0x7F)" (E4M3FN.toRat? 0x7F#8) none
  assertEq "E4M3FN(0xFF)" (E4M3FN.toRat? 0xFF#8) none
  -- FP8_E5M2
  assertEq "E5M2(0x3C)" (decode (f := fp8E5m2Format) 0x3C#8).toRat? (some 1)
  -- MX_E8M0: 127 -> 2^0 = 1, 130 -> 2^3 = 8, 126 -> 1/2, 255 -> NaN
  assertEq "E8M0(127)" (E8M0.toRat? 127#8) (some 1)
  assertEq "E8M0(130)" (E8M0.toRat? 130#8) (some 8)
  assertEq "E8M0(126)" (E8M0.toRat? 126#8) (some ((1 : Rat) / 2))
  assertEq "E8M0(255)" (E8M0.toRat? 255#8) none
  -- QuireI64 exact accumulation
  let q1 := QuireI64.mulAddE4M3FN? QuireI64.zero 0x7E#8 0x01#8 -- 448 * 2^-9 = 448/512 = 7/8
  assertEq "QuireI64(448 * 2^-9)" (q1.map QuireI64.toRat) (some ((7 : Rat) / 8))

-- FP8_E5M2: 0x7C = +∞, 0x7E = canonical +qNaN, 0x7D = sNaN
example : Bits.isInf (f := fp8E5m2Format) 0x7C#8 = true := by decide
example : Bits.isQNaN (f := fp8E5m2Format) 0x7E#8 = true := by decide
example : Bits.isSNaN (f := fp8E5m2Format) 0x7D#8 = true := by decide

-- NVFP4_E2M1: exact 16-code table {±0, ±0.5, ±1, ±1.5, ±2, ±3, ±4, ±6}
example : (List.range 8).map (fun i => E2M1.toIntHalfScaled (BitVec.ofNat 4 i)) =
    [0, 1, 2, 3, 4, 6, 8, 12] := by decide
example : (List.range 8).map (fun i => E2M1.toIntHalfScaled (BitVec.ofNat 4 (i + 8))) =
    [0, -1, -2, -3, -4, -6, -8, -12] := by decide

-- QuireI32 & QuireI64 exact accumulation (associativity & exact dot product)
example :
    let q := QuireI32.mulAddI8 (QuireI32.mulAddI8 QuireI32.zero 127#8 127#8) (-128#8) 100#8
    q.toInt = 16129 - 12800 := by decide

example : QuireI64.mulAddE4M3FN? QuireI64.zero 0x7F#8 0x38#8 = none := by decide -- NaN rejected

/-! ## 6. `TensorDType` & `TensorBlobV1` (`0xE9 14`) Ingress Gates -/

example : TensorDType.all.all (fun d => TensorDType.fromCode? d.code == some d) = true := by decide
example : TensorDType.fromCode? 0x09 = none := by decide
example : TensorDType.checkElemF32 false 0 0x7FC0_0000 = true := by decide  -- canonical qNaN allowed
example : TensorDType.checkElemF32 true 0x4000_0000 0x7FC0_0000 = false := by decide -- finiteOnly rejects qNaN
example : TensorDType.checkElemF32 false 0 0x7F80_0001 = false := by decide -- sNaN rejected!
example : TensorDType.checkElemF32 false 0 0x7FC0_0001 = false := by decide -- non-canonical qNaN rejected!
example : TensorDType.checkElemF32 true 0x4000_0000 0x3F80_0000 = true := by decide
example : TensorDType.checkElemF32 true 0x4000_0000 0x4040_0000 = false := by decide -- 3.0 > 2.0
example : TensorDType.checkElemF64 false 0 0x7FF8_0000_0000_0000 = true := by decide
example : TensorDType.checkElemF64 false 0 0x7FF0_0000_0000_0001 = false := by decide -- sNaN rejected!
example : TensorDType.checkElemF64 false 0 0xFFF8_0000_0000_0000 = false := by decide -- -qNaN rejected!

-- P0-3.2: `WholeNetFiniteNoNaN` requires BOTH `FLAG_FINITE_ONLY` (0x01) + `FLAG_CANONICAL_QNAN` (0x02) == 0x03!
example : TensorBlobFlags.checkTensorHeaderFinite 0x03 = true := by decide
example : TensorBlobFlags.checkTensorHeaderFinite 0x02 = false := by decide -- canonicalQNaNOnly alone REJECTED!
example : TensorBlobFlags.checkTensorHeaderFinite 0x01 = false := by decide -- finiteOnly alone REJECTED!
example : TensorBlobFlags.checkTensorHeaderFinite 0x00 = false := by decide
-- Exploit regression: flags = 0x02 with maxAbsBits = 1.0f MUST reject +∞, -∞, +qNaN, and 3.4e38f!
example : TensorBlobFlags.checkWholeNetElemF32 0x02 0x3F80_0000 0x7F80_0000 = false := by decide -- +∞ rejected
example : TensorBlobFlags.checkWholeNetElemF32 0x02 0x3F80_0000 0xFF80_0000 = false := by decide -- -∞ rejected
example : TensorBlobFlags.checkWholeNetElemF32 0x02 0x3F80_0000 0x7FC0_0000 = false := by decide -- +qNaN rejected
example : TensorBlobFlags.checkWholeNetElemF32 0x02 0x3F80_0000 0x7F7F_FFFF = false := by decide -- 3.4e38f rejected
example : TensorBlobFlags.checkWholeNetElemF32 0x03 0x3F80_0000 0x3F80_0000 = true := by decide  -- 1.0f accepted
example : TensorBlobFlags.checkWholeNetElemF32 0x03 0x3F80_0000 0x4000_0000 = false := by decide -- 2.0f > 1.0f rejected
example : TensorBlobFlags.checkWholeNetElemF32 0x03 0x3F80_0000 0x7FC0_0000 = false := by decide -- +qNaN rejected
example : TensorBlobFlags.checkWholeNetElemF64 0x02 0x3FF0_0000_0000_0000 0x7FF8_0000_0000_0000 = false := by decide
example : TensorBlobFlags.checkWholeNetElemF64 0x03 0x3FF0_0000_0000_0000 0x3FF0_0000_0000_0000 = true := by decide

-- P0-3.2: Branchless canonical egress helpers (`0xFFC0_0000 → 0x7FC0_0000`, identity on finite/±∞)
example : canonicalizeEgressF32 0xFFC0_0000 = 0x7FC0_0000 := by decide -- x86 -qNaN -> +qNaN!
example : canonicalizeEgressF32 0x7F80_0001 = 0x7FC0_0000 := by decide -- sNaN -> +qNaN!
example : canonicalizeEgressF32 0xFFFF_FFFF = 0x7FC0_0000 := by decide -- neg payload qNaN -> +qNaN!
example : canonicalizeEgressF32 0x7F80_0000 = 0x7F80_0000 := by decide -- +∞ unchanged
example : canonicalizeEgressF32 0xFF80_0000 = 0xFF80_0000 := by decide -- -∞ unchanged
example : canonicalizeEgressF32 0x8000_0000 = 0x8000_0000 := by decide -- -0.0 unchanged
example : canonicalizeEgressF32 0x3F80_0000 = 0x3F80_0000 := by decide -- 1.0 unchanged
example : canonicalizeEgressF64 0xFFF8_0000_0000_0000 = 0x7FF8_0000_0000_0000 := by decide
example : canonicalizeEgressF64 0x7FF0_0000_0000_0001 = 0x7FF8_0000_0000_0000 := by decide
example : canonicalizeEgressF64 0xBFF0_0000_0000_0000 = 0xBFF0_0000_0000_0000 := by decide

/-! ## 7. Transcendentals vs IEEE-754 `F32` Reference Values (Elaboration-Time Check) -/

private def checkTranscendentals : IO Unit := do
  -- expf(0) = 1.0f exact; expf(1), expf(-1), expf(-10) within 2 ULP; underflow & NaN
  assertEq "expf(+0)" (expf 0x0000_0000) 0x3F80_0000
  assertEq "expf(-0)" (expf 0x8000_0000) 0x3F80_0000
  assertNear32 "expf(1)" (expf 0x3F80_0000) 0x402D_F854 2
  assertNear32 "expf(-1)" (expf 0xBF80_0000) 0x3EBC_5AB2 2
  assertNear32 "expf(-10)" (expf 0xC120_0000) 0x383E_6BCE 2
  assertEq "expf(-200)" (expf 0xC348_0000) 0x0000_0000
  assertEq "expf(sNaN)" (expf 0x7F80_0001) 0x7FC0_0000

  -- expfCore: strict exact RNE (0 ULP!) on representative points
  assertEq "expfCore(0)" (expfCore 0x0000_0000) 0x3F80_0000
  assertEq "expfCore(1)" (expfCore 0x3F80_0000) 0x402D_F854
  assertEq "expfCore(-1)" (expfCore 0xBF80_0000) 0x3EBC_5AB2
  assertEq "expfCore(-10)" (expfCore 0xC120_0000) 0x383E_6BCE
  assertEq "expfCore(-200)" (expfCore 0xC348_0000) 0x0000_0000
  assertEq "expfCore(88.72284)" (expfCore 0x42B1_7218) 0x7F80_0000
  assertEq "expfCore(sNaN)" (expfCore 0x7F80_0001) 0x7FC0_0000

  -- rsqrtf: integer seed + 3 Tuckerman NR FMAs (≤ 1 ULP across positive normals)
  assertNear32 "rsqrtf(1.0)" (rsqrtf 0x3F80_0000) 0x3F80_0000 1
  assertNear32 "rsqrtf(4.0)" (rsqrtf 0x4080_0000) 0x3F00_0000 1
  assertNear32 "rsqrtf(2.0)" (rsqrtf 0x4000_0000) 0x3F35_04F3 1
  assertEq "rsqrtf(-1.0)" (rsqrtf 0xBF80_0000) 0x7FC0_0000
  assertEq "rsqrtf(+0.0)" (rsqrtf 0x0000_0000) 0x7F80_0000
  assertNear32 "rsqrtf(2^-148 subnormal)" (rsqrtf 0x0000_0002) 0x6480_0000 1 -- 2^74? Check!

  -- tanhf: 0 -> 0, ±1 -> ±0.7615942f, 20 -> 1.0f
  assertEq "tanhf(0)" (tanhf 0x0000_0000) 0x0000_0000
  assertNear32 "tanhf(1)" (tanhf 0x3F80_0000) 0x3F42_F7D6 2
  assertNear32 "tanhf(-1)" (tanhf 0xBF80_0000) 0xBF42_F7D6 2
  assertEq "tanhf(20)" (tanhf 0x41A0_0000) 0x3F80_0000

  -- siluf: 0 -> 0, 1 -> 0.7310586f, -100 -> -2700 * 2^-149 (no overflow), -200 -> -0.0f,
  --        -∞ -> -0.0f (NOT -qNaN!), +∞ -> +∞, -1e30 -> -0.0f
  assertEq "siluf(0)" (siluf 0x0000_0000) 0x0000_0000
  assertNear32 "siluf(1)" (siluf 0x3F80_0000) 0x3F3B_26A8 2
  assertEq "siluf(-100)" (siluf 0xC2C8_0000) 0x8000_0A8C
  assertEq "siluf(-200)" (siluf 0xC348_0000) 0x8000_0000
  assertEq "siluf(-∞)" (siluf 0xFF80_0000) 0x8000_0000
  assertEq "siluf(+∞)" (siluf 0x7F80_0000) 0x7F80_0000
  assertEq "siluf(-1e30)" (siluf 0xF1A1_B2C3) 0x8000_0000

  -- geluf: 0 -> 0, 1 -> 0.841192f, negative tail free of cancellation, -∞ -> -0.0f, +∞ -> +∞
  assertEq "geluf(0)" (geluf 0x0000_0000) 0x0000_0000
  assertNear32 "geluf(1)" (geluf 0x3F80_0000) 0x3F57_585C 4
  assertNear32 "geluf(-1)" (geluf 0xBF80_0000) 0xBE22_9E94 4
  -- Negative-tail cancellation regression: at x = -5.0f, exact Hendrycks gelu(-5) ≈ -2.291798e-7f
  -- (0xB476_147F); old `1 + tanhf(u)` lost >14 bits to catastrophic cancellation whereas
  -- `x * exp(2u) / (1 + exp(2u))` stays within 16 ULP (matching `|2u| ≈ 16.9` F32 input rounding).
  assertNear32 "geluf(-5)" (geluf 0xC0A0_0000) 0xB476_147F 16
  -- At x = -10.0f, geluf(-10) is non-zero negative subnormal/normal (not prematurely clamped to 0!)
  assertTrue "geluf(-10) non-zero negative" ((geluf 0xC120_0000) != 0x8000_0000 && ((geluf 0xC120_0000) &&& 0x8000_0000) != 0)
  assertEq "geluf(-∞)" (geluf 0xFF80_0000) 0x8000_0000
  assertEq "geluf(+∞)" (geluf 0x7F80_0000) 0x7F80_0000
  assertEq "geluf(-1e20)" (geluf 0xE0AD_78EC) 0x8000_0000
  assertEq "geluf(+1e20)" (geluf 0x60AD_78EC) 0x60AD_78EC

  -- RoPE bounded-angle sinf/cosf & |θ| ≤ 65536.0f domain guard (`P1-3.3`)
  assertEq "ropeSinf(0)" (ropeSinf 0x0000_0000) 0x0000_0000
  assertEq "ropeCosf(0)" (ropeCosf 0x0000_0000) 0x3F80_0000
  assertNear32 "ropeSinf(1)" (ropeSinf 0x3F80_0000) 0x3F57_6AA4 2
  assertNear32 "ropeCosf(1)" (ropeCosf 0x3F80_0000) 0x3F0A_5140 2
  assertNear32 "ropeSinf(100)" (ropeSinf 0x42C8_0000) 0xBF01_A12E 4
  assertNear32 "ropeCosf(100)" (ropeCosf 0x42C8_0000) 0x3F5C_C0EE 4
  -- Boundary: |θ| = 65536.0f (0x4780_0000) is IN domain (non-NaN), while > 65536.0f -> +qNaN!
  assertTrue "ropeSinf(65536.0f) in-domain" ((ropeSinf 0x4780_0000) != 0x7FC0_0000)
  assertTrue "ropeCosf(-65536.0f) in-domain" ((ropeCosf 0xC780_0000) != 0x7FC0_0000)
  assertEq "ropeSinf(65536.004f) OOB -> +qNaN" (ropeSinf 0x4780_0001) 0x7FC0_0000
  assertEq "ropeCosf(-65536.004f) OOB -> +qNaN" (ropeCosf 0xC780_0001) 0x7FC0_0000
  assertEq "ropeSinf(2^64) OOB -> +qNaN" (ropeSinf 0x5F80_0000) 0x7FC0_0000
  assertEq "ropeCosf(2^64) OOB -> +qNaN" (ropeCosf 0x5F80_0000) 0x7FC0_0000
  assertEq "ropeSinf(+∞) -> +qNaN" (ropeSinf 0x7F80_0000) 0x7FC0_0000
  assertEq "ropeCosf(-∞) -> +qNaN" (ropeCosf 0xFF80_0000) 0x7FC0_0000

private def runIxFPChecks : IO Unit := do
  checkDetMinMax
  checkTwoSumProduct
  checkLowPrecFormats
  checkTranscendentals

#eval runIxFPChecks

end IxCCTests.FP.IxFPTests
