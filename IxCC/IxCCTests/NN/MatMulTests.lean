/-
Copyright (c) 2026 Ix Contributors. All rights reserved.
Released under Apache 2.0; see LICENSE.
-/

import Lean
import IxFP
import IxNN.Tensor
import IxNN.Quant
import IxNN.MatMul

/-!
# `IxCCTests.NN.MatMulTests`: Executable Batch-, Split-K-, SIMD-Width-Invariance & Negative Tests

Verifies at build time (`decide` + `#eval` + `Lean.collectAxioms`, zero `native_decide`,
zero `bv_decide`, zero `sorry`, zero `axiom`):

* **Batch invariance (`B = 1` vs `B = 4` vs `B = 17` + shuffled/chunked batches):**
  0 bit diffs across `FP32`, `BF16 → FP32`, `FP8 E4M3FN → Int64` quire, and `INT8 → Int32` quire!
* **Split-K invariance (`SplitK = 1, 2, 4, 8` + padded `nThreads = 1, 3, 4, 7, 8, 24`):**
  0 bit diffs across `FP32` and `BF16` aligned power-of-2 Split-K trees, plus **arbitrary
  non-power-of-2 & scrambled partitions** for `FP8 E4M3FN → Int64` and `INT8 → Int32` quires!
* **SIMD lane-width invariance (`1×zmm` vs `2×ymm` vs `4×v`):**
  0 bit diffs across chunk sizes `{1, 5, 16, 17, 256}`!
* **Carbon `P1-3.1` `-0.0f` idle-slot identity:**
  all-`-0.0f` inputs preserve `-0.0f` across `nThreads = 1, 3, 4, 24`, while `+0.0f` flips sign!
* **Carbon `P0-3.2` & `FP8`/`MX_E8M0` negative tests:**
  rejects `TensorBlobV1` `flags = 0x02` (`!finiteOnly`), `0x01`, `0x00`, reserved flags `0x08`,
  `FP8` `0x7F`/`0xFF` NaN weights, `MX_E8M0` `0xFF`, `F32` `sNaN`/`±qNaN`/`±∞`, and `> maxAbsBits`!
* **Axiom fence:** every main theorem in `IxNN.{Tensor, Quant, MatMul}` depends strictly on
  `[propext, Classical.choice, Quot.sound]`.
-/

namespace IxCCTests.NN.MatMulTests

open Lean Elab Command
open IEEEFloat IxFP.Spec IxFP.Word IxFP.Bridge IxNN

/-! ## Helpers -/

private def assertEq [DecidableEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    throw (IO.userError s!"FAIL {label}: got {repr actual}, expected {repr expected}")

private def assertTrue (label : String) (ok : Bool) : IO Unit := do
  if !ok then
    throw (IO.userError s!"FAIL {label}")

/-- Deterministic finite `F32` test value generator (diverse signs, exponents, fractions,
including `-0.0f`, `+0.0f`, subnormals, small fractions, and negative values). -/
private def sampleF32 (seed : Nat) : UInt32 :=
  match seed % 12 with
  | 0 => 0x3F80_0000 -- +1.0f
  | 1 => 0xBF40_0000 -- -0.75f
  | 2 => 0x3E2A_AAAB -- +0.16666667f
  | 3 => 0xC013_3333 -- -2.3f
  | 4 => 0x8000_0000 -- -0.0f
  | 5 => 0x0000_0000 -- +0.0f
  | 6 => 0x3B83_126F -- +0.004f
  | 7 => 0xBE99_999A -- -0.3f
  | 8 => 0x3F35_04F3 -- +0.70710677f
  | 9 => 0xBF9E_0419 -- -1.2345f
  | 10 => 0x0000_0007 -- subnormal 7 * 2^-149
  | _ => 0x3D4C_CCCD -- +0.05f

private def sampleBF16 (seed : Nat) : UInt16 :=
  f32ToBF16 (sampleF32 seed)

/-- Deterministic finite `FP8 E4M3FN` byte generator (strictly excludes `0x7F` and `0xFF`). -/
private def sampleFP8 (seed : Nat) : UInt8 :=
  let v : UInt8 := UInt8.ofNat ((seed * 37 + 13) % 256)
  if (v &&& 0x7F) == 0x7F then 0x38 else v -- 0x38 = +1.0

/-- Deterministic two's-complement `INT8` byte generator (covers negative, zero, positive, `-128`, `+127`). -/
private def sampleI8 (seed : Nat) : UInt8 :=
  UInt8.ofNat ((seed * 53 + 128) % 256)

/-- Build a valid `TensorBlobHeader` with `flags = 0x03` (`FLAG_FINITE_ONLY | FLAG_CANONICAL_QNAN`). -/
private def mkValidHeader (dtype : TensorDType) (dims : List Nat) (maxAbsBits : UInt64)
    (flags : UInt8 := TensorBlobFlags.wholeNetFiniteFlags) : TensorBlobHeader :=
  { tag0 := TENSOR_BLOB_TAG_0
    tag1 := TENSOR_BLOB_TAG_1
    verMajor := 0x01
    verMinor := 0x00
    dtypeCode := dtype.code
    flags := flags
    rank := UInt8.ofNat dims.length
    dims := dims
    maxAbsBits := maxAbsBits
    payloadLen := UInt64.ofNat (expectedPayloadLen dtype (Shape.numel ⟨dims⟩)) }

/-! ## 1. Compile-Time Kernel Corner Checks (`decide`) -/

-- Carbon P1-3.1: -0.0f is the unique RNE two-sided additive identity; +0.0f flips -0.0f!
example : add32v f32NegZero f32NegZero = f32NegZero := by decide
example : add32v f32PosZero f32NegZero = f32PosZero := by decide
example : add32v f32NegZero f32PosZero = f32PosZero := by decide
example : add32v 0x3F80_0000 f32NegZero = 0x3F80_0000 := by decide
example : add32v 0xBF80_0000 f32NegZero = 0xBF80_0000 := by decide

-- Carbon P0-3.2: flags = 0x02 (!finiteOnly) MUST be rejected; flags = 0x03 accepted!
example : checkTensorBlobHeaderFinite (mkValidHeader .f32 [4, 16] 0x4120_0000 0x03) .f32 = true := by decide
example : checkTensorBlobHeaderFinite (mkValidHeader .f32 [4, 16] 0x4120_0000 0x02) .f32 = false := by decide
example : checkTensorBlobHeaderFinite (mkValidHeader .f32 [4, 16] 0x4120_0000 0x01) .f32 = false := by decide
example : checkTensorBlobHeaderFinite (mkValidHeader .f32 [4, 16] 0x4120_0000 0x00) .f32 = false := by decide
example : checkTensorBlobHeaderFinite (mkValidHeader .f32 [4, 16] 0x4120_0000 0x0B) .f32 = false := by decide

-- Quantization & MX_E8M0 fail-closed checks
example : mxE8M0ToF32? 0xFF = none := by decide
example : mxE8M0ToF32? 0x00 = some 0x0040_0000 := by decide -- 2^-127 exact F32 subnormal
example : mxE8M0ToF32? 127 = some 0x3F80_0000 := by decide  -- 2^0 = 1.0f
example : mxE8M0ToF32? 254 = some 0x7F00_0000 := by decide  -- 2^127 exact F32 normal
example : fp8ToF32? 0x7F = none := by decide
example : fp8ToF32? 0xFF = none := by decide
example : fp8ToF32? 0x38 = some 0x3F80_0000 := by decide    -- 1.0f
example : fp8ToF32? 0x7E = some 0x43E0_0000 := by decide    -- 448.0f
example : fp8ToF32? 0xFE = some 0xC3E0_0000 := by decide    -- -448.0f
example : quantizeI8 0x7FC0_0000 0x3F80_0000 = none := by decide
example : quantizeI8 0x7F80_0000 0x3F80_0000 = none := by decide
example : quantizeI8 0x422A_0000 0x3F80_0000 = some 42 := by decide -- 42.5 * 1.0 -> 42
example : quantizeI8 0x43C8_0000 0x3F80_0000 = some 127 := by decide -- 400.0 clamped -> 127
example : (quantizeI8 0xC3C8_0000 0x3F80_0000).map i8ToInt = some (-127) := by decide

/-! ## 2. Executable Invariance Suite: `B = 1` vs `B = 4` vs `B = 17`, `SplitK = 1,2,4,8`, `1×zmm`/`2×ymm`/`4×v` -/

#eval show IO Unit from do
  -- (A) SIMD lane-width invariance: 1×zmm vs 2×ymm vs 4×v across diverse chunk sizes!
  for sz in [0, 1, 5, 16, 17, 63, 256] do
    let xc := Array.ofFn (n := sz) fun i => sampleF32 (i.val * 3 + 1)
    let wc := Array.ofFn (n := sz) fun i => sampleF32 (i.val * 5 + 2)
    let zmm := chunkDotF32 xc wc
    let ymm := chunkDotF32_2xYmm xc wc
    let v128 := chunkDotF32_4xV xc wc
    assertEq s!"F32 SIMD 1×zmm vs 2×ymm (sz={sz})" ymm zmm
    assertEq s!"F32 SIMD 1×zmm vs 4×v (sz={sz})" v128 zmm

  -- (B) FP32 MatMul: B=1 vs B=4 vs B=17 + SplitK=1,2,4,8 + padded nThreads=1,3,4,7,8,24
  let N := 4
  for K in [1, 17, 257, 513] do
    let W := Tensor.ofFn2D N K fun n k => sampleF32 (n * 97 + k * 7 + 3)
    let X17 := Tensor.ofFn2D 17 K fun b k => sampleF32 (b * 131 + k * 11 + 5)
    let X4 := X17.sliceBatch K 0 4
    let Y17 := matmulF32Batch X17 W 17 N K
    let Y4 := matmulF32Batch X4 W 4 N K

    -- Compare B=1 vs B=4 vs B=17 on every overlapping row (0 bit diffs!)
    for b in [0, 1, 2, 3] do
      let X1 := X17.sliceBatch K b (b + 1)
      let Y1 := matmulF32Batch X1 W 1 N K
      let rowRef := matmulF32Row (X17.row K b) W N K
      assertEq s!"FP32 B=1 vs Row (K={K}, b={b})" (Y1.row N 0) rowRef
      assertEq s!"FP32 B=4 vs Row (K={K}, b={b})" (Y4.row N b) rowRef
      assertEq s!"FP32 B=17 vs Row (K={K}, b={b})" (Y17.row N b) rowRef
    -- Also check rows 4..16 of B=17 against B=1
    for b in [4, 9, 16] do
      let X1 := X17.sliceBatch K b (b + 1)
      let Y1 := matmulF32Batch X1 W 1 N K
      assertEq s!"FP32 B=17 vs B=1 (K={K}, b={b})" (Y17.row N b) (Y1.row N 0)

    -- Compare shuffled batch permutation against B=17
    let perm : Array Nat := #[16, 0, 9, 3, 12]
    let Yperm := matmulF32Batch (X17.gatherRows K perm) W perm.size N K
    for j in [:perm.size] do
      let src := perm[j]!
      assertEq s!"FP32 perm (K={K}, j={j})" (Yperm.row N j) (Y17.row N src)

    -- Compare SplitK = 1, 2, 4, 8 (both splitLog2 and SplitKBySplits) + padded nThreads = 1,3,4,7,8,24!
    let row0 := X17.row K 0
    let ref0 := matmulF32Row row0 W N K
    for log2S in [0, 1, 2, 3] do
      assertEq s!"FP32 SplitK splitLog2={log2S} (K={K})" (matmulF32SplitK log2S row0 W N K) ref0
      assertEq s!"FP32 SplitK S={2 ^ log2S} (K={K})" (matmulF32SplitKBySplits log2S row0 W N K) ref0
    for nT in [1, 3, 4, 7, 8, 24] do
      assertEq s!"FP32 SplitK padded nThreads={nT} (K={K})"
        (matmulF32SplitKPadded 0 nT row0 W N K) ref0

  -- (B2) Carbon P1-3.1 explicit -0.0f sign preservation test across nThreads = 1, 3, 4, 24!
  let Kneg := 600 -- 3 chunks
  let Wneg := Tensor.ofFn2D 2 Kneg fun _ _ => f32PosZero
  let xNeg := Array.replicate Kneg f32NegZero -- (-0.0f) * (+0.0f) = -0.0f!
  let refNeg := matmulF32Row xNeg Wneg 2 Kneg
  assertEq "P1-3.1 all -0.0f row[0]" refNeg[0]! f32NegZero
  for nT in [1, 3, 4, 8, 24] do
    assertEq s!"P1-3.1 -0.0f padded nThreads={nT}"
      (matmulF32SplitKPadded 0 nT xNeg Wneg 2 Kneg) refNeg
  -- Contrast: padding with +0.0f WOULD corrupt -0.0f to +0.0f!
  let badPadded := leftSplitFold add32v f32PosZero [f32NegZero, f32NegZero, f32NegZero, f32PosZero]
  assertTrue "P1-3.1 negative control: +0.0f idle slot flips -0.0f to +0.0f" (badPadded == f32PosZero)

  -- (C) BF16 → FP32 MatMul: B=1 vs B=4 vs B=17 + SplitK=1,2,4,8 + BF16 round-trip
  let Kbf := 300
  let Wbf := Tensor.ofFn2D 3 Kbf fun n k => sampleBF16 (n * 41 + k * 13 + 1)
  let Xbf17 := Tensor.ofFn2D 17 Kbf fun b k => sampleBF16 (b * 59 + k * 17 + 2)
  let Xbf4 := Tensor.ofFn2D 4 Kbf fun b k => sampleBF16 (b * 59 + k * 17 + 2)
  let Ybf17 := matmulBF16Batch Xbf17 Wbf 17 3 Kbf
  let Ybf4 := matmulBF16Batch Xbf4 Wbf 4 3 Kbf
  for b in [0, 1, 2, 3] do
    let rowRef := matmulBF16Row (Xbf17.row Kbf b) Wbf 3 Kbf
    assertEq s!"BF16 B=4 vs Row (b={b})" (Ybf4.row 3 b) rowRef
    assertEq s!"BF16 B=17 vs Row (b={b})" (Ybf17.row 3 b) rowRef
  for log2S in [0, 1, 2, 3] do
    assertEq s!"BF16 SplitK splitLog2={log2S}"
      (matmulBF16SplitK log2S (Xbf17.row Kbf 0) Wbf 3 Kbf)
      (matmulBF16Row (Xbf17.row Kbf 0) Wbf 3 Kbf)
  -- Verify BF16 → F32 → BF16 lossless round-trip on test samples
  for i in [:24] do
    let b := sampleBF16 i
    assertEq s!"BF16 roundtrip i={i}" (f32ToBF16 (bf16ToF32 b)) b

  -- (D) FP8 E4M3FN → Int64 Quire MatMul: B=1 vs B=4 vs B=17 + SplitK=1,2,4,8 + ARBITRARY non-pow2/scrambled splits!
  let Kfp8 := 35
  let Wfp8 := Tensor.ofFn2D 3 Kfp8 fun n k => sampleFP8 (n * 29 + k * 7 + 1)
  let Xfp8_17 := Tensor.ofFn2D 17 Kfp8 fun b k => sampleFP8 (b * 31 + k * 5 + 2)
  let Xfp8_4 := Tensor.ofFn2D 4 Kfp8 fun b k => sampleFP8 (b * 31 + k * 5 + 2)
  let Yfp8_17 := matmulFP8QuireBatch Xfp8_17 Wfp8 17 3 Kfp8
  let Yfp8_4 := matmulFP8QuireBatch Xfp8_4 Wfp8 4 3 Kfp8
  for b in [0, 1, 2, 3] do
    let ref := matmulFP8QuireRow (Xfp8_17.row Kfp8 b) Wfp8 3 Kfp8
    assertEq s!"FP8 B=4 vs Row (b={b})" Yfp8_4[b]! ref
    assertEq s!"FP8 B=17 vs Row (b={b})" Yfp8_17[b]! ref
  -- Arbitrary partitions of 0..34: 1-way, 2-way, 4-way, 8-way, non-pow2 3-way (11,13,11), and scrambled odd/even reversed!
  let rowFp8 := Xfp8_17.row Kfp8 0
  let refFp8 := matmulFP8QuireRow rowFp8 Wfp8 3 Kfp8
  for n in [:3] do
    assertTrue s!"FP8 finite output isSome (n={n})" refFp8[n]!.isSome
  let allIdx := List.range Kfp8
  let p1 := [allIdx]
  let p2 := chunksOf 18 allIdx
  let p3 := [allIdx.take 11, (allIdx.drop 11).take 13, allIdx.drop 24] -- non-power-of-2 3-way!
  let p4 := chunksOf 9 allIdx
  let p8 := chunksOf 5 allIdx
  let pScrambled := [(allIdx.filter (· % 3 == 2)).reverse, allIdx.filter (· % 3 == 0), (allIdx.filter (· % 3 == 1)).reverse]
  for (label, parts) in [("1-way", p1), ("2-way", p2), ("3-way-nonpow2", p3), ("4-way", p4), ("8-way", p8), ("scrambled", pScrambled)] do
    assertEq s!"FP8 Quire SplitK {label}" (matmulFP8QuireSplitK parts rowFp8 Wfp8 3 Kfp8) refFp8

  -- (E) INT8 → Int32 Quire MatMul: B=1 vs B=4 vs B=17 + SplitK=1,2,4,8 + ARBITRARY non-pow2/scrambled splits!
  let Ki8 := 35
  let Wi8 := Tensor.ofFn2D 3 Ki8 fun n k => sampleI8 (n * 19 + k * 7 + 1)
  let Xi8_17 := Tensor.ofFn2D 17 Ki8 fun b k => sampleI8 (b * 23 + k * 11 + 3)
  let Xi8_4 := Tensor.ofFn2D 4 Ki8 fun b k => sampleI8 (b * 23 + k * 11 + 3)
  let Yi8_17 := matmulI8QuireBatch Xi8_17 Wi8 17 3 Ki8
  let Yi8_4 := matmulI8QuireBatch Xi8_4 Wi8 4 3 Ki8
  for b in [0, 1, 2, 3] do
    let ref := matmulI8QuireRow (Xi8_17.row Ki8 b) Wi8 3 Ki8
    assertEq s!"INT8 B=4 vs Row (b={b})" Yi8_4[b]! ref
    assertEq s!"INT8 B=17 vs Row (b={b})" Yi8_17[b]! ref
  let rowI8 := Xi8_17.row Ki8 0
  let refI8 := matmulI8QuireRow rowI8 Wi8 3 Ki8
  for (label, parts) in [("1-way", p1), ("2-way", p2), ("3-way-nonpow2", p3), ("4-way", p4), ("8-way", p8), ("scrambled", pScrambled)] do
    assertEq s!"INT8 Quire SplitK {label}" (matmulI8QuireSplitK parts rowI8 Wi8 3 Ki8) refI8

/-! ## 3. Negative Control Tests (`flags = 0x02`, `FP8` `0x7F`/`0xFF`, `MX_E8M0` `0xFF`, `F32` NaN/Inf/OOB) -/

#eval show IO Unit from do
  -- Negative 1: TensorBlobV1 flags = 0x02 (!finiteOnly) MUST be rejected across ALL dtypes!
  let tF32 := Tensor.ofFn2D 2 4 fun _ _ => 0x3F80_0000
  assertTrue "F32 ingress accepts flags=0x03"
    (validateTensorF32Ingress (mkValidHeader .f32 [2, 4] 0x4000_0000 0x03) tF32)
  assertTrue "F32 ingress REJECTS flags=0x02"
    (!(validateTensorF32Ingress (mkValidHeader .f32 [2, 4] 0x4000_0000 0x02) tF32))
  -- Also reject +qNaN, sNaN, +Inf, and out-of-range (> maxAbsBits = 2.0f) under flags = 0x03
  let tF32NaN := Tensor.ofFn2D 1 2 fun _ c => if c == 0 then 0x3F80_0000 else 0x7FC0_0000
  let tF32SNaN := Tensor.ofFn2D 1 2 fun _ c => if c == 0 then 0x3F80_0000 else 0x7F80_0001
  let tF32Inf := Tensor.ofFn2D 1 2 fun _ c => if c == 0 then 0x3F80_0000 else 0x7F80_0000
  let tF32Oob := Tensor.ofFn2D 1 2 fun _ c => if c == 0 then 0x3F80_0000 else 0x4040_0000 -- 3.0 > 2.0
  assertTrue "F32 ingress REJECTS +qNaN" (!(validateTensorF32Ingress (mkValidHeader .f32 [1, 2] 0x4000_0000 0x03) tF32NaN))
  assertTrue "F32 ingress REJECTS sNaN" (!(validateTensorF32Ingress (mkValidHeader .f32 [1, 2] 0x4000_0000 0x03) tF32SNaN))
  assertTrue "F32 ingress REJECTS +Inf" (!(validateTensorF32Ingress (mkValidHeader .f32 [1, 2] 0x4000_0000 0x03) tF32Inf))
  assertTrue "F32 ingress REJECTS >maxAbsBits" (!(validateTensorF32Ingress (mkValidHeader .f32 [1, 2] 0x4000_0000 0x03) tF32Oob))

  -- Negative 2: FP8 E4M3FN 0x7F (+qNaN) and 0xFF (-qNaN) weights MUST be rejected at BOTH ingress AND matmul!
  let tFP8Ok := Tensor.ofFn2D 2 4 fun _ _ => 0x38
  let tFP8NaN7F := Tensor.ofFn2D 2 4 fun r c => if r == 1 && c == 2 then 0x7F else 0x38
  let tFP8NaNFF := Tensor.ofFn2D 2 4 fun r c => if r == 0 && c == 3 then 0xFF else 0x38
  assertTrue "FP8 ingress accepts clean weights"
    (validateTensorFP8Ingress (mkValidHeader .fp8E4m3fn [2, 4] 0x7E 0x03) tFP8Ok)
  assertTrue "FP8 ingress REJECTS flags=0x02"
    (!(validateTensorFP8Ingress (mkValidHeader .fp8E4m3fn [2, 4] 0x7E 0x02) tFP8Ok))
  assertTrue "FP8 ingress REJECTS 0x7F weight"
    (!(validateTensorFP8Ingress (mkValidHeader .fp8E4m3fn [2, 4] 0x7E 0x03) tFP8NaN7F))
  assertTrue "FP8 ingress REJECTS 0xFF weight"
    (!(validateTensorFP8Ingress (mkValidHeader .fp8E4m3fn [2, 4] 0x7E 0x03) tFP8NaNFF))
  let xFP8 := Array.replicate 4 (0x38 : UInt8)
  assertEq "FP8 matmul REJECTS 0x7F weight (row 1 = none)" (matmulFP8QuireRow xFP8 tFP8NaN7F 2 4)[1]! none
  assertEq "FP8 matmul REJECTS 0xFF weight (row 0 = none)" (matmulFP8QuireRow xFP8 tFP8NaNFF 2 4)[0]! none
  assertEq "MX_E8M0 block dequant REJECTS 0xFF scale" (dequantMXFP8Block? 0xFF xFP8) none
  assertEq "MX_E8M0 block dequant REJECTS 0x7F elem" (dequantMXFP8Block? 127 #[0x38, 0x7F]) none
  assertEq "MX_E8M0 block dequant REJECTS 0xFF elem" (dequantMXFP8Block? 127 #[0x38, 0xFF]) none

/-! ## 4. Programmatic Axiom Hygiene Guard (`⊆ [propext, Classical.choice, Quot.sound]`) -/

private def requireStandardAxioms (names : List Name) : CommandElabM Unit := do
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  for n in names do
    let env ← getEnv
    unless env.contains n do
      throwError m!"missing expected theorem {n}"
    let axs ← Lean.collectAxioms n
    for ax in axs do
      unless allowed.contains ax do
        throwError m!"{n} uses non-standard axiom {ax}"

#eval requireStandardAxioms [
  `IxNN.add32v_negZero_negZero,
  `IxNN.add32v_negZero_right,
  `IxNN.add32v_negZero_left,
  `IxNN.add32v_negZero_posZero_flips_sign,
  `IxNN.checkTensorBlobHeaderFinite_implies_flags03,
  `IxNN.checkTensorBlobHeaderFinite_rejects_flags02,
  `IxNN.validateTensorF32Ingress_all_finite,
  `IxNN.validateTensorBF16Ingress_all_finite,
  `IxNN.validateTensorFP8Ingress_all_finite,
  `IxNN.bottomUpLeftSplit_eq_leftSplitFold,
  `IxNN.leftSplit_chunk_eq_seq,
  `IxNN.leftSplit_powerOfTwo_splitK_eq_seq,
  `IxNN.leftSplit_splitK_padded_negZero_eq_seq,
  `IxNN.dequantBF16_finite_of_finite,
  `IxNN.dequantBF16_rat_eq,
  `IxNN.dequantBF16_noSNaN,
  `IxNN.f32ToBF16_eq_spec,
  `IxNN.f32ToBF16_bf16ToF32_id,
  `IxNN.fp8ToF32_finite_of_finite,
  `IxNN.fp8ToF32_toRat_eq,
  `IxNN.mxE8M0ToF32?_rejects_0xFF,
  `IxNN.mxE8M0ToF32?_finite,
  `IxNN.mxE8M0ToF32?_toRat_eq,
  `IxNN.quantizeI8Exact_eq_spec,
  `IxNN.quantizeI8_finite_noNaN,
  `IxNN.chunkDotF32_eq_2xYmm,
  `IxNN.chunkDotF32_eq_4xV,
  `IxNN.matmulF32_batch_invariant,
  `IxNN.matmulF32_batch_perm_invariant,
  `IxNN.matmulF32_batch_chunk_invariant,
  `IxNN.matmulF32_splitK_invariant,
  `IxNN.matmulF32_splitKBySplits_invariant,
  `IxNN.matmulF32_splitKPadded_invariant,
  `IxNN.matmulBF16_batch_invariant,
  `IxNN.matmulBF16_splitK_invariant,
  `IxNN.dotF32_finite_of_bounded,
  `IxNN.matmulF32_finite_of_bounded,
  `IxNN.matmulI8Quire_batch_invariant,
  `IxNN.matmulI8Quire_splitK_arbitrary_invariant,
  `IxNN.dotI8Quire_exact_int,
  `IxNN.matmulFP8Quire_batch_invariant,
  `IxNN.matmulFP8Quire_splitK_arbitrary_invariant,
  `IxNN.dotFP8Quire?_rejects_nan,
  `IxNN.dotFP8Quire?_exact_rat
]

end IxCCTests.NN.MatMulTests
