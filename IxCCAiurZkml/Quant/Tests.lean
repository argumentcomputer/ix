import IxCCAiurZkml.Common
import IxCCAiurZkml.Quant.Int4W4A8
import IxCCAiurZkml.Quant.MxFp4NvFp4
import IxCCAiurZkml.Quant.BitNet158
import IxCCAiurZkml.Quant.MoeRouter
import Aiur.Artifact
import Aiur.Trace.Export

/-! # Track D Comprehensive Verification, AIR Budget & `.ixa` Export Suite (`IxCCAiurZkml.Quant.Tests`)

Compiles all 4 Track D Formal Aiur quantization & MoE routing modules (`Int4W4A8`, `MxFp4NvFp4`,
`BitNet158`, `MoeRouter`) via `Modules.prepareWithKey ZMod.val` + `Prepared.compileOptimized`,
checks exact static table parity (`Matches` runtime check), prints exact AIR column / constraint-degree /
lookup / table-row budgets and cells/MAC vs `0.6.0` `Fp8QuireLut` & `Int8Quire`, executes
comprehensive positive + adversarial negative controls, and optionally exports traced `.ixa`
and `.exec.ixa` artifacts via `--export-ixa <dir>` for Pure Protocol `v7` CPU proving and
Pure-Lean zero-FFI `stark-export verify-v7 --tamper-test` verification.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Quant.Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml
open IxCCAiurZkml.Quant

/-! ## Helpers -/

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) : Except String α → IO Unit
  | .error _ => pure ()
  | .ok _ => failIO s!"{label}: expected failure (negative control), but circuit ACCEPTED!"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failIO s!"{label}: got {repr actual}, expected {repr expected}"

private def fOfInt (z : Int) : F := (z : F)
private def fOfU8 (u : UInt8) : F := (u.toNat : F)

private def compileAndReport (label : String) (prog : Modules.Program F)
    (entries : List String) (expectedCore : Aiur.Program F) : IO (Modules.Prepared prog) := do
  let prep ← expectOk s!"prepare {label}" (Modules.prepareWithKey ZMod.val prog entries)
  if prep.environment.source.tables.tables != expectedCore.tables ||
     prep.environment.source.tables.maps != expectedCore.maps then
    failIO s!"{label}: prepared static tables/maps do not match verified coreTables!"
  let compiled ← expectOk s!"compileOptimized {label}" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  pure prep

/-- Export both a portable traced `Artifact.package` (`<name>.ixa`) and a concrete
`Artifact.execution` (`<name>.exec.ixa`) for single-entry Pure Protocol `v7` proving. -/
private def exportCircuitArtifacts (outDir : System.FilePath) (name : String)
    (prog : Modules.Program F) (entry : String) (args : List Nat)
    (hintEntries : Array (Execution.HintEntry F)) : IO Unit := do
  let prep ← expectOk s!"export prepare {name}" (Modules.prepareWithKey ZMod.val prog [entry])
  let execution ← expectOk s!"exportExecution {name}" prep.exportExecution
  let compiled ← expectOk s!"export compileOptimized {name}" (prep.compileOptimized {})
  let (execution, trace) ← expectOk s!"Trace.exportPlan {name}" <|
    Trace.exportPlan modulus ZMod.val compiled.circuit.inlined.program compiled.circuit.artifact execution
  let flatHints ← expectOk s!"prepareHints {name}" (execution.prepareHints hintEntries)
  let pkgBytes ← expectOk s!"Artifact.package {name}" <|
    Artifact.package execution modulus ZMod.val (some trace)
  let execBytes ← expectOk s!"Artifact.execution {name}" <|
    Artifact.execution execution modulus ZMod.val (some trace) args [] flatHints
  let pkgPath := outDir / s!"{name}.ixa"
  let execPath := outDir / s!"{name}.exec.ixa"
  Artifact.write pkgPath pkgBytes
  Artifact.write execPath execBytes
  let sys := compiled.circuit.system
  IO.println s!"  [EXPORT] {name}: entry={entry}, pkg={pkgBytes.size} B, exec={execBytes.size} B, hints={flatHints.size}, args={args.length}"
  IO.println s!"    {AirTotals.format name (airTotals sys)}"

/-! ## Suite 1: `Int4W4A8` (`256`-Row `2×INT4/Byte` LUT × `INT8`/`FP8`) -/

private def runInt4W4A8Tests (prep : Modules.Prepared Int4W4A8.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints (fun _ _ => .error .unavailable)
  let mut passed : Nat := 0

  -- 1. Exhaustive round-trip check over all 256 packed INT4 pairs (`[-8, 7] × [-8, 7]`)
  for b in List.range 256 do
    let lo := Int4W4A8.unpackInt4Lo b
    let hi := Int4W4A8.unpackInt4Hi b
    if lo < -8 || lo > 7 || hi < -8 || hi > 7 then
      failIO s!"Int4W4A8 unpack range failed at byte {b}"
    let repacked := Int4W4A8.packInt4Pair lo hi
    assertEq s!"Int4W4A8 pack/unpack round-trip byte {b}" repacked.toNat b
  passed := passed + 1

  -- 2. Boundary `mac2_i8` checks (`0x88 = (-8,-8)`, `0x77 = (+7,+7)`, `0x78 = (-8,+7)`)
  let bMinMin := Int4W4A8.packInt4Pair (-8) (-8) -- 0x88
  let bMaxMax := Int4W4A8.packInt4Pair 7 7       -- 0x77
  let bMinMax := Int4W4A8.packInt4Pair (-8) 7    -- 0x78
  assertEq "Int4W4A8 pack (-8,-8) == 0x88" bMinMin.toNat 0x88
  assertEq "Int4W4A8 pack (+7,+7) == 0x77" bMaxMax.toNat 0x77
  assertEq "Int4W4A8 pack (-8,+7) == 0x78" bMinMax.toNat 0x78
  let uNeg128 := Int4W4A8.encodeInt8Byte (-128) -- 0x80
  let uPos127 := Int4W4A8.encodeInt8Byte 127    -- 0x7F
  let (m1, _) ← expectOk "Int4W4A8 mac2_i8 (-8)*(-128)+(-8)*(-128)" <|
    prep.run "Int4W4A8::mac2_i8" [.field 0, .field (fOfU8 bMinMin), .field (fOfU8 uNeg128), .field (fOfU8 uNeg128)] 10000 hProv
  assertEq "Int4W4A8 mac2_i8 == +2048" m1 (.field (2048 : F))
  let (m2, _) ← expectOk "Int4W4A8 mac2_i8 (-8)*127 + 7*(-128)" <|
    prep.run "Int4W4A8::mac2_i8" [.field 0, .field (fOfU8 bMinMax), .field (fOfU8 uPos127), .field (fOfU8 uNeg128)] 10000 hProv
  assertEq "Int4W4A8 mac2_i8 == -1912" m2 (.field (fOfInt (-1912)))
  passed := passed + 2

  -- 3. Boundary `mac2_fp8` (`0x7E = +448`, `0xFE = -448`, `0x01 = 2^-9`, `0x80 = -0`)
  let fpMax : UInt8 := 0x7E
  let fpMin : UInt8 := 0xFE
  let fpSub : UInt8 := 0x01
  let fpNegZ : UInt8 := 0x80
  let expFp1 := (-8) * Int4W4A8.decodeE4M3FNScaled fpMin.toNat + 7 * Int4W4A8.decodeE4M3FNScaled fpMax.toNat
  let (mf1, _) ← expectOk "Int4W4A8 mac2_fp8 max/min finite" <|
    prep.run "Int4W4A8::mac2_fp8" [.field 0, .field (fOfU8 bMinMax), .field (fOfU8 fpMin), .field (fOfU8 fpMax)] 10000 hProv
  assertEq "Int4W4A8 mac2_fp8 max/min" mf1 (.field (fOfInt expFp1))
  let expFp2 := 7 * Int4W4A8.decodeE4M3FNScaled fpSub.toNat + 7 * Int4W4A8.decodeE4M3FNScaled fpNegZ.toNat
  let (mf2, _) ← expectOk "Int4W4A8 mac2_fp8 subnormal & -0" <|
    prep.run "Int4W4A8::mac2_fp8" [.field 0, .field (fOfU8 bMaxMax), .field (fOfU8 fpSub), .field (fOfU8 fpNegZ)] 10000 hProv
  assertEq "Int4W4A8 mac2_fp8 subnormal & -0" mf2 (.field (fOfInt expFp2))
  passed := passed + 2

  -- 4. Full 16-MAC `W4A8-INT8`, `W4A8-FP8`, `dot_tile16_w4_shared`, and Split-K associativity
  let ws : List UInt8 := [bMinMin, bMaxMax, bMinMax, Int4W4A8.packInt4Pair 0 (-1),
    Int4W4A8.packInt4Pair 3 (-4), Int4W4A8.packInt4Pair (-7) 6,
    Int4W4A8.packInt4Pair 5 (-2), Int4W4A8.packInt4Pair 1 (-8)]
  let asI8 : List UInt8 := [0x80, 0x7F, 0xFF, 0x00, 0x2A, 0x9D, 0x40, 0xC0,
    0x7F, 0x80, 0x03, 0xFB, 0x11, 0xED, 0x64, 0x9C]
  let asFp8 : List UInt8 := [0x38, 0xB8, 0x40, 0x01, 0x07, 0x7E, 0xFE, 0x00,
    0x80, 0x3C, 0xBC, 0x44, 0x20, 0xA0, 0x10, 0x90]
  let expI8 := Int4W4A8.w4a8DotI8Z ws asI8
  let expFp8 := Int4W4A8.w4a8DotFp8ScaledZ ws asFp8
  let wsV : SourceValue F := .tuple (ws.map fun u => .field (fOfU8 u))
  let aI8V : SourceValue F := .tuple (asI8.map fun u => .field (fOfU8 u))
  let aFp8V : SourceValue F := .tuple (asFp8.map fun u => .field (fOfU8 u))
  let (dI8, _) ← expectOk "Int4W4A8 dot_tile16_i8" <|
    prep.run "Int4W4A8::dot_tile16_i8" [.field 0, wsV, aI8V] 20000 hProv
  assertEq "Int4W4A8 dot_tile16_i8 exact Z" dI8 (.field (fOfInt expI8))
  let (vI8, _) ← expectOk "Int4W4A8 verify_dot_tile16_i8" <|
    prep.run "Int4W4A8::verify_dot_tile16_i8" [wsV, aI8V, .field (fOfInt expI8)] 20000 hProv
  assertEq "Int4W4A8 verify_dot_tile16_i8 == 1" vI8 (.field 1)
  let (vFp8, _) ← expectOk "Int4W4A8 verify_dot_tile16_fp8" <|
    prep.run "Int4W4A8::verify_dot_tile16_fp8" [wsV, aFp8V, .field (fOfInt expFp8)] 20000 hProv
  assertEq "Int4W4A8 verify_dot_tile16_fp8 == 1" vFp8 (.field 1)
  -- Shared-activation `dot_tile16_w4_shared` (0.5 lookups/MAC!)
  let preDecodedI8 : SourceValue F := .tuple (asI8.map fun u => .field (fOfInt (Int4W4A8.decodeInt8Byte u.toNat)))
  let (dShared, _) ← expectOk "Int4W4A8 dot_tile16_w4_shared" <|
    prep.run "Int4W4A8::dot_tile16_w4_shared" [.field 0, wsV, preDecodedI8] 20000 hProv
  assertEq "Int4W4A8 dot_tile16_w4_shared == dot_tile16_i8" dShared dI8
  -- Worst-case 16 × (-8) × (-128) = +16384 & Split-K associativity
  let allMinW : SourceValue F := .tuple (List.replicate 8 (.field (fOfU8 bMinMin)))
  let allMinA : SourceValue F := .tuple (List.replicate 16 (.field (fOfU8 uNeg128)))
  let (dMax, _) ← expectOk "Int4W4A8 worst-case tile16" <|
    prep.run "Int4W4A8::dot_tile16_i8" [.field 0, allMinW, allMinA] 20000 hProv
  assertEq "Int4W4A8 worst-case == 16384" dMax (.field (16384 : F))
  let (spFwd, _) ← expectOk "Int4W4A8 split-K fwd" <|
    prep.run "Int4W4A8::dot_tile16_i8" [dI8, allMinW, allMinA] 20000 hProv
  let (spRev, _) ← expectOk "Int4W4A8 split-K rev" <|
    prep.run "Int4W4A8::dot_tile16_i8" [dMax, wsV, aI8V] 20000 hProv
  assertEq "Int4W4A8 split-K associativity" spFwd spRev
  passed := passed + 6

  -- 5. Adversarial Negative Controls (MUST fail)
  expectErr "Int4W4A8 rejects weight byte 256" <|
    prep.run "Int4W4A8::mac2_i8" [.field 0, .field 256, .field 0, .field 0] 10000 hProv
  expectErr "Int4W4A8 rejects INT8 activation byte 256" <|
    prep.run "Int4W4A8::mac2_i8" [.field 0, .field 0, .field 256, .field 0] 10000 hProv
  expectErr "Int4W4A8 rejects FP8 +NaN (0x7F)" <|
    prep.run "Int4W4A8::mac2_fp8" [.field 0, .field 0, .field 0x7F, .field 0x38] 10000 hProv
  expectErr "Int4W4A8 rejects FP8 -NaN (0xFF)" <|
    prep.run "Int4W4A8::mac2_fp8" [.field 0, .field 0, .field 0x38, .field 0xFF] 10000 hProv
  expectErr "Int4W4A8 rejects FP8 NaN inside tile16" <|
    prep.run "Int4W4A8::verify_dot_tile16_fp8"
      [wsV, .tuple ((asFp8.set 11 0xFF).map fun u => .field (fOfU8 u)), .field (fOfInt expFp8)] 20000 hProv
  expectErr "Int4W4A8 rejects off-by-1 expected (INT8)" <|
    prep.run "Int4W4A8::verify_dot_tile16_i8" [wsV, aI8V, .field (fOfInt (expI8 + 1))] 20000 hProv
  expectErr "Int4W4A8 rejects off-by-1 expected (FP8)" <|
    prep.run "Int4W4A8::verify_dot_tile16_fp8" [wsV, aFp8V, .field (fOfInt (expFp8 - 1))] 20000 hProv
  passed := passed + 7

  pure passed

/-! ## Suite 2: `MxFp4NvFp4` (`OCP MXFP4` blk-32 `E8M0` + Blackwell `NVFP4` blk-16 `E4M3FN`) -/

private def runMxFp4NvFp4Tests (prep : Modules.Prepared MxFp4NvFp4.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints MxFp4NvFp4.hints
  let mut passed : Nat := 0

  -- 1. Cross-check all 16 `E2M1` nibble codes (`0..15`) against `IxFP.Spec.E2M1` (`{±0, ±0.5, ..., ±6}`)
  let expectedE2M1 : List Int := [0, 1, 2, 3, 4, 6, 8, 12, 0, -1, -2, -3, -4, -6, -8, -12]
  for n in List.range 16 do
    assertEq s!"E2M1 nibble {n} exact value×2" (MxFp4NvFp4.e2m1HalfScaled n) (expectedE2M1[n]?.getD 999)
  passed := passed + 1

  -- 2. Blackwell `NVFP4` (`blk 16`, `E4M3FN` block scales, quantum `2^-20`)
  -- Worst-case `0xFF` = (-6.0, -6.0) × `0xFF` = (-6.0, -6.0): 16 × 144 = 2304
  let nvWMax : List UInt8 := List.replicate 8 0xFF
  let nvAMax : List UInt8 := List.replicate 8 0xFF
  let (d16Max, _) ← expectOk "MxFp4NvFp4 e2m1_dot_block16 worst-case" <|
    prep.run "MxFp4NvFp4::e2m1_dot_block16"
      [.tuple (nvWMax.map fun u => .field (fOfU8 u)), .tuple (nvAMax.map fun u => .field (fOfU8 u))] 20000 hProv
  assertEq "e2m1_dot_block16 worst-case == 2304" d16Max (.field (2304 : F))
  let nvW : List UInt8 := [0x7F, 0x81, 0x35, 0xC2, 0x6E, 0x09, 0xA4, 0xBD]
  let nvA : List UInt8 := [0xF7, 0x18, 0x53, 0x2C, 0xE6, 0x90, 0x4A, 0xDB]
  let sw : UInt8 := 0x7E -- +448.0 (`229376 / 512`)
  let sa : UInt8 := 0xBE -- -1.75
  let expNv := MxFp4NvFp4.nvfp4BlockZ nvW nvA sw sa
  let nvWV : SourceValue F := .tuple (nvW.map fun u => .field (fOfU8 u))
  let nvAV : SourceValue F := .tuple (nvA.map fun u => .field (fOfU8 u))
  let (vNv, _) ← expectOk "NVFP4 verify_nvfp4_block16" <|
    prep.run "MxFp4NvFp4::verify_nvfp4_block16"
      [nvWV, nvAV, .field (fOfU8 sw), .field (fOfU8 sa), .field (fOfInt expNv)] 20000 hProv
  assertEq "NVFP4 verify_nvfp4_block16 == 1" vNv (.field 1)
  -- Chained 2-block Blackwell NVFP4 accumulation (max scale + subnormal scale)
  let sw2 : UInt8 := 0x01 -- min subnormal `2^-9`
  let sa2 : UInt8 := 0xFE -- -448.0
  let expNv2 := MxFp4NvFp4.nvfp4BlockZ nvWMax nvAMax sw2 sa2
  let (nvAcc1, _) ← expectOk "NVFP4 chained blk 0" <|
    prep.run "MxFp4NvFp4::nvfp4_block16"
      [.field 0, nvWV, nvAV, .field (fOfU8 sw), .field (fOfU8 sa)] 20000 hProv
  let (nvAcc2, _) ← expectOk "NVFP4 chained blk 1" <|
    prep.run "MxFp4NvFp4::nvfp4_block16"
      [nvAcc1, .tuple (nvWMax.map fun u => .field (fOfU8 u)), .tuple (nvAMax.map fun u => .field (fOfU8 u)),
       .field (fOfU8 sw2), .field (fOfU8 sa2)] 20000 hProv
  assertEq "NVFP4 2-block exact sum" nvAcc2 (.field (fOfInt (expNv + expNv2)))
  passed := passed + 4

  -- 3. `OCP MXFP4` (`blk 32`, `E8M0` scales rejecting `0xFF`, 2-limb base-`2^48` carry-flush!)
  let mxWPos : List UInt8 := List.replicate 16 0x77 -- all +6.0 (+12)
  let mxAPos : List UInt8 := List.replicate 16 0x77 -- all +6.0 (+12) => d32 = 32 * 144 = +4608
  let mxWNeg : List UInt8 := List.replicate 16 0xFF -- all -6.0 (-12)
  let mxWPosV : SourceValue F := .tuple (mxWPos.map fun u => .field (fOfU8 u))
  let mxAPosV : SourceValue F := .tuple (mxAPos.map fun u => .field (fOfU8 u))
  let mxWNegV : SourceValue F := .tuple (mxWNeg.map fun u => .field (fOfU8 u))
  -- Edge 1: `ew = 254, ea = 254, e_base = 460 => delta = 48` (MAX shift + MAX positive carry `+4608`!)
  let zPos := MxFp4NvFp4.mxfp4BlockShiftedZ mxWPos mxAPos 48
  let qPos := zPos.fdiv MxFp4NvFp4.limbRadix
  let rPos := zPos - MxFp4NvFp4.limbRadix * qPos
  assertEq "MXFP4 max positive carry == 4608" qPos 4608
  assertEq "MXFP4 max positive rem == 0" rPos 0
  let (vMx1, _) ← expectOk "MXFP4 verify_mxfp4_block32 delta=48 edge" <|
    prep.run "MxFp4NvFp4::verify_mxfp4_block32"
      [mxWPosV, mxAPosV, .field 254, .field 254, .field 460, .field (fOfInt rPos), .field (fOfInt qPos)] 50000 hProv
  assertEq "MXFP4 verify_mxfp4_block32 delta=48 == 1" vMx1 (.field 1)
  -- Edge 2: `ew = 0, ea = 0, e_base = 0 => delta = 0` (MIN exponent edge!)
  let mxWMix : List UInt8 := nvW ++ nvA
  let mxAMix : List UInt8 := nvA ++ nvW
  let zMix0 := MxFp4NvFp4.mxfp4BlockShiftedZ mxWMix mxAMix 0
  let qMix0 := zMix0.fdiv MxFp4NvFp4.limbRadix
  let rMix0 := zMix0 - MxFp4NvFp4.limbRadix * qMix0
  let (vMx0, _) ← expectOk "MXFP4 verify_mxfp4_block32 ew=0,ea=0,delta=0" <|
    prep.run "MxFp4NvFp4::verify_mxfp4_block32"
      [.tuple (mxWMix.map fun u => .field (fOfU8 u)), .tuple (mxAMix.map fun u => .field (fOfU8 u)),
       .field 0, .field 0, .field 0, .field (fOfInt rMix0), .field (fOfInt qMix0)] 50000 hProv
  assertEq "MXFP4 verify_mxfp4_block32 delta=0 == 1" vMx0 (.field 1)
  -- Edge 3: Chained 2-block positive + negative borrow across `2^48` (`ew=127, ea=127, e_base=206 => delta=48`)
  let (fl1, _) ← expectOk "MXFP4 chained blk 0 (positive carry)" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 127, .field 127, .field 206] 50000 hProv
  let (lo1F, hi1F) ← match fl1 with
    | .tuple [.field l, .field h] => pure (l, h)
    | _ => failIO "MXFP4 flush blk 0 unexpected tuple"
  -- Now add a negative block (`-4608 * 2^48`) plus a small odd shift (`delta = 24`) in blk 1 & blk 2!
  let (fl2, _) ← expectOk "MXFP4 chained blk 1 (mixed delta=24)" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field lo1F, .field hi1F, .tuple (mxWMix.map fun u => .field (fOfU8 u)),
       .tuple (mxAMix.map fun u => .field (fOfU8 u)), .field 115, .field 115, .field 206] 50000 hProv
  let (lo2F, hi2F) ← match fl2 with
    | .tuple [.field l, .field h] => pure (l, h)
    | _ => failIO "MXFP4 flush blk 1 unexpected tuple"
  let (fl3, _) ← expectOk "MXFP4 chained blk 2 (negative borrow delta=48)" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field lo2F, .field hi2F, mxWNegV, mxAPosV, .field 127, .field 127, .field 206] 50000 hProv
  let (lo3F, hi3F) ← match fl3 with
    | .tuple [.field l, .field h] => pure (l, h)
    | _ => failIO "MXFP4 flush blk 2 unexpected tuple"
  let expected3 :=
    MxFp4NvFp4.mxfp4BlockShiftedZ mxWPos mxAPos 48 +
    MxFp4NvFp4.mxfp4BlockShiftedZ mxWMix mxAMix 24 +
    MxFp4NvFp4.mxfp4BlockShiftedZ mxWNeg mxAPos 48
  let actual3 := MxFp4NvFp4.eval2Limb (decodeSigned lo3F) (decodeSigned hi3F)
  assertEq "MXFP4 3-block 2-limb exact Z equality" actual3 expected3
  passed := passed + 3

  -- 4. Adversarial Negative Controls (MUST fail)
  expectErr "MXFP4 rejects E8M0 ew = 0xFF (255)" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 255, .field 127, .field 340] 50000 hProv
  expectErr "MXFP4 rejects E8M0 ea = 0xFF (255)" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 127, .field 255, .field 340] 50000 hProv
  expectErr "MXFP4 rejects shift delta = 49" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 127, .field 127, .field 205] 50000 hProv
  expectErr "MXFP4 rejects negative shift delta = -1" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 127, .field 127, .field 255] 50000 hProv
  expectErr "NVFP4 rejects E4M3FN +NaN scale sw = 0x7F" <|
    prep.run "MxFp4NvFp4::nvfp4_block16"
      [.field 0, nvWV, nvAV, .field 0x7F, .field 0x38] 20000 hProv
  expectErr "NVFP4 rejects E4M3FN -NaN scale sa = 0xFF" <|
    prep.run "MxFp4NvFp4::nvfp4_block16"
      [.field 0, nvWV, nvAV, .field 0x38, .field 0xFF] 20000 hProv
  expectErr "MXFP4 rejects E2M1 byte 256" <|
    prep.run "MxFp4NvFp4::e2m1_dot_block16"
      [.tuple ((nvW.map fun u => .field (fOfU8 u)).set 3 (.field 256)), nvAV] 20000 hProv
  -- Dishonest `"mxfp4.flush"` hint returning forged `new_lo`/`carry` MUST fail!
  let dishonestFlush : HintDispatcher F := fun ch key =>
    match ch, key with
    | "mxfp4.flush", _ => .ok (.tuple [.field 1, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0, .field 18])
    | _, _ => .error .unavailable
  expectErr "MXFP4 rejects dishonest mxfp4.flush hint" <|
    prep.run "MxFp4NvFp4::mxfp4_block32_flush"
      [.field 0, .field 0, mxWPosV, mxAPosV, .field 127, .field 127, .field 206] 50000
      (prep.environment.source.checkedHints dishonestFlush)
  expectErr "NVFP4 rejects off-by-1 expected" <|
    prep.run "MxFp4NvFp4::verify_nvfp4_block16"
      [nvWV, nvAV, .field (fOfU8 sw), .field (fOfU8 sa), .field (fOfInt (expNv + 1))] 20000 hProv
  passed := passed + 9

  pure passed

/-! ## Suite 3: `BitNet158` (`243`-Row 5-Trit/Byte LUT + 3-Lane Goldilocks Kronecker Packing) -/

private def runBitNet158Tests (prep : Modules.Prepared BitNet158.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints BitNet158.hints
  let mut passed : Nat := 0

  -- 1. Exhaustive round-trip over ALL 243 valid 5-trit bytes (`0..242`)
  for b in List.range 243 do
    let t0 := BitNet158.unpackTrit b 0
    let t1 := BitNet158.unpackTrit b 1
    let t2 := BitNet158.unpackTrit b 2
    let t3 := BitNet158.unpackTrit b 3
    let t4 := BitNet158.unpackTrit b 4
    assertEq s!"BitNet158 packTrits5 round-trip {b}" (BitNet158.packTrits5 t0 t1 t2 t3 t4).toNat b
  assertEq "BitNet158 byte 0 == all -1" (BitNet158.packTrits5 (-1) (-1) (-1) (-1) (-1)).toNat 0
  assertEq "BitNet158 byte 121 == all 0" (BitNet158.packTrits5 0 0 0 0 0).toNat 121
  assertEq "BitNet158 byte 242 == all +1" (BitNet158.packTrits5 1 1 1 1 1).toNat 242
  passed := passed + 1

  -- 2. Checked 5-trit × 3-lane `verify_tile5_checked` (15 MACs with in-circuit INT8 packing)
  let wb5 := BitNet158.packTrits5 1 (-1) 0 1 (-1)
  let a0_5 : List UInt8 := [0x80, 0x7F, 0xFF, 0x2A, 0xC0] -- [-128, 127, -1, 42, -64]
  let a1_5 : List UInt8 := [0x7F, 0x80, 0x01, 0x9C, 0x7F] -- [127, -128, 1, -100, 127]
  let a2_5 : List UInt8 := [0x00, 0xFF, 0x80, 0x7F, 0x80] -- [0, -1, -128, 127, -128]
  let d0_5 := BitNet158.bitnetDotZ [wb5] a0_5
  let d1_5 := BitNet158.bitnetDotZ [wb5] a1_5
  let d2_5 := BitNet158.bitnetDotZ [wb5] a2_5
  let (vt5, _) ← expectOk "BitNet158 verify_tile5_checked" <|
    prep.run "BitNet158::verify_tile5_checked"
      [.field (fOfU8 wb5),
       .tuple (a0_5.map fun u => .field (fOfU8 u)),
       .tuple (a1_5.map fun u => .field (fOfU8 u)),
       .tuple (a2_5.map fun u => .field (fOfU8 u)),
       .field (fOfInt d0_5), .field (fOfInt d1_5), .field (fOfInt d2_5)] 30000 hProv
  assertEq "BitNet158 verify_tile5_checked == 1" vt5 (.field 1)
  passed := passed + 1

  -- 3. 45-MAC `verify_tile15_packed3` (ONLY 3 weight lookups!) with opposite-sign stress test
  let ws3 : List UInt8 := [UInt8.ofNat 242, UInt8.ofNat 0, wb5] -- all +1, all -1, mixed
  let a0_15 : List UInt8 := List.replicate 5 0x80 ++ List.replicate 5 0x7F ++ a0_5 -- strongly negative!
  let a1_15 : List UInt8 := List.replicate 5 0x7F ++ List.replicate 5 0x80 ++ a1_5 -- strongly positive!
  let a2_15 : List UInt8 := List.replicate 5 0x80 ++ List.replicate 5 0x7F ++ a2_5 -- strongly negative!
  let pack15 (l0 l1 l2 : List UInt8) : List F :=
    (List.range 15).map fun i =>
      fOfInt (BitNet158.pack3LanesZ
        (BitNet158.decodeInt8Byte (l0[i]?.getD 0).toNat)
        (BitNet158.decodeInt8Byte (l1[i]?.getD 0).toNat)
        (BitNet158.decodeInt8Byte (l2[i]?.getD 0).toNat))
  let p15 := pack15 a0_15 a1_15 a2_15
  let exp0 := BitNet158.bitnetDotZ ws3 a0_15
  let exp1 := BitNet158.bitnetDotZ ws3 a1_15
  let exp2 := BitNet158.bitnetDotZ ws3 a2_15
  let (vt15, _) ← expectOk "BitNet158 verify_tile15_packed3 (45 MACs)" <|
    prep.run "BitNet158::verify_tile15_packed3"
      [.tuple (ws3.map fun u => .field (fOfU8 u)),
       .tuple (p15.map Value.field),
       .field (fOfInt exp0), .field (fOfInt exp1), .field (fOfInt exp2)] 30000 hProv
  assertEq "BitNet158 verify_tile15_packed3 == 1" vt15 (.field 1)
  -- Chained 3-tile (`K = 45`, `135` MACs across 3 Kronecker lanes) → `extract_lanes3`
  let (acc1, _) ← expectOk "BitNet158 chained tile 0" <|
    prep.run "BitNet158::dot_tile15_packed3"
      [.field 0, .tuple (ws3.map fun u => .field (fOfU8 u)), .tuple (p15.map Value.field)] 20000 hProv
  let (acc2, _) ← expectOk "BitNet158 chained tile 1" <|
    prep.run "BitNet158::dot_tile15_packed3"
      [acc1, .tuple (ws3.map fun u => .field (fOfU8 u)), .tuple (p15.map Value.field)] 20000 hProv
  let (acc3, _) ← expectOk "BitNet158 chained tile 2" <|
    prep.run "BitNet158::dot_tile15_packed3"
      [acc2, .tuple (ws3.map fun u => .field (fOfU8 u)), .tuple (p15.map Value.field)] 20000 hProv
  let (ext3, _) ← expectOk "BitNet158 extract_lanes3 (K=45, 135 MACs)" <|
    prep.run "BitNet158::extract_lanes3" [acc3] 20000 hProv
  assertEq "BitNet158 chained 3-tile zero-carry-collision extraction" ext3
    (.tuple [.field (fOfInt (3 * exp0)), .field (fOfInt (3 * exp1)), .field (fOfInt (3 * exp2))])
  passed := passed + 2

  -- 4. Adversarial Negative Controls: ALL 13 invalid trit bytes `243..255` MUST be rejected fail-closed!
  let zeros5 : SourceValue F := .tuple (List.replicate 5 (.field 0))
  for badB in List.range 13 do
    let b := 243 + badB
    expectErr s!"BitNet158 rejects invalid trit byte {b}" <|
      prep.run "BitNet158::dot_tile5_packed3" [.field 0, .field (b : F), zeros5] 10000 hProv
  expectErr "BitNet158 rejects byte 256" <|
    prep.run "BitNet158::dot_tile5_packed3" [.field 0, .field 256, zeros5] 10000 hProv
  -- Dishonest `"bitnet.lanes3"` hint (forging u5 limb = 32 or wrong lane) MUST fail!
  let dishonestLanes : HintDispatcher F := fun ch key =>
    match ch, key with
    | "bitnet.lanes3", _ => .ok (.tuple [.field 0, .field 0, .field 32, .field 0, .field 0, .field 0, .field 0, .field 0, .field 0])
    | _, _ => .error .unavailable
  expectErr "BitNet158 rejects dishonest bitnet.lanes3 hint (u5=32)" <|
    prep.run "BitNet158::extract_lanes3" [acc1] 20000 (prep.environment.source.checkedHints dishonestLanes)
  expectErr "BitNet158 rejects wrong lane output in verify_tile15_packed3" <|
    prep.run "BitNet158::verify_tile15_packed3"
      [.tuple (ws3.map fun u => .field (fOfU8 u)),
       .tuple (p15.map Value.field),
       .field (fOfInt exp0), .field (fOfInt (exp1 + 1)), .field (fOfInt exp2)] 30000 hProv
  passed := passed + 16

  pure passed

/-! ## Suite 4: `MoeRouter` (`2/8` Mixtral + `8/128` Qwen3-30B-A3B / DeepSeek Top-`k` Routing) -/

private def runMoeRouterTests (prep : Modules.Prepared MoeRouter.program) : IO Nat := do
  let hProv := prep.environment.source.checkedHints MoeRouter.hints
  let mut passed : Nat := 0

  -- 1. Positive `2/8` Mixtral routing (active experts `5` & `2`, bound to distinct commitment slots)
  let scores8 : List Nat := [120, 450, 880, 300, 50, 950, 880, 10]
  let slots8 : List F := (List.range 8).map fun j => ((10001 + 97 * j : Nat) : F)
  let sc8V : SourceValue F := .tuple (scores8.map fun n => .field (n : F))
  let sl8V : SourceValue F := .tuple (slots8.map Value.field)
  -- Active experts: rank 0 = expert 5 (score 950), rank 1 = expert 2 (score 880, tied with expert 6!)
  let (ok2, _) ← expectOk "MoeRouter verify_moe_top2_of_8 (tie-safe)" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V,
       .tuple [.field 5, .field 2],
       .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  assertEq "MoeRouter verify_moe_top2_of_8 == 1" ok2 (.field 1)
  passed := passed + 1

  -- 2. Positive FULL `8/128` Qwen3-30B-A3B / DeepSeek streaming routing (`16` chunks × `8` experts + header)
  -- Scattered 8 active experts with strictly highest scores:
  let active8 : List (Nat × Nat) := [
    (117, 65000), (42, 61200), (7, 58000), (127, 54321),
    (0, 50000), (88, 47500), (63, 44000), (19, 41000)
  ]
  let score128 (j : Nat) : Nat :=
    match active8.find? (fun p => p.1 == j) with
    | some (_, sc) => sc
    | none => (j * 293 + 17) % 40000 -- strictly < 41000
  let slot128 (j : Nat) : F := ((700001 + 131 * j : Nat) : F)
  let ids8V : SourceValue F := .tuple (active8.map fun p => .field (p.1 : F))
  let actSc8V : SourceValue F := .tuple (active8.map fun p => .field (p.2 : F))
  let actSl8V : SourceValue F := .tuple (active8.map fun p => .field (slot128 p.1))
  let weights8 : List Nat := [3200, 2800, 2400, 2100, 1800, 1500, 1384, 1200] -- sum == 16384!
  assertEq "MoeRouter 8/128 weight sum == 16384" (MoeRouter.natSum weights8) 16384
  let mut countsV : SourceValue F := .tuple (List.replicate 8 (.field 0))
  for chunk in List.range 16 do
    let base := chunk * 8
    let cScores : SourceValue F := .tuple ((List.range 8).map fun off => .field (Nat.cast (score128 (base + off))))
    let cSlots : SourceValue F := .tuple ((List.range 8).map fun off => .field (slot128 (base + off)))
    let (nextC, _) ← expectOk s!"MoeRouter 8/128 scan_chunk8_top8 chunk {chunk}" <|
      prep.run "MoeRouter::scan_chunk8_top8"
        [.field (base : F), cScores, cSlots, ids8V, actSc8V, actSl8V, countsV] 80000 hProv
    countsV := nextC
  assertEq "MoeRouter 8/128 final counts == all 1s" countsV (.tuple (List.replicate 8 (.field 1)))
  let (hdrOk, _) ← expectOk "MoeRouter 8/128 verify_moe_top8_header" <|
    prep.run "MoeRouter::verify_moe_top8_header"
      [actSc8V, .tuple (weights8.map fun w => .field (w : F)), countsV] 50000 hProv
  assertEq "MoeRouter 8/128 header == 1" hdrOk (.field 1)
  passed := passed + 1

  -- 3. Adversarial Negative Controls (MUST fail!)
  -- Neg 1: Duplicate expert ID `[5, 5]`
  expectErr "MoeRouter rejects duplicate expert ID [5, 5]" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 5, .field 5], .tuple [.field 950, .field 950],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[5]?.getD 0)],
       .tuple [.field 8192, .field 8192]] 50000 hProv
  -- Neg 2: Dishonest non-top-k selection (picks `[2, 1]` = 880, 450, omitting expert 5 = 950!)
  expectErr "MoeRouter rejects dishonest non-top-k selection [2, 1]" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 2, .field 1], .tuple [.field 880, .field 450],
       .tuple [.field (slots8[2]?.getD 0), .field (slots8[1]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  -- Neg 3: Unsorted active scores (`[880, 950]`)
  expectErr "MoeRouter rejects unsorted active scores [880, 950]" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 2, .field 5], .tuple [.field 880, .field 950],
       .tuple [.field (slots8[2]?.getD 0), .field (slots8[5]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  -- Neg 4: Forged expert commitment slot (`slots[5] + 1`)
  expectErr "MoeRouter rejects forged expert commitment slot" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 5, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field ((slots8[5]?.getD 0) + 1), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  -- Neg 5: Unnormalized weights (`10000 + 6383 = 16383 ≠ 16384`)
  expectErr "MoeRouter rejects unnormalized weights (sum=16383)" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 5, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6383]] 50000 hProv
  -- Neg 6: Non-monotonic weights (`6384, 10000`)
  expectErr "MoeRouter rejects non-monotonic weights [6384, 10000]" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 5, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 6384, .field 10000]] 50000 hProv
  -- Neg 7: Out-of-bounds expert ID (`id0 = 8`)
  expectErr "MoeRouter rejects out-of-bounds expert ID 8" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 8, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  -- Neg 8: Out-of-range score `65536`
  expectErr "MoeRouter rejects out-of-range score 65536" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [.tuple ((scores8.set 0 65536).map fun n => .field (n : F)), sl8V,
       .tuple [.field 5, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000 hProv
  -- Neg 9: Dishonest `"moe.match2"` hint returning `[1, 1]` on expert 5
  let dishonestMatch2 : HintDispatcher F := fun ch key =>
    match ch, key with
    | "moe.match2", .tuple [.field eid, _, _] =>
      if eid == 5 then .ok (.tuple [.field 1, .field 1])
      else MoeRouter.hints (fun _ _ => .error .unavailable) ch key
    | _, _ => MoeRouter.hints (fun _ _ => .error .unavailable) ch key
  expectErr "MoeRouter rejects dishonest moe.match2 hint [1, 1]" <|
    prep.run "MoeRouter::verify_moe_top2_of_8"
      [sc8V, sl8V, .tuple [.field 5, .field 2], .tuple [.field 950, .field 880],
       .tuple [.field (slots8[5]?.getD 0), .field (slots8[2]?.getD 0)],
       .tuple [.field 10000, .field 6384]] 50000
      (prep.environment.source.checkedHints dishonestMatch2)
  -- Neg 10: `8/128` header rejects missed/duplicate count `[1,1,1,1,1,1,1,0]`
  expectErr "MoeRouter 8/128 header rejects missed expert count 0" <|
    prep.run "MoeRouter::verify_moe_top8_header"
      [actSc8V, .tuple (weights8.map fun w => .field (w : F)),
       .tuple [.field 1, .field 1, .field 1, .field 1, .field 1, .field 1, .field 1, .field 0]] 50000 hProv
  -- Neg 11: `8/128` header rejects unnormalized weight sum (`16385`)
  expectErr "MoeRouter 8/128 header rejects weight sum 16385" <|
    prep.run "MoeRouter::verify_moe_top8_header"
      [actSc8V, .tuple ((weights8.set 0 3201).map fun w => .field (w : F)), countsV] 50000 hProv
  passed := passed + 11

  pure passed

/-! ## `.ixa` + `.exec.ixa` Artifact Exporter for CPU Pure-`v7` & Pure-Lean `verify-v7` -/

private def exportAllArtifacts (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir
  IO.println s!"=== Exporting Track D Traced `.ixa` & `.exec.ixa` Artifacts to {outDir} ==="

  -- 1. `int4_w4a8_i8`: 16-MAC checked W4A8-INT8 (`verify_dot_tile16_i8`)
  let ws4 : List UInt8 := [0x88, 0x77, 0x78, Int4W4A8.packInt4Pair 0 (-1),
    Int4W4A8.packInt4Pair 3 (-4), Int4W4A8.packInt4Pair (-7) 6,
    Int4W4A8.packInt4Pair 5 (-2), Int4W4A8.packInt4Pair 1 (-8)]
  let asI8 : List UInt8 := [0x80, 0x7F, 0xFF, 0x00, 0x2A, 0x9D, 0x40, 0xC0,
    0x7F, 0x80, 0x03, 0xFB, 0x11, 0xED, 0x64, 0x9C]
  let expI8F : F := fOfInt (Int4W4A8.w4a8DotI8Z ws4 asI8)
  let argsI8 : List Nat := (ws4.map UInt8.toNat) ++ (asI8.map UInt8.toNat) ++ [expI8F.val]
  exportCircuitArtifacts outDir "int4_w4a8_i8" Int4W4A8.program "Int4W4A8::verify_dot_tile16_i8" argsI8 #[]

  -- 2. `int4_w4a8_fp8`: 16-MAC checked W4A8-FP8 (`verify_dot_tile16_fp8`)
  let asFp8 : List UInt8 := [0x38, 0xB8, 0x40, 0x01, 0x07, 0x7E, 0xFE, 0x00,
    0x80, 0x3C, 0xBC, 0x44, 0x20, 0xA0, 0x10, 0x90]
  let expFp8F : F := fOfInt (Int4W4A8.w4a8DotFp8ScaledZ ws4 asFp8)
  let argsFp8 : List Nat := (ws4.map UInt8.toNat) ++ (asFp8.map UInt8.toNat) ++ [expFp8F.val]
  exportCircuitArtifacts outDir "int4_w4a8_fp8" Int4W4A8.program "Int4W4A8::verify_dot_tile16_fp8" argsFp8 #[]

  -- 3. `nvfp4_block16`: Blackwell NVFP4 (`verify_nvfp4_block16`, 16 MACs + E4M3FN scales)
  let nvW : List UInt8 := [0x7F, 0x81, 0x35, 0xC2, 0x6E, 0x09, 0xA4, 0xBD]
  let nvA : List UInt8 := [0xF7, 0x18, 0x53, 0x2C, 0xE6, 0x90, 0x4A, 0xDB]
  let sw : UInt8 := 0x7E
  let sa : UInt8 := 0xBE
  let expNvF : F := fOfInt (MxFp4NvFp4.nvfp4BlockZ nvW nvA sw sa)
  let argsNv : List Nat := (nvW.map UInt8.toNat) ++ (nvA.map UInt8.toNat) ++ [sw.toNat, sa.toNat, expNvF.val]
  exportCircuitArtifacts outDir "nvfp4_block16" MxFp4NvFp4.program "MxFp4NvFp4::verify_nvfp4_block16" argsNv #[]

  -- 4. `mxfp4_block32`: OCP MXFP4 (`verify_mxfp4_block32`, 32 MACs + E8M0 + 2-limb flush hint!)
  let mxW : List UInt8 := nvW ++ nvA
  let mxA : List UInt8 := nvA ++ nvW
  let ew : Nat := 140
  let ea : Nat := 130
  let eBase : Nat := 230 -- delta = 40
  let zMx := MxFp4NvFp4.mxfp4BlockShiftedZ mxW mxA 40
  let qMx := zMx.fdiv MxFp4NvFp4.limbRadix
  let rMx := zMx - MxFp4NvFp4.limbRadix * qMx
  let rawMxF : F := fOfInt zMx
  let remNat := rMx.toNat
  let cOffNat := (qMx + 4609).toNat
  let mxHintOut : Execution.DataValue F := .array .field [
    .field ((remNat % 256 : Nat) : F),
    .field (((remNat / 256) % 256 : Nat) : F),
    .field (((remNat / 65536) % 256 : Nat) : F),
    .field (((remNat / 16777216) % 256 : Nat) : F),
    .field (((remNat / 4294967296) % 256 : Nat) : F),
    .field (((remNat / 1099511627776) % 256 : Nat) : F),
    .field ((cOffNat % 256 : Nat) : F),
    .field ((cOffNat / 256 : Nat) : F)
  ]
  let mxHints : Array (Execution.HintEntry F) := #[
    ⟨.array .field 8, .field rawMxF, mxHintOut, "mxfp4.flush"⟩
  ]
  let argsMx : List Nat := (mxW.map UInt8.toNat) ++ (mxA.map UInt8.toNat) ++
    [ew, ea, eBase, (fOfInt rMx).val, (fOfInt qMx).val]
  exportCircuitArtifacts outDir "mxfp4_block32" MxFp4NvFp4.program "MxFp4NvFp4::verify_mxfp4_block32" argsMx mxHints

  -- 5. `bitnet158_tile15`: BitNet b1.58 45-MAC 3-lane Kronecker (`verify_tile15_packed3`, 3 lookups!)
  let wb5 := BitNet158.packTrits5 1 (-1) 0 1 (-1)
  let ws3 : List UInt8 := [UInt8.ofNat 242, UInt8.ofNat 0, wb5]
  let a0_5 : List UInt8 := [0x80, 0x7F, 0xFF, 0x2A, 0xC0]
  let a1_5 : List UInt8 := [0x7F, 0x80, 0x01, 0x9C, 0x7F]
  let a2_5 : List UInt8 := [0x00, 0xFF, 0x80, 0x7F, 0x80]
  let a0_15 : List UInt8 := List.replicate 5 0x80 ++ List.replicate 5 0x7F ++ a0_5
  let a1_15 : List UInt8 := List.replicate 5 0x7F ++ List.replicate 5 0x80 ++ a1_5
  let a2_15 : List UInt8 := List.replicate 5 0x80 ++ List.replicate 5 0x7F ++ a2_5
  let p15 : List F := (List.range 15).map fun i =>
    fOfInt (BitNet158.pack3LanesZ
      (BitNet158.decodeInt8Byte (a0_15[i]?.getD 0).toNat)
      (BitNet158.decodeInt8Byte (a1_15[i]?.getD 0).toNat)
      (BitNet158.decodeInt8Byte (a2_15[i]?.getD 0).toNat))
  let bn0 := BitNet158.bitnetDotZ ws3 a0_15
  let bn1 := BitNet158.bitnetDotZ ws3 a1_15
  let bn2 := BitNet158.bitnetDotZ ws3 a2_15
  let accPackedF : F := fOfInt (BitNet158.pack3LanesZ bn0 bn1 bn2)
  let biasedNat : Nat := (accPackedF + (BitNet158.totalBiasNat : F)).val
  let u0 := biasedNat % BitNet158.laneStrideNat
  let u1 := (biasedNat / BitNet158.laneStrideNat) % BitNet158.laneStrideNat
  let u2 := biasedNat / BitNet158.laneStride2Nat
  let bnHintOut : Execution.DataValue F := .array .field [
    .field ((u0 % 256 : Nat) : F), .field (((u0 / 256) % 256 : Nat) : F), .field ((u0 / 65536 : Nat) : F),
    .field ((u1 % 256 : Nat) : F), .field (((u1 / 256) % 256 : Nat) : F), .field ((u1 / 65536 : Nat) : F),
    .field ((u2 % 256 : Nat) : F), .field (((u2 / 256) % 256 : Nat) : F), .field ((u2 / 65536 : Nat) : F)
  ]
  let bnHints : Array (Execution.HintEntry F) := #[
    ⟨.array .field 9, .field accPackedF, bnHintOut, "bitnet.lanes3"⟩
  ]
  let argsBn : List Nat := (ws3.map UInt8.toNat) ++ (p15.map ZMod.val) ++
    [(fOfInt bn0).val, (fOfInt bn1).val, (fOfInt bn2).val]
  exportCircuitArtifacts outDir "bitnet158_tile15" BitNet158.program "BitNet158::verify_tile15_packed3" argsBn bnHints

  -- 6. `moe_router_top2_of_8`: Sparse MoE Top-2/8 (`verify_moe_top2_of_8`)
  let scores8 : List Nat := [120, 450, 880, 300, 50, 950, 880, 10]
  let slots8 : List Nat := (List.range 8).map fun j => 10001 + 97 * j
  let id0 : Nat := 5
  let id1 : Nat := 2
  let as0 : Nat := 950
  let as1 : Nat := 880
  let w0 : Nat := 10000
  let w1 : Nat := 6384
  let mkU16Hint (n : Nat) : Execution.HintEntry F :=
    ⟨.array .field 2, .field (n : F),
     .array .field [.field ((n % 256 : Nat) : F), .field ((n / 256 : Nat) : F)], "moe.u16"⟩
  let u16Vals : List Nat :=
    [as0, as1, as0 - as1, w0, w1, w0 - w1] ++ scores8 ++
    ((List.range 8).map fun j =>
      if j == id0 || j == id1 then 0 else as1 - (scores8[j]?.getD 0))
  let match2Hints : List (Execution.HintEntry F) :=
    (List.range 8).map fun j =>
      let b0 : F := if j == id0 then 1 else 0
      let b1 : F := if j == id1 then 1 else 0
      ⟨.array .field 2, .tuple [.field (j : F), .field (id0 : F), .field (id1 : F)],
       .array .field [.field b0, .field b1], "moe.match2"⟩
  let moeHints : Array (Execution.HintEntry F) :=
    (u16Vals.map mkU16Hint ++ match2Hints).toArray
  let argsMoe : List Nat := scores8 ++ slots8 ++
    [id0, id1, as0, as1, slots8[id0]?.getD 0, slots8[id1]?.getD 0, w0, w1]
  exportCircuitArtifacts outDir "moe_router_top2_of_8" MoeRouter.program "MoeRouter::verify_moe_top2_of_8" argsMoe moeHints

/-! ## Entrypoint -/

def runAll (args : List String) : IO Unit := do
  IO.println "=== Track D: Modern Low-Bit Quantization, BitNet b1.58 & MoE Routing AIR Suite ==="
  let pInt4 ← compileAndReport "Int4W4A8" Int4W4A8.program Int4W4A8.publicEntries Int4W4A8.coreTables
  let pMx   ← compileAndReport "MxFp4NvFp4" MxFp4NvFp4.program MxFp4NvFp4.publicEntries MxFp4NvFp4.coreTables
  let pBn   ← compileAndReport "BitNet158" BitNet158.program BitNet158.publicEntries BitNet158.coreTables
  let pMoe  ← compileAndReport "MoeRouter" MoeRouter.program MoeRouter.publicEntries MoeRouter.coreTables

  IO.println "=== Running Positive & Adversarial Negative Control Tests ==="
  let n1 ← runInt4W4A8Tests pInt4
  IO.println s!"[PASS] Int4W4A8:   {n1} checks (positive + adversarial negative controls)"
  let n2 ← runMxFp4NvFp4Tests pMx
  IO.println s!"[PASS] MxFp4NvFp4: {n2} checks (positive + adversarial negative controls)"
  let n3 ← runBitNet158Tests pBn
  IO.println s!"[PASS] BitNet158:  {n3} checks (positive + 13 invalid trit bytes + dishonest hint)"
  let n4 ← runMoeRouterTests pMoe
  IO.println s!"[PASS] MoeRouter:  {n4} checks (2/8 + 8/128 streaming + 11 adversarial negative controls)"
  IO.println s!"=== ALL {n1 + n2 + n3 + n4} TRACK D QUANTIZATION & MOE TESTS PASSED ==="

  -- Optional `--export-ixa <dir>`
  let rec findExportDir : List String → Option String
    | "--export-ixa" :: dir :: _ => some dir
    | _ :: rest => findExportDir rest
    | [] => none
  if let some dir := findExportDir args then
    exportAllArtifacts (System.FilePath.mk dir)

end IxCCAiurZkml.Quant.Tests

def main (args : List String) : IO Unit := IxCCAiurZkml.Quant.Tests.runAll args
