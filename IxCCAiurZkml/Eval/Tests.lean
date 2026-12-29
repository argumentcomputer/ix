import IxCCAiurZkml.Eval.ZkLlmPotEval
import IxCCAiurZkml.Eval.VeriLoRaDelta
import IxCCAiurZkml.Float.Fp32Spec
import IxCCAiurZkml.Float.Fp32TypedHints

/-! # Executable Test Suite & Negative Controls: `zkLLMPoT` + `VeriLoRA` + `Fp32TypedHints`

Compiles and reports exact `AirTotals` for:
1. `ZkLlmPotEval` (commit-then-challenge private-weight eval + `Hollow-LLM` defense),
2. `VeriLoRaDelta` (chained rank-16 LoRA delta $y = W_0 x + \frac{\alpha}{16} B(A x)$),
3. `Fp32TypedHints` (10 fixed-arity `"fp.round.*"` sub-channels, bit-exact to `Fp32Spec`),
and runs full positive tests and adversarial negative controls across all three circuits.
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Eval.Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open IxCCAiurZkml.Eval.ZkLlmPotEval
open IxCCAiurZkml.Eval.VeriLoRaDelta
open IxCCAiurZkml.Float
open IxCCAiurZkml.Float.Fp32Spec
open IxCCAiurZkml.Float.Fp32TypedHints

private def failIO {α : Type} (msg : String) : IO α :=
  throw (IO.userError s!"[FAIL] {msg}")

private def expectOk {α : Type} (label : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => failIO s!"{label}: unexpected error: {e}"

private def expectErr {α : Type} (label : String) : Except String α → IO Unit
  | .error _ => pure ()
  | .ok _ => failIO s!"{label}: expected REJECT (negative control), but circuit ACCEPTED!"

private def assertEq {α : Type} [BEq α] [Repr α] (label : String) (actual expected : α) : IO Unit := do
  if actual != expected then
    failIO s!"{label}: got {repr actual}, expected {repr expected}"

private def toS8Byte (z : Int) : Nat :=
  if 0 ≤ z then z.toNat % 256 else (256 - (-z).toNat % 256) % 256

private def bytesVal (bs : List Nat) : SourceValue F :=
  .tuple (bs.map fun b => .field (b : F))

private def compileAndReport (label : String) (prog : Modules.Program F)
    (entries : List String) : IO (Modules.Prepared prog) := do
  let prep ← expectOk s!"prepare {label}" (Modules.prepareWithKey ZMod.val prog entries)
  let compiled ← expectOk s!"compileOptimized {label}" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  pure prep

/-! ## Suite A: `ZkLlmPotEval` (`Hollow-LLM`-Resistant Private-Weight Eval) -/

private def runPotTests : IO Nat := do
  let prep ← compileAndReport "ZkLlmPotEval" ZkLlmPotEval.program ZkLlmPotEval.publicEntries
  let hProv := prep.environment.source.checkedHints ZkLlmPotEval.hints
  let mut passed : Nat := 0

  -- Honest private 4-class linear head (`d_in = 8`, clearly separated classes 0, 1, 2, 3)
  let w0Z : List Int := [ 20,  18,  -5,  -4,  -6,  -3,  -4,  -5]
  let w1Z : List Int := [ -5,  -4,  22,  19,  -4,  -5,  -6,  -3]
  let w2Z : List Int := [ -6,  -3,  -5,  -4,  21,  20,  -5,  -4]
  let w3Z : List Int := [ -4,  -5,  -6,  -3,  -5,  -4,  23,  18]
  let bZ  : List Int := [  4,   2,   3,   5]
  let w0 := w0Z.map toS8Byte; let w1 := w1Z.map toS8Byte
  let w2 := w2Z.map toS8Byte; let w3 := w3Z.map toS8Byte
  let b  := bZ.map toS8Byte
  -- Auditor held-out challenge batch (4 prompts targeting classes 0, 1, 2, 3)
  let x0Z : List Int := [ 28,  26,  -2,  -1,  -3,  -2,  -1,  -2]
  let x1Z : List Int := [ -2,  -1,  27,  25,  -2,  -3,  -1,  -2]
  let x2Z : List Int := [ -3,  -2,  -1,  -2,  26,  25,  -2,  -1]
  let x3Z : List Int := [ -1,  -2,  -3,  -2,  -1,  -2,  25,  26]
  let x0 := x0Z.map toS8Byte; let x1 := x1Z.map toS8Byte
  let x2 := x2Z.map toS8Byte; let x3 := x3Z.map toS8Byte
  let ys : List Nat := [0, 1, 2, 3]
  let chalW : F := 314159265
  let chalP : F := 271828182
  let cW := ZkLlmPotEval.polyHorner chalW ((w0 ++ w1 ++ w2 ++ w3 ++ b).map fun a => (a : F))
  let hEval := ZkLlmPotEval.polyHorner chalP ((x0 ++ x1 ++ x2 ++ x3 ++ ys).map fun a => (a : F))
  let l0 := sampleSqLoss (sampleLogits w0Z w1Z w2Z w3Z 4 2 3 5 x0Z) 0
  let l1 := sampleSqLoss (sampleLogits w0Z w1Z w2Z w3Z 4 2 3 5 x1Z) 1
  let l2 := sampleSqLoss (sampleLogits w0Z w1Z w2Z w3Z 4 2 3 5 x2Z) 2
  let l3 := sampleSqLoss (sampleLogits w0Z w1Z w2Z w3Z 4 2 3 5 x3Z) 3
  let totLoss := (l0 + l1 + l2 + l3).toNat
  let energy := (sumSqInt w0Z + sumSqInt w1Z + sumSqInt w2Z + sumSqInt w3Z).toNat
  IO.println s!"  [ZkLlmPotEval spec] totLoss={totLoss}, energy={energy}"

  let honestArgs (cWArg hEvalArg maxLossArg minCorrArg minEnArg : F)
      (w0A w1A w2A w3A bA : List Nat) (ysA : List Nat) (cfA : List F) : List (SourceValue F) :=
    [.field cWArg, .field chalW, .field hEvalArg, .field chalP,
     .field maxLossArg, .field minCorrArg, .field minEnArg,
     bytesVal w0A, bytesVal w1A, bytesVal w2A, bytesVal w3A, bytesVal bA,
     bytesVal x0, bytesVal x1, bytesVal x2, bytesVal x3, bytesVal ysA,
     .tuple (cfA.map Value.field)]

  -- 1. POSITIVE: Honest committed private weights pass 4/4 accuracy, loss <= totLoss, energy >= energy
  let (resPot, _) ← expectOk "ZkLlmPotEval honest 4/4 pass" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cW hEval (totLoss : F) 4 (energy : F) w0 w1 w2 w3 b ys [1, 1, 1, 1])
      100000 hProv
  assertEq "ZkLlmPotEval return == 1" resPot (.field 1)
  passed := passed + 1

  -- 2. NEGATIVE: Wrong model commitment `c_w`
  expectErr "ZkLlmPotEval tampered c_w" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs (cW + 1) hEval (totLoss : F) 4 (energy : F) w0 w1 w2 w3 b ys [1, 1, 1, 1])
      100000 hProv

  -- 3. NEGATIVE: Wrong auditor held-out prompt digest `h_eval`
  expectErr "ZkLlmPotEval tampered h_eval" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cW (hEval + 1) (totLoss : F) 4 (energy : F) w0 w1 w2 w3 b ys [1, 1, 1, 1])
      100000 hProv

  -- 4. NEGATIVE: `Hollow-LLM` all-zero weights (`W = 0, b = 0`) rejected by energy floor AND accuracy!
  let z8 := List.replicate 8 (0 : Nat)
  let z4 := List.replicate 4 (0 : Nat)
  let cWHollow := ZkLlmPotEval.polyHorner chalW ((z8 ++ z8 ++ z8 ++ z8 ++ z4).map fun a => (a : F))
  expectErr "ZkLlmPotEval Hollow-LLM zero weights (energy floor)" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cWHollow hEval (100000000 : F) 0 1 z8 z8 z8 z8 z4 ys [0, 0, 0, 0])
      100000 hProv
  expectErr "ZkLlmPotEval Hollow-LLM zero weights (accuracy >= 1)" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cWHollow hEval (100000000 : F) 1 0 z8 z8 z8 z8 z4 ys [1, 0, 0, 0])
      100000 hProv

  -- 5. NEGATIVE: Loss exceeds `max_total_loss` (`totLoss - 1`)
  expectErr "ZkLlmPotEval loss exceeds ceiling" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cW hEval ((totLoss - 1 : Nat) : F) 4 (energy : F) w0 w1 w2 w3 b ys [1, 1, 1, 1])
      100000 hProv

  -- 6. NEGATIVE: Overstated `claimed_correct = 1` on a wrong target class (`ys = [1, 1, 2, 3]`)
  let wrongYs : List Nat := [1, 1, 2, 3]
  let hEvalWrong := ZkLlmPotEval.polyHorner chalP ((x0 ++ x1 ++ x2 ++ x3 ++ wrongYs).map fun a => (a : F))
  expectErr "ZkLlmPotEval overstated claimed_correct on misclassified sample" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cW hEvalWrong (100000000 : F) 4 (energy : F) w0 w1 w2 w3 b wrongYs [1, 1, 1, 1])
      100000 hProv

  -- 7. NEGATIVE: Invalid target class `y = 4`
  let badClassYs : List Nat := [4, 1, 2, 3]
  let hEvalBadCls := ZkLlmPotEval.polyHorner chalP ((x0 ++ x1 ++ x2 ++ x3 ++ badClassYs).map fun a => (a : F))
  expectErr "ZkLlmPotEval invalid target class y = 4" <|
    prep.run "ZkLlmPotEval::verify_zkllmpot_eval"
      (honestArgs cW hEvalBadCls (100000000 : F) 0 (energy : F) w0 w1 w2 w3 b badClassYs [0, 0, 0, 0])
      100000 hProv
  passed := passed + 7
  pure passed

/-! ## Suite B: `VeriLoRaDelta` (Rank-16 Chained LoRA Adapter Delta) -/

private def runLoRaTests : IO Nat := do
  let prep ← compileAndReport "VeriLoRaDelta" VeriLoRaDelta.program VeriLoRaDelta.publicEntries
  let hProv := prep.environment.source.checkedHints VeriLoRaDelta.hints
  let mut passed : Nat := 0

  -- Construct deterministic rank-16 (`r = 16`, `d_in = 8, d_out = 4`) base + LoRA matrices
  let mkRow (seed len : Nat) : List Int :=
    (List.range len).map fun j => (((seed * 17 + j * 11 + 5) % 41 : Nat) : Int) - 20
  let w0Z : List (List Int) := (List.range 4).map fun i => mkRow (i + 1) 8
  let aZ  : List (List Int) := (List.range 16).map fun k => mkRow (k + 10) 8
  let bZ  : List (List Int) := (List.range 4).map fun i => mkRow (i + 40) 16
  let xZ  : List Int := [12, -9, 15, -7, 8, -14, 6, 11]
  let alphaN : Nat := 32  -- standard LoRA alpha = 32, r = 16 -> alpha / r = 2
  -- Verify pure chained == dense merged equivalence
  let yChained := floorDivR 16 (chainedLoraNumerator 16 (alphaN : Int) w0Z bZ aZ xZ)
  let yDense   := floorDivR 16 (denseLoraNumerator 8 16 (alphaN : Int) w0Z bZ aZ xZ)
  assertEq "VeriLoRA chained == dense merged" yChained yDense
  IO.println s!"  [VeriLoRaDelta spec] r=16 alpha=32 y_out={repr yChained}"

  let w0B : List (List Nat) := w0Z.map (·.map toS8Byte)
  let aB  : List (List Nat) := aZ.map (·.map toS8Byte)
  let bB  : List (List Nat) := bZ.map (·.map toS8Byte)
  let xB  : List Nat := xZ.map toS8Byte
  let chal : F := 987654321
  let cW0 := hornerFold 0 chal (w0B.flatten.map fun (a : Nat) => (a : F))
  let cAB := hornerFold 0 chal ((aB.flatten ++ bB.flatten).map fun (a : Nat) => (a : F))
  let mkArgs (cw0Arg cabArg alphaArg : F) (xArg : List Nat) (yArg : List Int) : List (SourceValue F) :=
    [.field cw0Arg, .field cabArg, .field chal, .field alphaArg,
     bytesVal xArg, .tuple (yArg.map fun (z : Int) => .field (z : F))] ++
    w0B.map bytesVal ++ aB.map bytesVal ++ bB.map bytesVal

  -- 1. POSITIVE: Full rank-16 `VeriLoRaDelta::verify_verilora_delta` ACCEPT
  let (resLora, _) ← expectOk "VeriLoRaDelta honest r=16 chained delta" <|
    prep.run "VeriLoRaDelta::verify_verilora_delta"
      (mkArgs cW0 cAB (alphaN : F) xB yChained) 100000 hProv
  assertEq "VeriLoRaDelta return == 1" resLora (.field 1)
  passed := passed + 1

  -- 2. NEGATIVE: Tampered base commitment `c_w0`
  expectErr "VeriLoRaDelta tampered c_w0" <|
    prep.run "VeriLoRaDelta::verify_verilora_delta"
      (mkArgs (cW0 + 1) cAB (alphaN : F) xB yChained) 100000 hProv

  -- 3. NEGATIVE: Tampered adapter commitment `c_ab`
  expectErr "VeriLoRaDelta tampered c_ab" <|
    prep.run "VeriLoRaDelta::verify_verilora_delta"
      (mkArgs cW0 (cAB + 1) (alphaN : F) xB yChained) 100000 hProv

  -- 4. NEGATIVE: Tampered output `y_out[0] + 1`
  let badY := (yChained[0]! + 1) :: yChained.drop 1
  expectErr "VeriLoRaDelta tampered y_out" <|
    prep.run "VeriLoRaDelta::verify_verilora_delta"
      (mkArgs cW0 cAB (alphaN : F) xB badY) 100000 hProv

  -- 5. NEGATIVE: Out-of-range `alpha = 256`
  expectErr "VeriLoRaDelta out-of-range alpha = 256" <|
    prep.run "VeriLoRaDelta::verify_verilora_delta"
      (mkArgs cW0 cAB 256 xB yChained) 100000 hProv

  -- 6. NEGATIVE: Dishonest `"lora.div16"` hint returning `rem = 16` (`>= 16`)
  let dishonestDiv16 : HintDispatcher F := fun ch key =>
    match ch, key with
    | "lora.div16", .field shifted =>
      let n := shifted.val
      let q := n / 16 - 1
      .ok (.tuple [.field ((q % 256 : Nat) : F), .field (((q / 256) % 256 : Nat) : F),
                   .field (((q / 65536) % 256 : Nat) : F), .field (((q / 16777216) % 256 : Nat) : F),
                   .field (((q / 4294967296) % 256 : Nat) : F), .field ((n % 16 + 16 : Nat) : F)])
    | _, _ => VeriLoRaDelta.hints (fun _ _ => .error .unavailable) ch key
  expectErr "VeriLoRaDelta dishonest lora.div16 hint (rem >= 16)" <|
    prep.run "VeriLoRaDelta::check_div16" [.field 1000, .field 62] 20000
      (prep.environment.source.checkedHints dishonestDiv16)
  passed := passed + 5
  pure passed

/-! ## Suite C: `Fp32TypedHints` (10 Fixed-Arity `"fp.round.*"` Sub-Channels) -/

private def runFp32TypedTests : IO Nat := do
  let prep ← compileAndReport "Fp32TypedHints" Fp32TypedHints.program Fp32TypedHints.publicEntries
  let hProv := prep.environment.source.checkedHints Fp32TypedHints.hints
  let mut passed : Nat := 0

  -- Confirm compile-time fixed-arity channel audit
  assertEq "Fp32TypedHints allHintSitesFixedArity" Fp32TypedHints.allHintSitesFixedArity true

  -- 1. POSITIVE: Bit-exact `fp32_mul` parity with `fp32MulRneSpec` (normal, subnormal, ties, signed zero, overflow)
  let mulCases : List (UInt32 × UInt32) := [
    (0x3FC00000, 0x40200000), -- 1.5 * 2.5 = 3.75
    (0xBF800000, 0x40400000), -- -1.0 * 3.0 = -3.0
    (0x00000001, 0x3F000000), -- min subnormal * 0.5 -> +0.0 (tie to even)
    (0x00000003, 0x3F000000), -- 3*min_sub * 0.5 -> 2*min_sub (tie to even!)
    (0x80000000, 0x3F800000), -- -0.0 * 1.0 = -0.0
    (0x7F7FFFFF, 0x40000000)  -- FLT_MAX * 2.0 = +Inf
  ]
  for (a, b) in mulCases do
    let exp := fp32MulRneSpec a b
    let (res, _) ← expectOk s!"fp32_mul({a}, {b})" <|
      prep.run "Fp32TypedHints::fp32_mul" [.field (a.toNat : F), .field (b.toNat : F)] 50000 hProv
    assertEq s!"fp32_mul({a}, {b}) == spec" res (.field (exp.toNat : F))
  passed := passed + 1

  -- 2. POSITIVE: Bit-exact `fp32_add` parity with `fp32AddRneSpec`
  let addCases : List (UInt32 × UInt32) := [
    (0x3F800000, 0x40000000), -- 1.0 + 2.0 = 3.0
    (0x3F800000, 0xBF800000), -- 1.0 + (-1.0) = +0.0
    (0x80000000, 0x80000000), -- -0.0 + -0.0 = -0.0
    (0x3F800000, 0x33800000), -- 1.0 + 2^-24 -> tie to even = 1.0
    (0x3F800001, 0x33800000), -- (1+2^-23) + 2^-24 -> tie to even = 1+2^-22
    (0x007FFFFF, 0x00000001)  -- max subnormal + min subnormal = min normal
  ]
  for (a, b) in addCases do
    let exp := fp32AddRneSpec a b
    let (res, _) ← expectOk s!"fp32_add({a}, {b})" <|
      prep.run "Fp32TypedHints::fp32_add" [.field (a.toNat : F), .field (b.toNat : F)] 50000 hProv
    assertEq s!"fp32_add({a}, {b}) == spec" res (.field (exp.toNat : F))
  passed := passed + 1

  -- 3. POSITIVE: Bit-exact `fp32_fma` parity with `fp32FmaRneSpec` (incl. non-double-rounded FMA!)
  let fmaCases : List (UInt32 × UInt32 × UInt32) := [
    (0x3FC00000, 0x40200000, 0x3E800000), -- 1.5 * 2.5 + 0.25 = 4.0
    (0x3F800001, 0x3F800001, 0xBF800002), -- exact cancellation exposing 48-bit product tail!
    (0x00000001, 0x00000001, 0x3F800000)  -- tiny subnormal product + 1.0
  ]
  for (a, b, c) in fmaCases do
    let exp := fp32FmaRneSpec a b c
    let (res, _) ← expectOk s!"fp32_fma({a}, {b}, {c})" <|
      prep.run "Fp32TypedHints::fp32_fma"
        [.field (a.toNat : F), .field (b.toNat : F), .field (c.toNat : F)] 50000 hProv
    assertEq s!"fp32_fma({a}, {b}, {c}) == spec" res (.field (exp.toNat : F))
  passed := passed + 1

  -- 4. NEGATIVE CONTROLS (NaN/Inf rejection + dishonest typed `"fp.round.mul"` hint!)
  expectErr "Fp32TypedHints rejects NaN input" <|
    prep.run "Fp32TypedHints::fp32_mul" [.field (0x7FC00000 : F), .field (0x3F800000 : F)] 50000 hProv
  expectErr "Fp32TypedHints rejects +Inf input" <|
    prep.run "Fp32TypedHints::fp32_add" [.field (0x7F800000 : F), .field (0x3F800000 : F)] 50000 hProv
  let dishonestMul : HintDispatcher F := fun ch key =>
    match ch with
    | "fp.round.mul" => .ok (.field ((0x40700001 : Nat) : F)) -- 1 ULP wrong for 1.5 * 2.5 = 0x40700000!
    | _ => Fp32TypedHints.hints (fun _ _ => .error .unavailable) ch key
  expectErr "Fp32TypedHints rejects 1-ULP dishonest fp.round.mul hint" <|
    prep.run "Fp32TypedHints::fp32_mul" [.field (0x3FC00000 : F), .field (0x40200000 : F)] 50000
      (prep.environment.source.checkedHints dishonestMul)
  passed := passed + 3
  pure passed

def runAll : IO Unit := do
  IO.println "=== Eval (`ZkLlmPotEval` + `VeriLoRaDelta`) & `Fp32TypedHints` Test Suite ==="
  let p1 ← runPotTests
  let p2 ← runLoRaTests
  let p3 ← runFp32TypedTests
  let tot := p1 + p2 + p3
  IO.println s!"[PASS] Eval & Fp32TypedHints: {tot}/{tot} tests & negative controls passed!"

end IxCCAiurZkml.Eval.Tests

def main : IO Unit := IxCCAiurZkml.Eval.Tests.runAll
