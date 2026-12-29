import IxCCAiurZkml.Guardrail.PolicySpec
import IxCCAiurZkml.Guardrail.GuardrailGate
import IxCCAiurZkml.KvCache.KvCacheSpec
import IxCCAiurZkml.KvCache.KvBlock64Air
import IxCCAiurZkml.Eval.ZkLlmPotEval
import IxCCAiurZkml.Eval.VeriLoRaDelta
import IxCCAiurZkml.Float.Fp32Spec
import IxCCAiurZkml.Float.Fp32TypedHints
import Aiur.Artifact
import Aiur.Trace.Export

/-! # Traced `.ixa` & Invocation JSON Exporter for Ix 0.7 Track D/E Circuits

Exports traced Aiur bytecode packages (`.ixa`, `IXAIURP\0` with `Trace.Plan` embedded) and
Lean-verified invocation JSON files (`.args.json`) for all 6 Track D/E Tier 2 & 4 circuits:
1. `guardrail_gate.ixa` (`GuardrailGate::verify_guardrail_gate`)
2. `guardrail_mlp_lut.ixa` (`GuardrailMlpLut::verify_mlp_judge_16_4_2`)
3. `kv_block64.ixa` (`KvBlock64::verify_block64_decode_merge`)
4. `zkllmpot_eval.ixa` (`ZkLlmPotEval::verify_zkllmpot_eval`)
5. `verilora_delta.ixa` (`VeriLoRaDelta::verify_verilora_delta`)
6. `fp32_typed_hints.ixa` (`Fp32TypedHints::fp32_mul`, `fp32_add`, `fp32_fma`)

Usage:
  `lake -d IxCCAiurZkml env lean --run IxCCAiurZkml/Eval/ExportAll.lean <out_dir>`
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Eval.ExportAll

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml
open IxCCAiurZkml.Blake2bCore
open IxCCAiurZkml.Guardrail
open IxCCAiurZkml.Guardrail.GuardrailGate
open IxCCAiurZkml.KvCache
open IxCCAiurZkml.KvCache.KvBlock64Air
open IxCCAiurZkml.Eval.ZkLlmPotEval
open IxCCAiurZkml.Eval.VeriLoRaDelta
open IxCCAiurZkml.Float
open IxCCAiurZkml.Float.Fp32Spec
open IxCCAiurZkml.Float.Fp32TypedHints

private def flattenValAux : Nat → SourceValue F → List Nat
  | 0, _ => []
  | _ + 1, .field f => [f.val]
  | fuel + 1, .tuple vs => vs.flatMap (flattenValAux fuel)
  | _, .ptr _ _ => []
  | fuel + 1, .construct _ _ vs => vs.flatMap (flattenValAux fuel)

private def flattenArgs (args : List (SourceValue F)) : List Nat :=
  args.flatMap (flattenValAux 16)

private def natListJson (xs : List Nat) : String :=
  "[" ++ String.intercalate "," (xs.map toString) ++ "]"

private def writeInvocationJson (path : System.FilePath) (entry : String)
    (args : List (SourceValue F)) (expectedOut : SourceValue F) : IO Unit := do
  let argsFlat := flattenArgs args
  let outFlat := flattenValAux 16 expectedOut
  let body :=
    s!"\{\"entry\":\"{entry}\",\"args\":{natListJson argsFlat},\"expected_output\":{natListJson outFlat}}\n"
  IO.FS.writeFile path body

private def exportCircuit (outDir : System.FilePath) (stem : String)
    (prog : Modules.Program F) (entries : List String)
    (hintsDisp : HintDispatcher F) (fuel : Nat)
    (invocations : List (String × String × List (SourceValue F))) : IO Unit := do
  let prepared ← IO.ofExcept <| Modules.prepareWithKey ZMod.val prog entries
  let exported ← IO.ofExcept prepared.exportExecution
  let compiled ← IO.ofExcept <| prepared.compileOptimized {}
  let (exported, trace) ← IO.ofExcept <| Trace.exportPlan modulus ZMod.val
    compiled.circuit.inlined.program compiled.circuit.artifact exported
  let pkgBytes ← IO.ofExcept <| Artifact.package exported modulus ZMod.val (some trace)
  let ixaPath := outDir / s!"{stem}.ixa"
  Artifact.write ixaPath pkgBytes
  let sys := compiled.circuit.system
  IO.println s!"[EXPORT] {stem}.ixa ({pkgBytes.size} B) — {AirTotals.format stem (airTotals sys)}"
  let hProv := prepared.environment.source.checkedHints hintsDisp
  for (invStem, entry, args) in invocations do
    let (outVal, _) ← IO.ofExcept <| prepared.run entry args fuel hProv
    let jsonPath := outDir / s!"{invStem}.args.json"
    writeInvocationJson jsonPath entry args outVal
    IO.println s!"  [INV] {invStem}.args.json entry={entry} in_fields={(flattenArgs args).length} out_fields={(flattenValAux 16 outVal).length}"

private def encodeS8ByteF (z : Int) : F :=
  let b : Nat := if 0 ≤ z then z.toNat % 256 else (256 - (-z).toNat % 256) % 256
  (b : F)

private def toS8Byte (z : Int) : Nat :=
  if 0 ≤ z then z.toNat % 256 else (256 - (-z).toNat % 256) % 256

private def bytesVal (bs : List Nat) : SourceValue F :=
  .tuple (bs.map fun (b : Nat) => .field (b : F))

private def refCombine (bL bR : Int × Nat × List Int) : Int × Nat × List Int :=
  let (mL, lL, accL) := bL
  let (mR, lR, accR) := bR
  if mL < mR then
    let alpha := zkAttnExpNeg (mR - mL).toNat
    let lNew := (alpha * lL) / 65536 + lR
    let accNew := List.zipWith (fun a b => ((alpha : Int) * a).ediv 65536 + b) accL accR
    (mR, lNew, accNew)
  else
    let alpha := zkAttnExpNeg (mL - mR).toNat
    let lNew := lL + (alpha * lR) / 65536
    let accNew := List.zipWith (fun a b => a + ((alpha : Int) * b).ediv 65536) accL accR
    (mL, lNew, accNew)

private def refFinalize (l : Nat) (acc : List Int) : List Int :=
  acc.map fun a => (a * 65536).ediv (l : Int)

private def blkVal (b : Int × Nat × List Int) : SourceValue F :=
  let (m, l, acc) := b
  .tuple ([.field (m : F), .field (l : F)] ++ acc.map fun a => .field (a : F))

def exportAll (outDir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll outDir

  -- 1. GuardrailGate (full B2M16 Intent/Receipt + TensorBlobV1 + 2-layer INT8 MLP)
  let sampleWeights : GuardrailMlpWeights := {
    w1 := [
      [ 10,  12,   8,   6,  -5,  -4,   3,   2],
      [  7,   9,  11,   5,  -6,  -3,   4,   1],
      [ -8,  -7,  -6,  -4,  15,  14,  10,   9],
      [ -5,  -9,  -4,  -8,  12,  16,  11,   8]
    ]
    b1 := [10, 5, -20, -15]
    w2 := [[ 8,  7, -9, -8], [-6, -5, 10,  9]]
    b2 := [15, -10]
  }
  let safeFeatures : List Int := [20, 18, 15, 12, -10, -8, -5, -4]
  let wBlob := sampleWeights.toTensorBlob
  let weightWire ← match Ix.TensorBlobV1.encode wBlob with
    | .ok b => pure b | .error e => throw (IO.userError s!"encode blob: {repr e}")
  let weightRoot ← match Ix.TensorBlobV1.commitment wBlob with
    | .ok d => pure d | .error e => throw (IO.userError s!"commit blob: {repr e}")
  let intentBytes := "IX-INTENT-CONTRACT-V1:allow=transfer_usd;max_spend=50000".toUTF8
  let intentHash := Ix.Address.B2M16.root intentBytes
  let safeReceipt : ToolReceipt := {
    intentHash := intentHash
    toolId := 42
    spendCents := 12500
    maxSpendCents := 50000
    argsLen := 24
    policyFlags := 1
    features := safeFeatures
    toolArgs := "dst=acct_991;amt=125.00\x00".toUTF8
  }
  let receiptWire := safeReceipt.encode
  let receiptDigest := Ix.Address.B2M16.root receiptWire
  exportCircuit outDir "guardrail_gate"
    GuardrailGate.program ["GuardrailGate::verify_guardrail_gate"]
    GuardrailGate.hints 200000
    [("guardrail_gate", "GuardrailGate::verify_guardrail_gate",
      [digestVal intentHash, digestVal receiptDigest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock receiptWire 0), blockVal (bytesBlock weightWire 0)])]

  -- 2. GuardrailMlpLut (256-row static LUT 16->4->2 INT8 judge)
  let x16 : List Int := [20, 18, 15, 12, -10, -8, -5, -4, 14, 12, 10, 8, -7, -6, -4, -3]
  let w0L : List Int := [10, 12, 8, 6, -5, -4, 3, 2, 9, 8, 7, 5, -4, -3, 2, 1]
  let w1L : List Int := [7, 9, 11, 5, -6, -3, 4, 1, 6, 8, 9, 4, -5, -2, 3, 1]
  let w2L : List Int := [-8, -7, -6, -4, 15, 14, 10, 9, -7, -6, -5, -3, 12, 11, 8, 7]
  let w3L : List Int := [-5, -9, -4, -8, 12, 16, 11, 8, -4, -8, -3, -7, 10, 13, 9, 6]
  let toArr (zs : List Int) : SourceValue F := .tuple (zs.map fun z => .field (encodeS8ByteF z))
  exportCircuit outDir "guardrail_mlp_lut"
    GuardrailGate.lutProgram ["GuardrailMlpLut::verify_mlp_judge_16_4_2"]
    GuardrailGate.hints 50000
    [("guardrail_mlp_lut", "GuardrailMlpLut::verify_mlp_judge_16_4_2",
      [toArr x16, toArr w0L, toArr w1L, toArr w2L, toArr w3L,
       toArr [10, 5, -20, -15], toArr [8, 7, -9, -8], toArr [-6, -5, 10, 9],
       toArr [15, -10], .field 1000])]

  -- 3. KvBlock64 (KV_BLOCK = 64 streaming decode merge + O(1) poly KV accumulator)
  let b0 : Int × Nat × List Int := (12000, 180000, [420000, -150000, 90000, 310000])
  let b1 : Int × Nat × List Int := (14500, 220000, [-80000, 510000, 260000, -120000])
  let bTail : Int × Nat × List Int := (11000, 95000, [110000, 75000, -45000, 88000])
  let sNew : Int := 15200
  let vNew : List Int := [64000, -32000, 48000, 96000]
  let total := refCombine (refCombine b0 b1) (refCombine bTail (sNew, 65536, vNew))
  let expOut := refFinalize total.2.1 total.2.2
  let alphaF : F := 1234567
  let tailPolyIn : F := 987654
  let tailPowIn : F := 42
  let tokKvEnc : F := 777
  let nextPoly : F := tailPolyIn + tokKvEnc * tailPowIn
  exportCircuit outDir "kv_block64"
    KvBlock64Air.program ["KvBlock64::verify_block64_decode_merge"]
    KvBlock64Air.hints 100000
    [("kv_block64", "KvBlock64::verify_block64_decode_merge",
      [blkVal b0, blkVal b1, blkVal bTail,
       .field (sNew : F), .tuple (vNew.map fun z => .field (z : F)),
       .field tailPolyIn, .field tailPowIn, .field alphaF, .field tokKvEnc, .field 1,
       .tuple [.field nextPoly, .field 0, .field 1],
       .tuple (expOut.map fun z => .field (z : F))])]

  -- 4. ZkLlmPotEval (Hollow-LLM-resistant private-weight eval)
  let pw0Z : List Int := [ 20,  18,  -5,  -4,  -6,  -3,  -4,  -5]
  let pw1Z : List Int := [ -5,  -4,  22,  19,  -4,  -5,  -6,  -3]
  let pw2Z : List Int := [ -6,  -3,  -5,  -4,  21,  20,  -5,  -4]
  let pw3Z : List Int := [ -4,  -5,  -6,  -3,  -5,  -4,  23,  18]
  let pbZ  : List Int := [  4,   2,   3,   5]
  let pw0 := pw0Z.map toS8Byte; let pw1 := pw1Z.map toS8Byte
  let pw2 := pw2Z.map toS8Byte; let pw3 := pw3Z.map toS8Byte
  let pb  := pbZ.map toS8Byte
  let px0Z : List Int := [ 28,  26,  -2,  -1,  -3,  -2,  -1,  -2]
  let px1Z : List Int := [ -2,  -1,  27,  25,  -2,  -3,  -1,  -2]
  let px2Z : List Int := [ -3,  -2,  -1,  -2,  26,  25,  -2,  -1]
  let px3Z : List Int := [ -1,  -2,  -3,  -2,  -1,  -2,  25,  26]
  let px0 := px0Z.map toS8Byte; let px1 := px1Z.map toS8Byte
  let px2 := px2Z.map toS8Byte; let px3 := px3Z.map toS8Byte
  let pys : List Nat := [0, 1, 2, 3]
  let chalW : F := 314159265
  let chalP : F := 271828182
  let cW := ZkLlmPotEval.polyHorner chalW ((pw0 ++ pw1 ++ pw2 ++ pw3 ++ pb).map fun (a : Nat) => (a : F))
  let hEval := ZkLlmPotEval.polyHorner chalP ((px0 ++ px1 ++ px2 ++ px3 ++ pys).map fun (a : Nat) => (a : F))
  let totLoss := (sampleSqLoss (sampleLogits pw0Z pw1Z pw2Z pw3Z 4 2 3 5 px0Z) 0 +
                  sampleSqLoss (sampleLogits pw0Z pw1Z pw2Z pw3Z 4 2 3 5 px1Z) 1 +
                  sampleSqLoss (sampleLogits pw0Z pw1Z pw2Z pw3Z 4 2 3 5 px2Z) 2 +
                  sampleSqLoss (sampleLogits pw0Z pw1Z pw2Z pw3Z 4 2 3 5 px3Z) 3).toNat
  let energy := (sumSqInt pw0Z + sumSqInt pw1Z + sumSqInt pw2Z + sumSqInt pw3Z).toNat
  exportCircuit outDir "zkllmpot_eval"
    ZkLlmPotEval.program ["ZkLlmPotEval::verify_zkllmpot_eval"]
    ZkLlmPotEval.hints 100000
    [("zkllmpot_eval", "ZkLlmPotEval::verify_zkllmpot_eval",
      [.field cW, .field chalW, .field hEval, .field chalP,
       .field (totLoss : F), .field 4, .field (energy : F),
       bytesVal pw0, bytesVal pw1, bytesVal pw2, bytesVal pw3, bytesVal pb,
       bytesVal px0, bytesVal px1, bytesVal px2, bytesVal px3, bytesVal pys,
       .tuple [.field 1, .field 1, .field 1, .field 1]])]

  -- 5. VeriLoRaDelta (r = 16 chained LoRA adapter delta)
  let mkRow (seed len : Nat) : List Int :=
    (List.range len).map fun j => (((seed * 17 + j * 11 + 5) % 41 : Nat) : Int) - 20
  let lw0Z : List (List Int) := (List.range 4).map fun i => mkRow (i + 1) 8
  let laZ  : List (List Int) := (List.range 16).map fun k => mkRow (k + 10) 8
  let lbZ  : List (List Int) := (List.range 4).map fun i => mkRow (i + 40) 16
  let lxZ  : List Int := [12, -9, 15, -7, 8, -14, 6, 11]
  let lAlpha : Nat := 32
  let yChained := floorDivR 16 (chainedLoraNumerator 16 (lAlpha : Int) lw0Z lbZ laZ lxZ)
  let lw0B : List (List Nat) := lw0Z.map (·.map toS8Byte)
  let laB  : List (List Nat) := laZ.map (·.map toS8Byte)
  let lbB  : List (List Nat) := lbZ.map (·.map toS8Byte)
  let lxB  : List Nat := lxZ.map toS8Byte
  let lChal : F := 987654321
  let cW0 := hornerFold 0 lChal (lw0B.flatten.map fun (a : Nat) => (a : F))
  let cAB := hornerFold 0 lChal ((laB.flatten ++ lbB.flatten).map fun (a : Nat) => (a : F))
  exportCircuit outDir "verilora_delta"
    VeriLoRaDelta.program ["VeriLoRaDelta::verify_verilora_delta"]
    VeriLoRaDelta.hints 100000
    [("verilora_delta", "VeriLoRaDelta::verify_verilora_delta",
      [.field cW0, .field cAB, .field lChal, .field (lAlpha : F),
       bytesVal lxB, .tuple (yChained.map fun (z : Int) => .field (z : F))] ++
      lw0B.map bytesVal ++ laB.map bytesVal ++ lbB.map bytesVal)]

  -- 6. Fp32TypedHints (10 fixed-arity `"fp.round.*"` sub-channels: mul, add, fma)
  exportCircuit outDir "fp32_typed_hints"
    Fp32TypedHints.program Fp32TypedHints.publicEntries
    Fp32TypedHints.hints 50000
    [("fp32_typed_fma", "Fp32TypedHints::fp32_fma",
      [.field (0x3F800001 : F), .field (0x3F800001 : F), .field (0xBF800002 : F)]),
     ("fp32_typed_mul", "Fp32TypedHints::fp32_mul",
      [.field (0x3FC00000 : F), .field (0x40200000 : F)]),
     ("fp32_typed_add", "Fp32TypedHints::fp32_add",
      [.field (0x3F800001 : F), .field (0x33800000 : F)])]

  IO.println "[EXPORT] All 6 Track D/E traced .ixa artifacts & invocation JSONs written!"

end IxCCAiurZkml.Eval.ExportAll

def main (args : List String) : IO Unit :=
  IxCCAiurZkml.Eval.ExportAll.exportAll (System.FilePath.mk (args.headD "artifacts"))
