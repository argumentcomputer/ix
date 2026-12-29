import IxCCAiurZkml.Guardrail.PolicySpec
import IxCCAiurZkml.Guardrail.GuardrailGate

/-! # Executable Test Suite & Adversarial Negative Controls: Verifiable Agent Guardrail Gate

Compiles both `GuardrailGate` (full `B2M16` Intent-Contract & Tool-Receipt + `TensorBlobV1`
`0xE9 14` + 2-layer `INT8` MLP safety judge) and `GuardrailMlpLut` (256-row static LUT
scalable judge), prints exact `AirTotals` + per-chip column/degree/lookup stats, and runs
end-to-end positive and adversarial negative controls (tampered tool args, tampered intent
hash, flipped allow/deny score, spend cap violation, bad `TensorBlobV1` magic/dtype,
out-of-range inputs, dishonest ReLU hint).
-/

set_option autoImplicit false

namespace IxCCAiurZkml.Guardrail.Tests

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Ix.Crypto.Blake2b512
open Ix.Address.B2M16
open IxCCAiurZkml.Blake2bCore
open IxCCAiurZkml.Guardrail
open IxCCAiurZkml.Guardrail.GuardrailGate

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

private def encodeS8ByteF (z : Int) : F :=
  let b : Nat := if 0 ≤ z then z.toNat % 256 else (256 - (-z).toNat % 256) % 256
  (b : F)

private def compileAndReport (label : String) (prog : Modules.Program F)
    (entries : List String) : IO (Modules.Prepared prog) := do
  let prep ← expectOk s!"prepare {label}" (Modules.prepareWithKey ZMod.val prog entries)
  let compiled ← expectOk s!"compileOptimized {label}" (prep.compileOptimized {})
  let sys := compiled.circuit.system
  IO.println (AirTotals.format label (airTotals sys))
  for s in sys.stats do
    IO.println s!"  - {s.format}"
  pure prep

/-- Concrete calibrated `8 -> 4 -> 2` INT8 neural safety judge weights:
- Hidden neurons `h0, h1` detect safe patterns; `h2, h3` detect risky patterns.
- `allow_score` rewards `h0, h1` and penalizes `h2, h3`; `deny_score` does the opposite. -/
def sampleWeights : GuardrailMlpWeights := {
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

def safeFeatures : List Int := [20, 18, 15, 12, -10, -8, -5, -4]
def riskyFeatures : List Int := [-18, -15, -12, -10, 25, 22, 18, 16]

def runAll : IO Unit := do
  IO.println "=== GuardrailGate & GuardrailMlpLut Test Suite ==="
  let prepGate ← compileAndReport "GuardrailGate" GuardrailGate.program GuardrailGate.publicEntries
  let prepLut ← compileAndReport "GuardrailMlpLut" GuardrailGate.lutProgram GuardrailGate.lutEntries
  let hGate := prepGate.environment.source.checkedHints GuardrailGate.hints
  let hLut := prepLut.environment.source.checkedHints GuardrailGate.hints
  let mut passed : Nat := 0

  -- 1. Build canonical `TensorBlobV1` weight blob (`110 B`, `dtype = i8`) and `B2M16` commitment
  let wBlob := sampleWeights.toTensorBlob
  let weightWire ← match Ix.TensorBlobV1.encode wBlob with
    | .ok b => pure b
    | .error e => failIO s!"TensorBlobV1.encode failed: {repr e}"
  let weightRoot ← match Ix.TensorBlobV1.commitment wBlob with
    | .ok d => pure d
    | .error e => failIO s!"TensorBlobV1.commitment failed: {repr e}"
  assertEq "weightWire.size == 110" weightWire.size 110
  let weightBlk := bytesBlock weightWire 0
  -- Confirm pure spec scores
  let safeMargin := mlpMargin sampleWeights safeFeatures
  let riskyMargin := mlpMargin sampleWeights riskyFeatures
  IO.println s!"  [spec] safeMargin={safeMargin}, riskyMargin={riskyMargin}"
  if safeMargin < 500 then failIO s!"expected large positive safeMargin, got {safeMargin}"
  if riskyMargin ≥ 0 then failIO s!"expected negative riskyMargin, got {riskyMargin}"
  passed := passed + 1

  -- 2. Build canonical 128-byte `NabaOS`-style `ToolReceipt` bound to an Intent Contract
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
  assertEq "receiptWire.size == 128" receiptWire.size 128
  let receiptDigest := Ix.Address.B2M16.root receiptWire
  let receiptBlk := bytesBlock receiptWire 0

  -- 3. POSITIVE: Full `GuardrailGate::verify_guardrail_gate` ACCEPT
  let (resGate, _) ← expectOk "GuardrailGate honest safe tool call" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightRoot,
       .field 500, blockVal receiptBlk, blockVal weightBlk]
      200000 hGate
  assertEq "GuardrailGate return == 1" resGate (.field 1)
  passed := passed + 1

  -- 4. POSITIVE: Exact `eval_mlp_8_4_2` parity with pure `mlpLogits`
  let (logitsVal, _) ← expectOk "GuardrailGate eval_mlp_8_4_2" <|
    prepGate.run "GuardrailGate::eval_mlp_8_4_2"
      [blockVal weightBlk, u64Val receiptBlk.m10] 50000 hGate
  let (expAllow, expDeny) := mlpLogits sampleWeights safeFeatures
  assertEq "GuardrailGate MLP logits == pure spec" logitsVal
    (.tuple [.field (expAllow : F), .field (expDeny : F)])
  passed := passed + 1

  -- 5. NEGATIVE CONTROLS on `GuardrailGate` (ALL MUST REJECT!)
  -- 5a. Tampered tool args (1 bit flipped in byte 95, keeping original receipt_digest)
  let tamperedArgsWire := ByteArray.mk (receiptWire.data.set! 95 (receiptWire.data[95]! ^^^ 1))
  expectErr "GuardrailGate tampered tool args" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock tamperedArgsWire 0), blockVal weightBlk]
      200000 hGate

  -- 5b. Tampered intent hash (1 bit flipped in public `intentHash`)
  let badIntent : Digest64 := { intentHash with w0 := intentHash.w0 ^^^ 1 }
  expectErr "GuardrailGate tampered intent hash" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal badIntent, digestVal receiptDigest, digestVal weightRoot,
       .field 500, blockVal receiptBlk, blockVal weightBlk]
      200000 hGate

  -- 5c. Risky/malicious tool call (flipped allow/deny score: `deny > allow`, valid B2M16 digest!)
  let riskyReceipt : ToolReceipt := { safeReceipt with features := riskyFeatures }
  let riskyWire := riskyReceipt.encode
  let riskyDigest := Ix.Address.B2M16.root riskyWire
  expectErr "GuardrailGate risky features (deny > allow)" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal riskyDigest, digestVal weightRoot,
       .field 1, blockVal (bytesBlock riskyWire 0), blockVal weightBlk]
      200000 hGate

  -- 5d. Spend cap violation (`spendCents = 50001 > maxSpendCents = 50000`)
  let overspendReceipt : ToolReceipt := { safeReceipt with spendCents := 50001 }
  let overspendWire := overspendReceipt.encode
  let overspendDigest := Ix.Address.B2M16.root overspendWire
  expectErr "GuardrailGate spend > max_spend" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal overspendDigest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock overspendWire 0), blockVal weightBlk]
      200000 hGate

  -- 5e. Policy flag disabled (`policyFlags = 0`)
  let disabledFlagReceipt : ToolReceipt := { safeReceipt with policyFlags := 0 }
  let disabledWire := disabledFlagReceipt.encode
  let disabledDigest := Ix.Address.B2M16.root disabledWire
  expectErr "GuardrailGate policy_flags == 0" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal disabledDigest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock disabledWire 0), blockVal weightBlk]
      200000 hGate

  -- 5f. Tampered neural safety judge weights (1 weight byte flipped without updating `weightRoot`)
  let badWeightWire := ByteArray.mk (weightWire.data.set! 70 (weightWire.data[70]! ^^^ 1))
  expectErr "GuardrailGate tampered weight commitment" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightRoot,
       .field 500, blockVal receiptBlk, blockVal (bytesBlock badWeightWire 0)]
      200000 hGate

  -- 5g. Out-of-range `min_margin = 65536` (`>= 2^16`)
  expectErr "GuardrailGate out-of-range min_margin = 65536" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate"
      [digestVal intentHash, digestVal receiptDigest, digestVal weightRoot,
       .field 65536, blockVal receiptBlk, blockVal weightBlk]
      200000 hGate

  -- 5h. Out-of-range `decode_s8(256)`
  expectErr "GuardrailGate decode_s8 out-of-range 256" <|
    prepGate.run "GuardrailGate::decode_s8" [.field 256] 50000 hGate

  -- 5i. Dishonest `guardrail.relu_abs` hint trying to flip `-50` to positive `+50`
  let dishonestRelu : HintDispatcher F := fun ch key =>
    match ch, key with
    | "guardrail.relu_abs", _ => .ok (.tuple [.field 1, .field 50])
    | _, _ => GuardrailGate.hints (fun _ _ => .error .unavailable) ch key
  expectErr "GuardrailGate dishonest relu_abs hint on -50" <|
    prepGate.run "GuardrailGate::exact_relu" [.field ((-50 : Int) : F)] 50000
      (prepGate.environment.source.checkedHints dishonestRelu)
  passed := passed + 9

  -- 6. Compact 256-row LUT `GuardrailMlpLut::verify_mlp_judge_16_4_2` (positive + negative)
  let x16 : List Int := [20, 18, 15, 12, -10, -8, -5, -4, 14, 12, 10, 8, -7, -6, -4, -3]
  let w0 : List Int := [10, 12, 8, 6, -5, -4, 3, 2, 9, 8, 7, 5, -4, -3, 2, 1]
  let w1 : List Int := [7, 9, 11, 5, -6, -3, 4, 1, 6, 8, 9, 4, -5, -2, 3, 1]
  let w2 : List Int := [-8, -7, -6, -4, 15, 14, 10, 9, -7, -6, -5, -3, 12, 11, 8, 7]
  let w3 : List Int := [-5, -9, -4, -8, 12, 16, 11, 8, -4, -8, -3, -7, 10, 13, 9, 6]
  let toArr (zs : List Int) : SourceValue F := .tuple (zs.map fun z => .field (encodeS8ByteF z))
  let b1Val := toArr [10, 5, -20, -15]
  let w2AVal := toArr [8, 7, -9, -8]
  let w2DVal := toArr [-6, -5, 10, 9]
  let b2Val := toArr [15, -10]
  let (resLut, _) ← expectOk "GuardrailMlpLut verify_mlp_judge_16_4_2 honest" <|
    prepLut.run "GuardrailMlpLut::verify_mlp_judge_16_4_2"
      [toArr x16, toArr w0, toArr w1, toArr w2, toArr w3, b1Val, w2AVal, w2DVal, b2Val, .field 1000]
      50000 hLut
  assertEq "GuardrailMlpLut return == 1" resLut (.field 1)

  -- Negative: flipped input vector (deny > allow) MUST fail
  let badX16 : List Int := x16.map fun z => -z
  expectErr "GuardrailMlpLut adversarial risky input" <|
    prepLut.run "GuardrailMlpLut::verify_mlp_judge_16_4_2"
      [toArr badX16, toArr w0, toArr w1, toArr w2, toArr w3, b1Val, w2AVal, w2DVal, b2Val, .field 1]
      50000 hLut

  -- Negative: out-of-range byte 256 in `x` MUST fail
  let oorX16 : SourceValue F := .tuple (.field 256 :: (x16.drop 1).map fun z => .field (encodeS8ByteF z))
  expectErr "GuardrailMlpLut out-of-range input 256" <|
    prepLut.run "GuardrailMlpLut::verify_mlp_judge_16_4_2"
      [oorX16, toArr w0, toArr w1, toArr w2, toArr w3, b1Val, w2AVal, w2DVal, b2Val, .field 1]
      50000 hLut
  passed := passed + 3

  -- 7. Full `u32` and `u64` GPU-fleet spend cap circuits (`check_spend_u32`, `check_spend_u64`, `verify_guardrail_gate_u64`)
  -- 7a. `check_spend_u32`: multi-day `g7e.24xlarge` fleet ($12,450.00 <= $50,000.00, well above legacy u16 $655.35)
  let (resU32, _) ← expectOk "GuardrailGate check_spend_u32 ($12,450 <= $50,000)" <|
    prepGate.run "GuardrailGate::check_spend_u32" [.field 1245000, .field 5000000] 50000 hGate
  assertEq "check_spend_u32 unit return" resU32 (.tuple [])
  expectErr "GuardrailGate check_spend_u32 overspend ($50,000.01 > $50,000.00)" <|
    prepGate.run "GuardrailGate::check_spend_u32" [.field 5000001, .field 5000000] 50000 hGate
  expectErr "GuardrailGate check_spend_u32 out-of-range >= 2^32" <|
    prepGate.run "GuardrailGate::check_spend_u32" [.field 4294967296, .field 4294967296] 50000 hGate
  passed := passed + 3

  -- 7b. `check_spend_u64`: exact 2^32 limb-borrow boundary & full u64 max boundary
  let (resU64a, _) ← expectOk "GuardrailGate check_spend_u64 across 2^32 borrow (2^32-1 <= 2^32)" <|
    prepGate.run "GuardrailGate::check_spend_u64"
      [u64Val 0x00000000FFFFFFFF, u64Val 0x0000000100000000] 50000 hGate
  assertEq "check_spend_u64 borrow unit return" resU64a (.tuple [])
  let (resU64b, _) ← expectOk "GuardrailGate check_spend_u64 near u64::MAX" <|
    prepGate.run "GuardrailGate::check_spend_u64"
      [u64Val 0xFFFFFFFFFFFFFFFE, u64Val 0xFFFFFFFFFFFFFFFF] 50000 hGate
  assertEq "check_spend_u64 max unit return" resU64b (.tuple [])
  expectErr "GuardrailGate check_spend_u64 reject 2^32 > 2^32-1" <|
    prepGate.run "GuardrailGate::check_spend_u64"
      [u64Val 0x0000000100000000, u64Val 0x00000000FFFFFFFF] 50000 hGate
  expectErr "GuardrailGate check_spend_u64 reject u64::MAX > u64::MAX-1" <|
    prepGate.run "GuardrailGate::check_spend_u64"
      [u64Val 0xFFFFFFFFFFFFFFFF, u64Val 0xFFFFFFFFFFFFFFFE] 50000 hGate
  -- Dishonest borrow hint (`borrow = 2`) MUST fail
  let dishonestBorrow : HintDispatcher F := fun ch key =>
    match ch, key with
    | "guardrail.u64_borrow", _ => .ok (.tuple [.field 2])
    | _, _ => GuardrailGate.hints (fun _ _ => .error .unavailable) ch key
  expectErr "GuardrailGate check_spend_u64 dishonest borrow=2" <|
    prepGate.run "GuardrailGate::check_spend_u64"
      [u64Val 100, u64Val 200] 50000
      (prepGate.environment.source.checkedHints dishonestBorrow)
  passed := passed + 5

  -- 7c. Full `GuardrailGate::verify_guardrail_gate_u64` ("IXG2" v2) for multi-day `g7e.24xlarge` fleet
  let fleetIntent := "IX-INTENT-CONTRACT-V2:fleet=g7e.24xlarge;max_spend_cents=5000000".toUTF8
  let fleetIntentHash := Ix.Address.B2M16.root fleetIntent
  let safeU64Receipt : ToolReceiptU64 := {
    intentHash := fleetIntentHash
    toolId := 701
    spendCents := 1245000   -- $12,450.00 (exceeds legacy u16 $655.35 by ~19x!)
    maxSpendCents := 5000000 -- $50,000.00
    argsLen := 28
    policyFlags := 1
    features := safeFeatures
    toolArgs := "fleet=g7e.24xlarge;hours=72\x00".toUTF8
  }
  let u64Wire := safeU64Receipt.encode
  assertEq "u64Wire.size == 128" u64Wire.size 128
  let u64Digest := Ix.Address.B2M16.root u64Wire
  let u64Blk := bytesBlock u64Wire 0
  let (resGateU64, _) ← expectOk "GuardrailGate verify_guardrail_gate_u64 honest multi-day GPU fleet" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate_u64"
      [digestVal fleetIntentHash, digestVal u64Digest, digestVal weightRoot,
       .field 500, blockVal u64Blk, blockVal weightBlk]
      250000 hGate
  assertEq "GuardrailGate u64 return == 1" resGateU64 (.field 1)
  -- Negative: overspend by 1 cent ($50,000.01 > $50,000.00) MUST reject
  let overspendU64 := { safeU64Receipt with spendCents := 5000001 }
  let overU64Wire := overspendU64.encode
  let overU64Digest := Ix.Address.B2M16.root overU64Wire
  expectErr "GuardrailGate verify_guardrail_gate_u64 overspend by 1 cent" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate_u64"
      [digestVal fleetIntentHash, digestVal overU64Digest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock overU64Wire 0), blockVal weightBlk]
      250000 hGate
  -- Negative: cross-limb high-word overspend (`spend = 2^32 + 5`, `max = 2^32 + 4`) MUST reject
  let hiOverU64 := { safeU64Receipt with spendCents := 0x0000000100000005, maxSpendCents := 0x0000000100000004 }
  let hiOverWire := hiOverU64.encode
  let hiOverDigest := Ix.Address.B2M16.root hiOverWire
  expectErr "GuardrailGate verify_guardrail_gate_u64 high-limb overspend" <|
    prepGate.run "GuardrailGate::verify_guardrail_gate_u64"
      [digestVal fleetIntentHash, digestVal hiOverDigest, digestVal weightRoot,
       .field 500, blockVal (bytesBlock hiOverWire 0), blockVal weightBlk]
      250000 hGate
  passed := passed + 3

  IO.println s!"[PASS] GuardrailGate & GuardrailMlpLut: {passed}/{passed} tests & negative controls passed!"

end IxCCAiurZkml.Guardrail.Tests

def main : IO Unit := IxCCAiurZkml.Guardrail.Tests.runAll
