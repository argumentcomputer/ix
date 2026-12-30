import LSpec
import Aiur.Ixon
import IxCK.Ixon.Codec
import Ix.FileDigest
import Ix.Aiur.Artifact
import Ix.Cli.PureStarkVerifierKernel
import Ix.Diagnostics.Report
import Ix.LeanIngress.Theorems
import Ix.Ledger.VerifiedExit

/-!
# Runtime Regression & Sanity Suite Migrated from Host Production `Ix` Modules

Phase 1 houses all 69 executable checks migrated out of the 6 non-overlapping
Mathlib-free production `Ix/` modules so they execute inside compiled LSpec
(`IxTests ix-prod-guards`) rather than inside Lean's bytecode VM during elaboration:

1. `Ix.FileDigest` (1)
2. `Ix.Aiur.Artifact` (1)
3. `Ix.Cli.PureStarkVerifierKernel` (14)
4. `Ix.Diagnostics.Report` (18)
5. `Ix.LeanIngress.Theorems` (2)
6. `Ix.Ledger.VerifiedExit` (33)

(Phase 2 will add the remaining `Ix.Cert.MultiStark.*`, `Ix.Cli.FormalAiur`, and
`Ix.Ledger.AcceptPaths` guards once those tracks converge.)
-/

set_option compiler.extract_closed false
set_option autoImplicit false

namespace Tests.Ix.ProdGuards

/-! ## 1. `Ix.FileDigest` (1 check) -/

private def fileDigestSpec : LSpec.Spec :=
  LSpec.describe "Ix.FileDigest" do
    itBool "lowerHex encodes sample bytes"
      (Ix.FileDigest.lowerHex ⟨#[0xaf, 0x13, 0x09, 0x00]⟩ == "af130900")

/-! ## 2. `Ix.Aiur.Artifact` (1 check) -/

private def artifactTagNSamples : List UInt64 :=
  [0, 1, 127, 128, 129, 16511, 16512, 16513, 82047, 82048, 82049, 16859263,
   16859264, 16859265, 4311826559, 4311826560, 4311826561, 0xFFFFFFFFFFFFFFFE,
   0xFFFFFFFFFFFFFFFF]

private def aiurArtifactSpec : LSpec.Spec :=
  LSpec.describe "Ix.Aiur.Artifact" do
    itBool "Aiur.Ixon.tagN0 agrees with Ixon.putTagN 0 0 on boundary samples"
      (artifactTagNSamples.all fun v =>
        (Aiur.Ixon.tagN0 .empty v).data == (Ixon.runPut (Ixon.putTagN 0 0 v)).data)

/-! ## 3. `Ix.Cli.PureStarkVerifierKernel` (14 checks) -/

namespace PureStarkVerifierKernelChecks

open Cryptix.CertiFRI.P3
open Ix.Cert.MultiStark
open Ix.Cli.PureStarkVerifierKernel

private def mkCallPullCircuit (lanes : Nat) (prepHeight : Nat := 0) : SysCircuit :=
  let nodes : Array GraphNode :=
    #[.const (Goldilocks.ofNat CALL_CHANNEL),
      .var .main .current 0,
      .neg 1]
  let lookups : Array CompiledLookup :=
    Array.replicate lanes { multiplicity := 2, args := #[0] }
  { mainWidth := max 1 lanes
    preprocessedWidth := if prepHeight == 0 then 0 else 1
    preprocessedHeight := prepHeight
    maxConstraintDegree := 3
    lookupGroupSize := 2
    nodes
    zeros := #[]
    lookups }

private def mkUnsegRomCircuit (w lanes : Nat) : SysCircuit :=
  let nodes : Array GraphNode :=
    #[.const (Goldilocks.ofNat ROM_CHANNEL),
      .const (Goldilocks.ofNat w),
      .var .main .current 0,
      .neg 2]
  let args : Array Nat := #[0, 1] ++ Array.replicate (w + 1) 2
  let lookups : Array CompiledLookup :=
    Array.replicate lanes { multiplicity := 3, args }
  { mainWidth := 1 + lanes * (w + 2)
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 3
    lookupGroupSize := 2
    nodes
    zeros := #[]
    lookups }

private def mkSpoofSegRomCircuit (w lanes : Nat) : SysCircuit :=
  let nodes : Array GraphNode :=
    #[.const (Goldilocks.ofNat MEMSEG_CHANNEL),
      .const (Goldilocks.ofNat w),
      .var .main .current 0,
      .neg 2]
  let memsegLk : CompiledLookup := { multiplicity := 3, args := #[0, 1, 2] }
  let lookups : Array CompiledLookup := Array.replicate (lanes + 2) memsegLk
  { mainWidth := 1 + lanes * (w + 2)
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 3
    lookupGroupSize := 2
    nodes
    zeros := #[]
    lookups }

private def mkSegRomCircuit (w lanes : Nat) : SysCircuit := Id.run do
  let stride := w + 2
  let mainW := 1 + lanes * stride
  let mut nodes : Array GraphNode := #[
    .const (Goldilocks.ofNat ROM_CHANNEL),
    .const (Goldilocks.ofNat w),
    .const (Goldilocks.ofNat MEMSEG_CHANNEL),
    .const (Goldilocks.ofNat 1),
    .const (Goldilocks.ofNat lanes),
    .var .main .current 0,
    .var .main .next 0,
    .isTransition
  ]
  let mut lookups : Array CompiledLookup := #[]
  let mut zeros : Array Nat := #[]
  let mut activeIds : Array Nat := #[]
  let mut endAddrId : Nat := 5
  for l in [0:lanes] do
    let cCol := 1 + l * stride
    let aCol := cCol + 1
    let cId := nodes.size; nodes := nodes.push (.var .main .current cCol)
    let aId := nodes.size; nodes := nodes.push (.var .main .current aCol)
    activeIds := activeIds.push aId
    let ncId := nodes.size; nodes := nodes.push (.neg cId)
    let laneAddrId ←
      if l == 0 then pure 5
      else
        let lConst := nodes.size; nodes := nodes.push (.const (Goldilocks.ofNat l))
        let la := nodes.size; nodes := nodes.push (.add 5 lConst)
        pure la
    let mut rArgs : Array Nat := #[0, 1, laneAddrId]
    for j in [0:w] do
      let pId := nodes.size; nodes := nodes.push (.var .main .current (aCol + 1 + j))
      rArgs := rArgs.push pId
    lookups := lookups.push { multiplicity := ncId, args := rArgs }
    let nextEnd := nodes.size; nodes := nodes.push (.add endAddrId aId)
    endAddrId := nextEnd
    let aSub1 := nodes.size; nodes := nodes.push (.sub aId 3)
    let zBool := nodes.size; nodes := nodes.push (.mul aId aSub1)
    let oneSubA := nodes.size; nodes := nodes.push (.sub 3 aId)
    let zCnt := nodes.size; nodes := nodes.push (.mul cId oneSubA)
    zeros := zeros.push zBool |>.push zCnt
  let a0 := activeIds[0]!
  let na0 := nodes.size; nodes := nodes.push (.neg a0)
  lookups := lookups.push { multiplicity := a0, args := #[2, 1, 5] }
  lookups := lookups.push { multiplicity := na0, args := #[2, 1, endAddrId] }
  for l in [0:(lanes - 1)] do
    let oneSubCur := nodes.size; nodes := nodes.push (.sub 3 activeIds[l]!)
    let zPref := nodes.size; nodes := nodes.push (.mul activeIds[l + 1]! oneSubCur)
    zeros := zeros.push zPref
  let a0Next := nodes.size; nodes := nodes.push (.var .main .next 2)
  let trA0Next := nodes.size; nodes := nodes.push (.mul 7 a0Next)
  let lastSub1 := nodes.size; nodes := nodes.push (.sub activeIds[lanes - 1]! 3)
  let zCont := nodes.size; nodes := nodes.push (.mul trA0Next lastSub1)
  let baseDiff := nodes.size; nodes := nodes.push (.sub 6 5)
  let baseStep := nodes.size; nodes := nodes.push (.sub baseDiff 4)
  let zStep := nodes.size; nodes := nodes.push (.mul trA0Next baseStep)
  zeros := zeros.push zCont |>.push zStep
  return {
    mainWidth := mainW
    preprocessedWidth := 0
    preprocessedHeight := 0
    maxConstraintDegree := 2
    lookupGroupSize := 2
    nodes
    zeros
    lookups
  }

private def mkMultiShardBatch (c : SysCircuit) (ld shards : Nat) : StarkSystem × BatchProof :=
  let sys : StarkSystem :=
    { params := { logBlowup := 2, capHeight := 0, logFinalPolyLen := 0,
                  maxLogArity := 2, numQueries := 128, commitPowBits := 0, queryPowBits := 16 }
      circuits := #[c]
      preprocessedCommit := none
      preprocessedIndices := #[none] }
  let hdr : ShardHeader :=
    { active := #[true]
      stage1Trace := #[]
      logDegrees := #[ld]
      claims := #[] }
  let batch : BatchProof :=
    { preamble := { headers := Array.replicate shards hdr, messages := #[] }, proofs := #[] }
  (sys, batch)

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Cli.PureStarkVerifierKernel" do
    itBool "circuitRowWeightFull 1-lane CALL-pull == 1"
      (circuitRowWeightFull (mkCallPullCircuit 1) == 1)
    itBool "circuitRowWeightFull 0-lane CALL-pull == 1"
      (circuitRowWeightFull (mkCallPullCircuit 0) == 1)
    itBool "circuitRowWeightFull 4-lane CALL-pull == 4"
      (circuitRowWeightFull (mkCallPullCircuit 4) == 4)
    itBool "circuitRowWeightFull 8-lane CALL-pull with prepHeight == 8"
      (circuitRowWeightFull (mkCallPullCircuit 8 65536) == 8)
    itBool "circuitRowWeightFull segmented ROM(4,8) == 8"
      (circuitRowWeightFull (mkSegRomCircuit 4 8) == 8)
    itBool "circuitMemsegWidth? rejects spoofed MEMSEG-only circuit with empty zeros"
      (circuitMemsegWidth? (mkSpoofSegRomCircuit 4 8) == none)
    itBool "circuitRowWeightFull on spoofed MEMSEG-only circuit == 1"
      (circuitRowWeightFull (mkSpoofSegRomCircuit 4 8) == 1)
    itBool "circuitRowWeightFull unsegmented ROM(8,4) == 4"
      (circuitRowWeightFull (mkUnsegRomCircuit 8 4) == 4)
    itBool "validateWeightedBatchRowsFull rejects 512 shards * 4 * 2^29 = 2^40" (
      let (sys, batch) := mkMultiShardBatch (mkCallPullCircuit 4) 29 512
      !validateWeightedBatchRowsFull sys batch)
    itBool "validateWeightedBatchRowsFull accepts 256 shards * 4 * 2^29 = 2^39" (
      let (sys, batch) := mkMultiShardBatch (mkCallPullCircuit 4) 29 256
      validateWeightedBatchRowsFull sys batch)
    itBool "StarkKey.runSelfTests passes"
      (Ix.Cert.MultiStark.StarkKey.runSelfTests.isOk == true)
    itBool "validateExternalVkBytesPure rejects unsegmented ROM Pure v7 VK" (
      let unsegRomVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
        mainWidth := 4, preprocessedWidth := 0, preprocessedHeight := 0,
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 6,
        nodes := #[
          .const 2, .const 1, .var .main .current 0, .var .main .current 1,
          .var .main .current 2, .neg 4
        ],
        zeros := #[], lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }]
      }
      !(Ix.Cli.ClaimPolicy.validateExternalVkBytesPure unsegRomVk).isOk)
    itBool "validateExternalVkBytesPure rejects Periodic.Compact Pure v7 VK" (
      let periodicCompactVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
        mainWidth := 2, preprocessedWidth := 4, preprocessedHeight := 512,
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 8,
        nodes := #[
          .const 0, .var .preprocessed .current 0, .var .preprocessed .current 2,
          .var .preprocessed .current 3, .var .main .current 0, .var .main .current 1,
          .mul 1 4, .sub 0 6
        ],
        zeros := #[], lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }]
      }
      !(Ix.Cli.ClaimPolicy.validateExternalVkBytesPure periodicCompactVk).isOk)
    itBool "validateExternalVkBytesPure accepts read-only fixed-table Pure v7 VK" (
      let fixedTableVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV7Vk {
        mainWidth := 1, preprocessedWidth := 2, preprocessedHeight := 512,
        maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 5,
        nodes := #[
          .const 3, .var .preprocessed .current 0, .var .preprocessed .current 1,
          .var .main .current 0, .neg 3
        ],
        zeros := #[], lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }]
      }
      (Ix.Cli.ClaimPolicy.validateExternalVkBytesPure fixedTableVk).isOk)
    itBool "validateExternalVkBytesPure rejects retired Protocol v6 layout-7 VK" (
      !(Ix.Cli.ClaimPolicy.validateExternalVkBytesPure
        (Ix.Cert.MultiStark.StarkKey.sampleValidV6Vk 128)).isOk)

end PureStarkVerifierKernelChecks

/-! ## 4. `Ix.Diagnostics.Report` (18 checks) -/

namespace DiagnosticsReportChecks

open Ix.Diagnostics

private def sampleReport : VerifyReport :=
  VerifyReport.mkCapped .rejected 2 "ix verify" "proof.bin" (some "deadbeef")
    "theorem: none" #[
      Diagnostic.mkCapped .error .envOverrideRejected "IX_TILING2_OUTER_DIR"
        "forbidden env var set" (some "remove IX_TILING2_OUTER_DIR"),
      Diagnostic.mkCapped .warning .uncertifiedArtifact "custom.ixa"
        "development only" none
    ]

private def sampleBench : CryptoMicroBenchReport :=
  { mode := 0x04, iters := 1024, totalBytes := 131072, elapsedNs := 1000000,
    mibPerSec := 125, checksum := ByteArray.mk (Array.replicate 64 0x42) }

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Diagnostics.Report" do
    itBool "toolReportHeader == E9 0F 00 06"
      (toolReportHeader == ⟨#[0xE9, 0x0F, 0x00, 0x06]⟩)
    itBool "benchReportHeader == E9 10 00 06"
      (benchReportHeader == ⟨#[0xE9, 0x10, 0x00, 0x06]⟩)
    itBool "isToolReportHeader accepts encoded sampleReport"
      (isToolReportHeader sampleReport.encode)
    itBool "peekToolReportKind? identifies verifyReport"
      (peekToolReportKind? sampleReport.encode == some .verifyReport)
    itBool "VerifyReport.decode round-trips sampleReport" (
      match VerifyReport.decode sampleReport.encode with
      | .ok r => r == sampleReport
      | .error _ => false)
    itBool "VerifyReport.decode rejects trailing byte"
      ((VerifyReport.decode (sampleReport.encode.push 0x00)).isOk == false)
    itBool "VerifyReport.decode rejects wrong header E9 0E 00 06"
      ((VerifyReport.decode (⟨#[0xE9, 0x0E, 0x00, 0x06]⟩)).isOk == false)
    itBool "VerifyReport.decode rejects cross-variant byte-4 kinds and legacy tags"
      (([0x01, 0x02, 0x03, 0x04, 0x4D, 0x52, 0xFF] : List UInt8).all fun k =>
        (VerifyReport.decode (sampleReport.encode.set! 4 k)).isOk == false)
    itBool "ToolReportKind.ofTag? 0x4D == none"
      (ToolReportKind.ofTag? 0x4D == none)
    itBool "ToolReportKind.ofTag? 0x52 == none"
      (ToolReportKind.ofTag? 0x52 == none)
    itBool "CryptoMicroBenchReport round-trips with size 102" (
      match CryptoMicroBenchReport.encode sampleBench with
      | .ok bs =>
        bs.size == 102 &&
        match CryptoMicroBenchReport.decode bs with
        | .ok r => r == sampleBench
        | .error _ => false
      | .error _ => false)
    itBool "CryptoMicroBenchReport rejects cross-variant byte-4 kinds and trailing byte" (
      match CryptoMicroBenchReport.encode sampleBench with
      | .ok bs =>
        ([0x00, 0x02, 0x04, 0x0D, 0xFF] : List UInt8).all (fun k =>
          (CryptoMicroBenchReport.decode (bs.set! 4 k)).isOk == false) &&
        (CryptoMicroBenchReport.decode (bs.push 0x00)).isOk == false
      | .error _ => false)
    itBool "truncateUtf8Bytes flags truncation above SHOWN_CAP"
      ((truncateUtf8Bytes (String.ofList (List.replicate 5000 'a')) SHOWN_CAP).2 == true)
    itBool "truncateUtf8Bytes caps byte length to SHOWN_CAP"
      ((truncateUtf8Bytes (String.ofList (List.replicate 5000 'a')) SHOWN_CAP).1.toUTF8.size == SHOWN_CAP)
    itBool "truncateUtf8Bytes flags truncation above GOAL_CAP"
      ((truncateUtf8Bytes (String.ofList (List.replicate 70000 'b')) GOAL_CAP).2 == true)
    itBool "truncateUtf8Bytes caps byte length to GOAL_CAP"
      ((truncateUtf8Bytes (String.ofList (List.replicate 70000 'b')) GOAL_CAP).1.toUTF8.size == GOAL_CAP)
    itBool "truncateUtf8Bytes preserves even 2-byte UTF-8 boundary at SHOWN_CAP"
      ((truncateUtf8Bytes (String.ofList (List.replicate 2050 'é')) SHOWN_CAP).1.toUTF8.size == SHOWN_CAP)
    itBool "truncateUtf8Bytes backs off cleanly at odd 2-byte UTF-8 boundary SHOWN_CAP - 1"
      ((truncateUtf8Bytes (String.ofList (List.replicate 2050 'é')) (SHOWN_CAP - 1)).1.toUTF8.size == SHOWN_CAP - 2)

end DiagnosticsReportChecks

/-! ## 5. `Ix.LeanIngress.Theorems` (2 checks) -/

private def leanIngressTheoremsSpec : LSpec.Spec :=
  LSpec.describe "Ix.LeanIngress.Theorems" do
    itBool "every Role leanName maps back to .role r"
      (Ix.Kernel.Role.all.all fun r => (Ix.Kernel.Key.ofName r.leanName == .role r : Bool))
    itBool "Role.byLeanName.size == Role.all.length"
      (Ix.Kernel.Role.byLeanName.size == Ix.Kernel.Role.all.length)

/-! ## 6. `Ix.Ledger.VerifiedExit` (33 checks) -/

namespace VerifiedExitChecks

open Ix.Ledger
open Ix.Ledger.VerifiedExit

def spec : LSpec.Spec :=
  LSpec.describe "Ix.Ledger.VerifiedExit" do
    itBool "AcceptPathId.all.size == 84"
      (AcceptPathId.all.size == 84)
    itBool "AcceptPathId.all.map toString == AcceptPaths.expectedIds"
      (AcceptPathId.all.map AcceptPathId.toString == AcceptPaths.expectedIds)
    itBool "AcceptPathId.ofString? round-trips all IDs"
      (AcceptPathId.all.all fun id => AcceptPathId.ofString? id.toString == some id)
    itBool "AcceptPaths.expectedIds.map ofString? == AcceptPathId.all.map some"
      (AcceptPaths.expectedIds.map AcceptPathId.ofString? == AcceptPathId.all.map some)
    itBool "ofVerifyRoute .directPureLean == .R05"
      (AcceptPathId.ofVerifyRoute .directPureLean == .R05)
    itBool "ofVerifyRoute .directIxvmA == .R06"
      (AcceptPathId.ofVerifyRoute .directIxvmA == .R06)
    itBool "ofVerifyRoute .directQrom64 == .R12"
      (AcceptPathId.ofVerifyRoute .directQrom64 == .R12)
    itBool "ofVerifyRoute .directPartitionOnly == .R13"
      (AcceptPathId.ofVerifyRoute .directPartitionOnly == .R13)
    itBool "ofVerifyRoute .aggregateRootOnly == .R33"
      (AcceptPathId.ofVerifyRoute .aggregateRootOnly == .R33)
    itBool "ofVerifyRoute .legacyL3 == .R43"
      (AcceptPathId.ofVerifyRoute .legacyL3 == .R43)
    itBool "ofVerifyRoute .legacyAiurCompression == .R44"
      (AcceptPathId.ofVerifyRoute .legacyAiurCompression == .R44)
    itBool "ofVerifyRoute .shrunkZkInProgress == .R30"
      (AcceptPathId.ofVerifyRoute .shrunkZkInProgress == .R30)
    itBool "forNonAggregateVerify legacyMode -> R44"
      (AcceptPathId.forNonAggregateVerify true false false false false false false false false false false == .R44)
    itBool "forNonAggregateVerify isZk + isShrunk -> R30"
      (AcceptPathId.forNonAggregateVerify false false true true false false false false false false false == .R30)
    itBool "forNonAggregateVerify isShrunk -> R27"
      (AcceptPathId.forNonAggregateVerify false false false true false false false false false false false == .R27)
    itBool "forNonAggregateVerify isPairedElab -> R26"
      (AcceptPathId.forNonAggregateVerify false false false false false false false false false false true == .R26)
    itBool "forNonAggregateVerify isPureLean -> R05"
      (AcceptPathId.forNonAggregateVerify false false false false true false false false false false false == .R05)
    itBool "forNonAggregateVerify isQrom64 -> R12"
      (AcceptPathId.forNonAggregateVerify false false false false false true false false false false false == .R12)
    itBool "forNonAggregateVerify isPartitionOnly -> R13"
      (AcceptPathId.forNonAggregateVerify false false false false false false true false false false false == .R13)
    itBool "forNonAggregateVerify isIxvmA -> R06"
      (AcceptPathId.forNonAggregateVerify false false false false false false false true false false false == .R06)
    itBool "forNonAggregateVerify default -> R01"
      (AcceptPathId.forNonAggregateVerify false false false false false false false false false false false == .R01)
    itBool "forAggregateVerify isCatalog -> R42"
      (AcceptPathId.forAggregateVerify false true false false false == .R42)
    itBool "forAggregateVerify isZk + isShrunk -> R30"
      (AcceptPathId.forAggregateVerify false false true true false == .R30)
    itBool "forAggregateVerify isShrunk -> R28"
      (AcceptPathId.forAggregateVerify false false false true false == .R28)
    itBool "forAggregateVerify isRootOnly -> R33"
      (AcceptPathId.forAggregateVerify false false false false true == .R33)
    itBool "forAggregateVerify default -> R35"
      (AcceptPathId.forAggregateVerify false false false false false == .R35)
    itBool "VerifiedExitCode.nonZero 0 -> 1"
      ((VerifiedExitCode.nonZero 0).toUInt32 == 1)
    itBool "VerifiedExitCode.nonZero 2 -> 2"
      ((VerifiedExitCode.nonZero 2).toUInt32 == 2)
    itBool "VerifiedExitCode.runProved .R61 true -> 0"
      ((VerifiedExitCode.runProved .R61 (by decide) true).toUInt32 == 0)
    itBool "VerifiedExitCode.runProved .R61 true retains pathId?"
      ((VerifiedExitCode.runProved .R61 (by decide) true).pathId? == some .R61)
    itBool "VerifiedExitCode.runProved .R61 false 4 -> 4"
      ((VerifiedExitCode.runProved .R61 (by decide) false 4).toUInt32 == 4)
    itBool "VerifiedExitCode.runPending .R01 true -> 0"
      ((VerifiedExitCode.runPending .R01 true).toUInt32 == 0)
    itBool "VerifiedExitCode.runPending .R30 true retains pathId?"
      ((VerifiedExitCode.runPending .R30 true).pathId? == some .R30)
    itBool "VerifiedExitCode.runPending .R01 false 0 -> 1"
      ((VerifiedExitCode.runPending .R01 false 0).toUInt32 == 1)
    itBool "VerifiedExitCode.runRoute .shrunkZkInProgress false 0 -> 1"
      ((VerifiedExitCode.runRoute .shrunkZkInProgress false 0).toUInt32 == 1)
    itBool "VerifiedExitCode.runRoute .shrunkZkInProgress true retains .R30"
      ((VerifiedExitCode.runRoute .shrunkZkInProgress true).pathId? == some .R30)
    itBool "VerifierBundle.rejectAll.verifyPureStark rejects empty"
      (!VerifierBundle.rejectAll.verifyPureStark .empty .empty .empty)
    itBool "VerifierBundle.rejectAll.verifyBatch rejects empty"
      (!VerifierBundle.rejectAll.verifyBatch .empty .empty .empty)
    itBool "VerifierBundle.rejectAll.admitRoleTable rejects empty"
      (!VerifierBundle.rejectAll.admitRoleTable .empty .empty .empty)

end VerifiedExitChecks

/-- Combined LSpec suite executing all 69 Phase-1 migrated host production checks. -/
def suite : LSpec.Spec := do
  fileDigestSpec
  aiurArtifactSpec
  PureStarkVerifierKernelChecks.spec
  DiagnosticsReportChecks.spec
  leanIngressTheoremsSpec
  VerifiedExitChecks.spec

end Tests.Ix.ProdGuards
