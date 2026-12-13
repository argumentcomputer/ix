import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.PinnedProductionVerifier
import Ix.Cert.MultiStark.Ep1PureVerifier
import Ix.Cli.PureStarkVerifier
import Ix.Cli.ClaimPolicy

/-! # Pure-Lean Protocol `v6` STARK Verifier Kernel Installer (`Ix.Cli.PureStarkVerifierKernel`)

Joins the Mathlib-free certified Protocol `v6` batch verifier
(`Ix.Cert.MultiStark.verifyBatchBytesTensorCapped`, outside the `module` system)
with the CLI bridge (`Ix.Cli.PureStarkVerifier`), following the exact pattern of
`Ix.Cli.TableAdmissionKernel` and `Ix.FormalCompiler`.

In addition to `verifyBatchBytesTensorCapped` (Release 0.5 security floor, active-preprocessed
parity, Tier-2 tensor challenge cap `kCol + kOpen ≤ 32`), this kernel enforces **exact
Rust-parity `K`-lane logical row-weight accounting** (`circuitRowWeightFull`,
`validateWeightedBatchRowsFull`, matching `crates/aiur/src/trace/stark/batch.rs`
and `Aiur.Optimized.Vectorize.Plan.weightedRowCount`):
- `1` for preprocessed fixed-table circuits;
- `K = romLanes w` for vectorized `<ROM:w>` circuits (both segmented `MEMSEG = 16` and
  unsegmented `ROM = 2`, verifying exact lookup count and `mainWidth = 1 + K * (w + 2)`);
- `max callPulls 1` (`K` for `K`-lane horizontally vectorized chips, `1` for scalar chips
  and function groups) for non-preprocessed, non-ROM function circuits.

Importing this module automatically registers the pure-Lean verifier via `initialize`;
`Main.lean` also invokes `Ix.Cli.PureStarkVerifierKernel.install` explicitly at startup.
-/

namespace Ix.Cli.PureStarkVerifierKernel

open Ix.Cert.MultiStark
open CertiFri.P3 (Goldilocks)

/-- Aiur LogUp `CALL` channel tag (`crates/aiur/src/trace/stark.rs:117`). -/
def CALL_CHANNEL : Nat := 1

/-- Aiur LogUp `ROM` channel tag (`crates/aiur/src/trace/stark.rs:118`). -/
def ROM_CHANNEL : Nat := 2

/-- Extract the ROM payload width from a `<ROM:w>` circuit (delegated directly to
`AdmissionSpec.circuitRomWidth?`, Finding 59 Vector 4). -/
def circuitRomWidthFull? (c : SysCircuit) : Option Nat :=
  AdmissionSpec.circuitRomWidth? c.toAdmissionView

/-- True iff `lk` is a `CALL`-channel receive pull: multiplicity is `Neg (Var Main Current _)`
and `args[0]` is `Const CALL_CHANNEL`. -/
def isCallPullLookup (c : SysCircuit) (lk : CompiledLookup) : Bool :=
  let multOk := match c.nodes[lk.multiplicity]? with
    | some (GraphNode.neg inner) =>
      match c.nodes[inner]? with
      | some (GraphNode.var ColSource.main RowOffset.current _) => true
      | _ => false
    | _ => false
  let chOk := match lk.args[0]? with
    | some a0 =>
      match c.nodes[a0]? with
      | some (GraphNode.const tag) => tag.toNat == CALL_CHANNEL
      | _ => false
    | none => false
  multOk && chOk

/-- Logical entry weight per row of `c` for `MAX_BATCH_ROWS` (`2^39`) accounting
(delegated directly to `AdmissionSpec.circuitRowWeight`, Finding 59 Vector 4). -/
def circuitRowWeightFull (c : SysCircuit) : Nat :=
  AdmissionSpec.circuitRowWeight c.toAdmissionView

theorem circuitRowWeightFull_ge_one (c : SysCircuit) : 1 ≤ circuitRowWeightFull c :=
  AdmissionSpec.one_le_circuitRowWeight c.toAdmissionView

/-- Enforce the global `MAX_BATCH_ROWS` (`2^39`) bound weighted by `circuitRowWeightFull`
across every shard header of `batch` (closing Audit Gap `D1-6`). -/
def validateWeightedBatchRowsFull (sys : StarkSystem) (batch : BatchProof) : Bool :=
  Id.run do
    let mut totalRows : Nat := 0
    for h in batch.preamble.headers do
      if h.active.size != sys.circuits.size then return false
      let mut degPos : Nat := 0
      for ci in [0:sys.circuits.size] do
        let some act := h.active[ci]? | return false
        let some c := sys.circuits[ci]? | return false
        if act then
          let some ld := h.logDegrees[degPos]? | return false
          degPos := degPos + 1
          if ld + sys.params.logBlowup > 32 then return false
          totalRows := totalRows + (1 <<< ld) * circuitRowWeightFull c
          if totalRows > MAX_BATCH_ROWS then return false
      if degPos != h.logDegrees.size then return false
    return true

/-- Production byte-level verifier routing directly through the formally certified
`CertiFri.Stark.Profile.verifyBytesPinned` verifier with Ix's `validate_preamble` policy
(`stage_1_pinning = 1`, Release 0.5 security floor, active-preprocessed parity, `MEMSEG = 16`
closure pairs, full `K`-lane `CALL`-pull + `<ROM:w>` `2^39` weighted row bound, strict
zero-PoW witness admissibility, and Tier-2 tensor challenge cap `kCol + kOpen ≤ 32`). -/
def verifyBatchBytesFull (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction vkBytes claimsBytes proofBytes

/-- Production pure-Lean Protocol `v6` & transparent Endpoint 1 verifier backend routing
directly through `CertiFri.Stark.Profile.verifyBytesPinned` (`PinnedVerifier` + `Ep1PureVerifier`),
enforcing the Release 0.5 security floor, `stage_1_pinning = 1`, active-preprocessed parity,
full `K`-lane row-weight parity (`D1-6`), and Tier-2 tensor challenge cap (`kCol + kOpen ≤ 32`). -/
def backend : Ix.Cli.PureStarkVerifier.Backend where
  verifyBatchBytes vkBytes claimsBytes proofBytes :=
    verifyBatchBytesFull vkBytes claimsBytes proofBytes
  verifyEp1AiurV3 outerVkBytes claimsBytes envelope svk ivk clm hops lowering keyPolicy := do
    let (hdr, active) ←
      Ix.Cert.MultiStark.Ep1PureVerifier.verifyAiurV3Envelope
        outerVkBytes claimsBytes envelope svk ivk clm hops lowering keyPolicy
    pure {
      logBlowup := hdr.params.logBlowup
      capHeight := hdr.params.capHeight
      logFinalPolyLen := hdr.params.logFinalPolyLen
      maxLogArity := hdr.params.maxLogArity
      numQueries := hdr.params.numQueries
      commitPowBits := hdr.params.commitPowBits
      queryPowBits := hdr.params.queryPowBits
      activeCircuits := active
      shrinkerVkDigest := hdr.shrinkerVkDigest
      innerVkDigest := hdr.innerVkDigest
      claimDigest := hdr.claimDigest
      proofBytes := hdr.proofLen
    }

/-- Register the pure-Lean Protocol `v6` verifier backend with the CLI. -/
def install : IO Unit := Ix.Cli.PureStarkVerifier.install backend

initialize Ix.Cli.PureStarkVerifier.install backend

/-! ## Kernel-Checked Parity Unit Tests (`D1-6`) -/

section ParityTests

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

/-- Canonical `rom.rs` vectorized segmented `<ROM:w>` circuit (`lanes = romLanes w`), with exact
`ROM = 2` pulls, paired `MEMSEG = 16` push/pull (`base_addr` vs `base_addr + sum_active`), and all
canonical AIR `zeros`. -/
private def mkSegRomCircuit (w lanes : Nat) : SysCircuit := Id.run do
  let stride := w + 2
  let mainW := 1 + lanes * stride
  let mut nodes : Array GraphNode := #[
    .const (Goldilocks.ofNat ROM_CHANNEL),     -- 0: ROM
    .const (Goldilocks.ofNat w),               -- 1: w
    .const (Goldilocks.ofNat MEMSEG_CHANNEL),  -- 2: MEMSEG
    .const (Goldilocks.ofNat 1),               -- 3: 1
    .const (Goldilocks.ofNat lanes),           -- 4: K
    .var .main .current 0,                     -- 5: base_addr
    .var .main .next 0,                        -- 6: base_addr'
    .isTransition                              -- 7: IsTransition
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

#guard circuitRowWeightFull (mkCallPullCircuit 1) == 1
#guard circuitRowWeightFull (mkCallPullCircuit 0) == 1
#guard circuitRowWeightFull (mkCallPullCircuit 4) == 4
#guard circuitRowWeightFull (mkCallPullCircuit 8 65536) == 8
#guard circuitRowWeightFull (mkSegRomCircuit 4 8) == 8
-- F34 Vector 1 negative control: spoofed `MEMSEG`-only circuit with `zeros := #[]` is rejected!
#guard circuitMemsegWidth? (mkSpoofSegRomCircuit 4 8) == none
#guard circuitRowWeightFull (mkSpoofSegRomCircuit 4 8) == 1
#guard circuitRowWeightFull (mkUnsegRomCircuit 8 4) == 4
-- 4-lane vectorized chip across 512 shards at ld = 29: 512 * (4 * 2^29) = 2^40 > 2^39 rejected!
#guard
  let (sys, batch) := mkMultiShardBatch (mkCallPullCircuit 4) 29 512
  !validateWeightedBatchRowsFull sys batch
-- 4-lane vectorized chip across 256 shards at ld = 29: 256 * (4 * 2^29) = 2^39 ≤ 2^39 accepted!
#guard
  let (sys, batch) := mkMultiShardBatch (mkCallPullCircuit 4) 29 256
  validateWeightedBatchRowsFull sys batch

-- Shape-17 external dynamic VK admission rejects unsegmented ROM
-- and Periodic.Compact-style VKs while accepting read-only fixed-table VKs (and full StarkKey self-tests).
#guard Ix.Cert.MultiStark.StarkKey.runSelfTests.isOk == true
#guard
  let unsegRomVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk {
    mainWidth := 4, preprocessedWidth := 0, preprocessedHeight := 0,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 6,
    nodes := #[
      .const 2, .const 1, .var .main .current 0, .var .main .current 1,
      .var .main .current 2, .neg 4
    ],
    zeros := #[], lookups := #[{ multiplicity := 5, args := #[0, 1, 2, 3] }]
  }
  !(Ix.Cli.ClaimPolicy.validateExternalVkBytesPure unsegRomVk).isOk
#guard
  let periodicCompactVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk {
    mainWidth := 2, preprocessedWidth := 4, preprocessedHeight := 16,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 8,
    nodes := #[
      .const 0, .var .preprocessed .current 0, .var .preprocessed .current 2,
      .var .preprocessed .current 3, .var .main .current 0, .var .main .current 1,
      .mul 1 4, .sub 0 6
    ],
    zeros := #[], lookups := #[{ multiplicity := 7, args := #[2, 3, 5] }]
  }
  !(Ix.Cli.ClaimPolicy.validateExternalVkBytesPure periodicCompactVk).isOk
#guard
  let fixedTableVk := Ix.Cert.MultiStark.StarkKey.encodeSingleCircuitV6Vk {
    mainWidth := 1, preprocessedWidth := 2, preprocessedHeight := 16,
    maxConstraintDegree := 2, lookupGroupSize := 1, lookupPrefixLen := 5,
    nodes := #[
      .const 3, .var .preprocessed .current 0, .var .preprocessed .current 1,
      .var .main .current 0, .neg 3
    ],
    zeros := #[], lookups := #[{ multiplicity := 4, args := #[0, 1, 2] }]
  }
  (Ix.Cli.ClaimPolicy.validateExternalVkBytesPure fixedTableVk).isOk

end ParityTests

end Ix.Cli.PureStarkVerifierKernel
