import Ix.Cert.MultiStark.Verifier
import Ix.Cert.MultiStark.PinnedProductionVerifier
import Ix.Cert.MultiStark.Ep1PureVerifier
import Ix.Cert.MultiStark.V7PureVerifier
import Ix.Cert.Whir.BoundVerifier
import Ix.Cert.Whir.AccTrailer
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

`Ix.Cli.IxProdBundle` threads `backend` directly into the CLI with zero mutable `IO.Ref` state.
-/

namespace Ix.Cli.PureStarkVerifierKernel

open Ix.Cert.MultiStark
open Cryptix.CertiFRI.P3 (Goldilocks)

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
`Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned` verifier with Ix's `validate_preamble` policy
(`stage_1_pinning = 1`, Release 0.5 security floor, active-preprocessed parity, `MEMSEG = 16`
closure pairs, full `K`-lane `CALL`-pull + `<ROM:w>` `2^39` weighted row bound, strict
zero-PoW witness admissibility, and Tier-2 tensor challenge cap `kCol + kOpen ≤ 32`). -/
def verifyBatchBytesFull (vkBytes claimsBytes proofBytes : ByteArray) : Bool :=
  Ix.Cert.MultiStark.PinnedVerifier.verifyBytesPinnedProduction vkBytes claimsBytes proofBytes

/-- Production pure-Lean Protocol `v6` & transparent Endpoint 1 verifier backend routing
directly through `Cryptix.CertiFRI.Stark.Profile.verifyBytesPinned` (`PinnedVerifier` + `Ep1PureVerifier`),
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

/-- Production pure-Lean zero-FFI Protocol `v7` (`F9 00`), `v7-zk` (`F9 02`), and `CertiWHIR`
(`F9 04` / `F9 05`) verifier backend routing directly through `Ix.Cert.MultiStark.V7PureVerifier`
(`Cryptix.CertiFRI` + `Cryptix.CertiWHIR`, zero FFI). `verifyWhirEnvelope` fails closed
unconditionally in Ix 0.6.0; `verifyWhirPcsDiagnostic` is strictly for explicit non-release
PCS-only diagnostics (`ix dev verify --diagnostic-pcs-only`). -/
def v7Backend : Ix.Cli.PureStarkVerifier.V7Backend where
  verifyV7Bytes := Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7Bytes
  verifyV7ZkBytes := Ix.Cert.MultiStark.V7PureVerifier.verifyProtocolV7ZkBytes
  verifyV7Envelope := Ix.Cert.MultiStark.V7PureVerifier.verifyV7EnvelopeBytes
  verifyWhirEnvelope := Ix.Cert.MultiStark.V7PureVerifier.verifyWhirEnvelopeBytes
  verifyWhirPcsDiagnostic := Ix.Cert.MultiStark.V7PureVerifier.verifyWhirPcsEnvelopeDiagnostic
  verifyWhirV2Envelope := Ix.Cert.Whir.BoundVerifier.verifyBoundWhirEnvelopeV2Bytes
  vkAuthDigest64OfKeyBytes := fun vkBytes =>
    (Ix.Cert.MultiStark.V7PureVerifier.v7VkAuthDigest64OfKeyBytes vkBytes).map (·.toBytes)
  hop25NarrowClaimsBytes := fun busCode claims =>
    Ix.Cert.Whir.BoundVerifier.hop25NarrowClaimsBytes busCode claims
  verifyIxCertAccElfBytes := fun elfImage cliPol =>
    let pol : Ix.Cert.Whir.AccTrailer.IxCertAccPolicy := {
      requireZk := cliPol.requireZk
      requireSeccomp := cliPol.requireSeccomp
      requireUniquePtNote := cliPol.requireUniquePtNote
      allowedSyscallMask := cliPol.allowedSyscallMask
      maxStackBytes := cliPol.maxStackBytes
      expectedSourceRoot? := cliPol.expectedSourceRoot?
      expectedNoteRoot? := cliPol.expectedNoteRoot?
      expectedCompilerProfile? := cliPol.expectedCompilerProfile?
      expectedAbiTag? := cliPol.expectedAbiTag?
      expectedPinnedVk := cliPol.expectedPinnedVk
    }
    (Ix.Cert.Whir.AccTrailer.verifyIxCertAccElf elfImage pol).map (·.acc.verifiedWhir.header)
  verifyIxCertAccBytes := fun trailerBytes coreBytes cliPol =>
    let pol : Ix.Cert.Whir.AccTrailer.IxCertAccPolicy := {
      requireZk := cliPol.requireZk
      requireSeccomp := cliPol.requireSeccomp
      requireUniquePtNote := cliPol.requireUniquePtNote
      allowedSyscallMask := cliPol.allowedSyscallMask
      maxStackBytes := cliPol.maxStackBytes
      expectedSourceRoot? := cliPol.expectedSourceRoot?
      expectedNoteRoot? := cliPol.expectedNoteRoot?
      expectedCompilerProfile? := cliPol.expectedCompilerProfile?
      expectedAbiTag? := cliPol.expectedAbiTag?
      expectedPinnedVk := cliPol.expectedPinnedVk
    }
    (Ix.Cert.Whir.AccTrailer.verifyIxCertAccDetachedElf trailerBytes coreBytes pol).map
      (·.verifiedWhir.header)
  verifyIxFfiAccBytes := fun trailerBytes coreBinaryBytes cliPol =>
    let pol : Ix.Cert.Whir.AccTrailer.IxFfiAccPolicy := {
      requireZk := cliPol.requireZk
      expectedFfiExport? := cliPol.expectedFfiExport?
      expectedAbiSignature? := cliPol.expectedAbiSignature?
      expectedSandboxManifest? := cliPol.expectedSandboxManifest?
      expectedPinnedVk := cliPol.expectedPinnedVk
    }
    (Ix.Cert.Whir.AccTrailer.verifyIxFfiAcc trailerBytes coreBinaryBytes pol).map
      (·.verifiedWhir.header)

end Ix.Cli.PureStarkVerifierKernel
