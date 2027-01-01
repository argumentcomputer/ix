import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiCircuitEngine
import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E

/-!
# Explicit-Chain `k`-Hop (`4`-Hop / `8`-Hop) & Shipped Per-Chip Fused + Stream-Eliminated QRO Capstones

Submodule 5 of `Refine.EndToEnd.CompiledIxVMFullQrom` (parallel sibling to `ShardedTopo`,
`FourCircuit`, and `NoFalse`):
- Section 5: 10 explicit-chain `k`-hop (`compactFourHops = 4` & `maxAiurHops = 8`) single-shared-QRO
  headlines (`IxVM + k/4/8-hop EP1` at `61.5b` & `64.0b`, plus `Aggr + IxVM + k/8-hop EP1` across
  `Catalog`, `DynamicLink`, and `LinkedCheckEnv`).
- Section 5B: `DriverIxVMSetupPerChipFull`, `exists_driverIxVMSetupPerChipFull`, and 10 shipped
  per-chip fused + stream-eliminated (`_withCap_fused_stream_fromExport_perChip`) QRO capstones.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMFullQrom

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Pruned Cryptix.CertiFRI.P3.GoldilocksExt3 Cryptix.CertiFRI.Qrom
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark
open Cryptix.CertiFRI.Stark (System BatchBounds Profile ShardHeader BatchPreamble secondMessage)
open Cryptix.CertiFRI.P3.Wire (Key decodeKey)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge
open Ix.Cert.Security
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (CertifiedCutoverReport evaluateCertifiedCutoverChecks certifiedCutoverChecks_opt_implies_hyps
   certifiedCutoverChecks_fusedStream_implies_hyps
   checkActivePtrEqCtorBounded activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain
open IxCCAiur.IxVM.CompiledEndToEnd
open IxCCAiur.IxVM.CompiledDriverBridge
open IxCCAiur.IxVM.Wire (DigestWords Addr64)
open IxCCAiur.IxVM.IxonWire (WRoleTable)
open IxCCAiur.IxVM.PartitionGlue (ParamsByteListOk)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   VerifiedFrontendProgramBoundedArgsWithCap verifiedFrontendProgramBoundedArgsWithCap_of_certifiedBelow
   frontendIxVMComposedConclusion_of_conclusions)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound CompiledAggrStepWitness)
open IxCCAiur.IxVM.AxiomsTreeSemantics (ClaimBytesCollision)
open Refine.EndToEnd.CompiledIxVMAggrE2E (ShardedPartitionGluedOutcome)
open Refine.EndToEnd.CompiledIxVMOuterE2E (OuterTiling2NarrowMirrorLenientHolds)
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops MultiHopNarrowMirrorHolds)
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom

universe u


/-! ## Section 5: Explicit-Chain `k`-Hop (`compactFourHops = 4` & `maxAiurHops = 8`)
    Single-Shared-QRO Headlines (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`) -/

/-- Unified explicit-chain `k`-hop full-cap (`~61.5b`-per-term) single-shared-QRO conclusion
composing Compiled `IxVM` (`VSet.{u}`) with an arbitrary `k`-hop constructive bridge-free
`LeanTiling2V1` outer chain (`MultiHopNarrowMirrorHolds`) over ONE shared
`MultiHopWithInnerSpongeQuery` with exact uninflated `(k + 1)`-term sum bound.
Honest scope: all `k` hop proofs `attemptO ds a j` are explicitly output by the quantum adversary
(ZERO `ChildKnowledgeAfter` quantum rewinding overclaiming). -/
def MultiHopIxVMQrom61_5Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ^ 2 ≤ 2 ^ 123)
    (_hQO : ∀ j : Fin k, (Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i))) ^ 2 ≤ 2 ^ 123)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        (∀ j : Fin k, QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
          H (dO_H j) (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          (∀ j : Fin k, QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) ^ 2) / (2 : ℝ) ^ 123)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion composing Compiled `IxVM`
(`VSet.{u}`) with an arbitrary `k`-hop constructive bridge-free `LeanTiling2V1` outer chain
(`MultiHopNarrowMirrorHolds`) over ONE shared `MultiHopWithInnerSpongeQuery`. -/
def MultiHopIxVMQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion composing Compiled Aggregator
(`AggrConcl`), Compiled `IxVM` (`VSet.{u}`), and an arbitrary `k`-hop constructive bridge-free
`LeanTiling2V1` outer chain (`MultiHopNarrowMirrorHolds`) over ONE shared
`MultiHopWithTwoInnerSpongeQuery` (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`!). -/
def MultiHopAggrIxVMQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := multiHopTwoInnerStepMax BA BV BO
  let chunkMax := multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO
  let rowMax := multiHopTwoInnerRowMax sysA sysV sysO
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvA NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysV TV +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysA TA +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptA attemptV : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dA_H, dV_H, dO_H)
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ (aDig bDig : Digest8) (dV : Digest16),
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (AggrConcl aDig bDig ∧
             IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTA := fixedRootQueries starkModel sysA TA
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvA + 2 * NTA + ((NTV + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((NTA + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTA + NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

section ExplicitMultiHopQrom

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    false false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true false profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV false rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (c23V : CertifiedBindings23Cert (functionsOnly lV.firWork) lV.lowered.cert lV.bigNatPlan
    lV.prepared.environment.source bindSlopeV bindSlackV maxDepthV)
  (hBindFidsV : ∀ fid ∈ lV.boundFunIds, fid ∈ c23V.bindings23.map Prod.fst)
  {groupsV : List (String × List String)} {idV : String → Except String Nat}
  {certV : CompiledCertOf lV.prepared.environment.source lV.entry idV}
  {exV : Aiur.Execution.Export Fp} {entryIdxV : Nat}
  {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildExportedOf lV.prepared.environment.source lV.entry groupsV = .ok ⟨idV, certV⟩)
  (hexV : lV.prepared.environment.source.exportExecution [lV.entry] = .ok exV)
  (hkV : formalKeyOfCertOf certV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV : groupedCallDepth rowCapV certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepthV)
  (hHfuelV : checkStaticHfuelParametric false rowCapV fuelEraseMinV
    certV.compiled.inlined.program.functions.length certV.compiled.inlined.maxExpandDepth
    bindSlopeV bindSlackV
    (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      rowCapV) 0 constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables) = true)

include hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled
`IxVM` (`VSet.{u}`) + Constructive Bridge-Free `LeanTiling2V1` (`MultiHopNarrowMirrorHolds`):**
ZERO `ChildKnowledgeAfter`, ZERO `OuterTiling2SingleMirrorBridge`, exact uninflated `(k + 1)`-term
sum bound over ONE shared `MultiHopWithInnerSpongeQuery`! -/
theorem compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j : Fin k, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j : Fin k, (sysO j).admissible = true)
    (hpinOkO : ∀ j : Fin k,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hadmO j)).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (Internal.le_multiHopInnerStepMax_in BV BO)
    (Internal.le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (Internal.le_multiHopInnerRowMax_in sysV sysO)
    (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (Internal.queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) ^ 2) /
            (2 : ℝ) ^ 123) := fun j =>
    ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ (sysO j) (TO j) (BO j)
      (hadmO j) (hmainOkO j) (hTO j)
      (Internal.le_multiHopInnerStepMax_hop BV BO j)
      (Internal.le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (Internal.le_multiHopInnerRowMax_hop sysV sysO j)
      (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (Internal.queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots hwidth hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
      (hfriO j) (hpinOkO j) ((le_max_right _ _).trans hslots)
  refine (Internal.multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno => hcon.2 j ⟨(hQO_acc j).1, (hQO_acc j).2.1, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j) (hFBO j)⟩

/-- **Concrete 4-Hop (`compactFourHops = 4`) Explicit-Chain Single-Shared-QRO Full-Cap
(`~61.5b`-per-term) Compiled `IxVM` + Constructive Bridge-Free `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    {sysO : Fin compactFourHops → System Goldilocks Digest}
    {TO : Fin compactFourHops → FixedTrace Goldilocks}
    {BO : Fin compactFourHops → BatchBounds}
    (LO : (j : Fin compactFourHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j, (sysO j).admissible = true)
    (hpinOkO : ∀ j,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV compactFourHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    compactFourHops LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO

/-- **Concrete 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS = 8`) Explicit-Chain Single-Shared-QRO
Full-Cap (`~61.5b`-per-term) Compiled `IxVM` + Constructive Bridge-Free `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hfriO : ∀ j, (sysO j).fri = FriParams.compact400KBBalanced)
    (hadmO : ∀ j, (sysO j).admissible = true)
    (hpinOkO : ∀ j,
      Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 (BO j) (sysO j) = true)
    (hmainOkO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.mainWidthOk (sysO j) = true)
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom61_5Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hfriO hadmO hpinOkO hmainOkO hplainCO hTO

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` +
per-hop `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled `IxVM` + Constructive `LeanTiling2V1`:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (Internal.le_multiHopInnerStepMax_in BV BO)
    (Internal.le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (Internal.le_multiHopInnerRowMax_in sysV sysO)
    (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (Internal.queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (Internal.le_multiHopInnerStepMax_hop BV BO j)
      (Internal.le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (Internal.le_multiHopInnerRowMax_hop sysV sysO j)
      (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (Internal.queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 (hQO j) (hNvO j)
      (fun ds a => attemptO ds a j)
  refine (Internal.multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Concrete 4-Hop (`compactFourHops = 4`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term (`IxVm2p23` + 4× `Ep1V6Tiling2SingleShape`) Compiled `IxVM` + `LeanTiling2V1` Headline.** -/
theorem compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin compactFourHops → System Goldilocks Digest}
    {TO : Fin compactFourHops → FixedTrace Goldilocks}
    {BO : Fin compactFourHops → BatchBounds}
    (LO : (j : Fin compactFourHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV compactFourHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV compactFourHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

/-- **Concrete 8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS = 8`) Explicit-Chain Single-Shared-QRO
Concrete `64.0b`-per-term (`IxVm2p23` + 8× `Ep1V6Tiling2SingleShape`) Compiled `IxVM` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

section AggrMultiHopQrom64

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)
  {BA BV : BatchBounds}
  (hshapeA : Aggr2p22_16ShShape sysA BA)
  (hshapeV : IxVm2p23_4096ShShape sysV BV)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV

private theorem multihop_aggr_ixvm_qrom64_core
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base) AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_multiHopTwoInnerStepMax_1 BA BV BO)
    (Internal.le_multiHopTwoInnerChunkMax_1 sysA BA sysV BV sysO BO)
    (Internal.le_multiHopTwoInnerRowMax_1 sysA sysV sysO)
    (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) Prod.fst _
    (Internal.queryBound_multiHopTwoInnerKeygenComp_1 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst
      (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (Internal.le_multiHopTwoInnerStepMax_2 BA BV BO)
    (Internal.le_multiHopTwoInnerChunkMax_2 sysA BA sysV BV sysO BO)
    (Internal.le_multiHopTwoInnerRowMax_2 sysA sysV sysO)
    (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) (fun p => p.2.1) _
    (Internal.queryBound_multiHopTwoInnerKeygenComp_2 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H
            let d := dout.2.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopTwoInnerStepMax BA BV BO)
                (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
                (multiHopTwoInnerRowMax sysA sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (Internal.le_multiHopTwoInnerStepMax_hop BA BV BO j)
      (Internal.le_multiHopTwoInnerChunkMax_hop sysA BA sysV BV sysO BO j)
      (Internal.le_multiHopTwoInnerRowMax_hop sysA sysV sysO j)
      (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
      (default, default, fun _ => default) (fun p => p.2.2 j) _
      (Internal.queryBound_multiHopTwoInnerKeygenComp_hop sysA TA BA sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2.2 j)
        (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
      hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
      hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
  refine (Internal.multiHopTwoInner_combine_qrom s₀ sysA TA BA sysV TV BV sysO TO BO hA hV hO
    fun H a hBad => ?_)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysA TA (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        sharedFixedRootH s₀ sysV TV (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (Internal.lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete `64.0b`-per-term Shape-16
`Catalog` (`.ixc`) + Compiled `IxVM` + Constructive `LeanTiling2V1` Headline (ZERO
`ChildKnowledgeAfter`, ZERO `MirrorBridge`!).** -/
theorem compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    k LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM` + Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hWf hStep

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-17 `DynamicLink` (DLC) + Compiled `IxVM` + Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term Shape-18 Mode 1/3a `LinkedCheckEnv` + Compiled `IxVM` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    MultiHopAggrIxVMQrom64Conclusion (rowCapV := rowCapV) (lV := lV) hΩ
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end AggrMultiHopQrom64

end ExplicitMultiHopQrom


/-! ## Section 5B: Shipped Per-Chip Fused + Stream-Eliminated (`IxVM-C`) Full-Stack, `ShardedTopo`,
    Explicit `no-False`, & Explicit-Chain Multi-Hop Standard-QRO Capstones
    (`_withCap_fused_stream_fromExport_perChip`) -/

/-- Bundled per-chip fused + stream-eliminated (`IxVM-C`) driver setup facts reused across
`CompiledIxVMFullQrom` and `CompiledIxVMShippedOuterQrom`. -/
structure DriverIxVMSetupPerChipFull
    (rowCap : Nat) (l : TypedLinked)
    {id : String → Except String Nat}
    (pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id)
    (ex : Aiur.Execution.Export Fp) (entryIdx : Nat)
    (key : Key) (sys : System Goldilocks Digest)
    (packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray) where
  hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared)
  hPinFacts : IxVMKeyPinFactsPerChip pc ex packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest
  hClaimLen : ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen key)
  hImported : (Pinned.aiurProfile key).keyChecksPinnedImported .binary vkBytes
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
    false true = true
  L : ProgramLink l.prepared.environment.source l.entry key sys
    (FixedTables.fixedTrace sys (fixedSourceOf ZMod.val (certBytecodeOf pc.cert ex)).fixedTables)
    entryIdx (fun d : Digest16 => (List.ofFn d).map .field) (fun d : Digest16 => List.ofFn d)
  hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source l.entry L.cert
  hUnit : L.result = .tuple []
  hfixedOk : sys.FixedOk
  hplainC : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sys = true
  hbs : Pinned.pinnedBuild key = some sys
  hcpow : sys.fri.commitPowBits ≤ 32

/-- Constructs `DriverIxVMSetupPerChipFull` from the shipped per-chip fused + stream-eliminated
driver hypotheses (`buildFromExportPerChip`, `formalKeyOfCertPerChip`,
`checkCompiledIxVMKeyPinPerChip`, `CertifiedIxVMLinkedBelowStream`). -/
theorem exists_driverIxVMSetupPerChipFull
    {rowCap : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      true false false compression fuelErase fuelEraseMin deadFieldErase
      constFold partialEvalTargeted true true true profileRows = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin true rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true true true).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
    {bindSlope bindSlack maxDepth : Nat}
    (hLinked : IxCC.AiurBackend.StreamBindings.checkLinked l = true)
    (hClock : 63 ≤ bindSlope ∧ 139 ≤ bindSlack ∧ maxDepth ≤ IxCC.AiurBackend.Lower.natLimit)
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {pCfg : PerChipConfig}
    {id : String → Except String Nat}
    {pc : CompiledCertOfPerChip l.prepared.environment.source l.entry id}
    {entryIdx : Nat} {key : Key} {sys : System Goldilocks Digest}
    {packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest : ByteArray}
    (hb : buildFromExportPerChip l.prepared.environment.source l.entry groups ex pCfg = .ok ⟨id, pc⟩)
    (hk : formalKeyOfCertPerChip pc ex entryIdx = .ok key)
    (hsys : key.toPinnedSystem = some sys)
    (hdec : decodeKey vkBytes = some key)
    (hkey : Pinned.keyOk key = true)
    (hplain : Pinned.keyedPlainOk key = true)
    (hfixed : Pinned.noFixedOk key = false)
    (hroot : rootChecksFields16B pc.cert
      (callableIndexFast (certBytecodeOf pc.cert ex)) entryIdx = true)
    (hpin : checkCompiledIxVMKeyPinPerChip pc ex packageBytes vkBytes sourceBytes
      pinnedPkgDigest pinnedVkDigest = true)
    (hDepthCap :
      IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
        (groupedCallDepth rowCap
          pc.cert.compiled.inlined.program.functions.length
          pc.cert.compiled.inlined.maxExpandDepth) ≤ maxDepth)
    (hHfuel :
      checkStaticHfuelParametric true rowCap fuelEraseMin
        pc.cert.compiled.inlined.program.functions.length
        pc.cert.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound pc.cert.compiled.system pc.cert.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCap)
        IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFold = true) :
    Nonempty (DriverIxVMSetupPerChipFull rowCap l pc ex entryIdx key sys
      packageBytes vkBytes sourceBytes pinnedPkgDigest pinnedVkDigest) := by
  have hElim : l.byteListElimFired = true :=
    (IxCC.AiurBackend.Driver.linkTypedWithEnv_certified_low_stream hLinkDrv).2.1
  have hGate := (strictOk_parts_fusedStream_cdb hStrict).1
  have hPtrEq := (strictOk_parts_fusedStream_cdb hStrict).2
  have hCut := certifiedCutoverChecks_fusedStream_implies_hyps l fuelEraseMin rootIdx (some fr)
    constFold hElim hGate
  obtain ⟨_, _, _, sel, hfind, hname⟩ := hCut.aliasSelected
  have hentries : l.prepared.entries = [l.entry] :=
    linkTypedWithEnv_stream_prepared_entries_eq hLinkDrv ⟨sel, hfind, hname⟩
  have hMod : Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) :=
    ⟨pc.cert.toModulesArtifact l.prepared hentries⟩
  have hroot' := hroot
  rw [callableIndexFast_eq] at hroot'
  obtain ⟨hfacts, hclaimLen, himported, hcommit, L, hLres, hLcert⟩ :=
    compiled_package_sound_fromExport_per_chip hb hk hsys hdec hfixed
      (rootFactsFields16_of_checks hroot') hpin
  have hLUnit : L.result = .tuple [] := hLres.trans (rootFactsFields16_of_checks_result hroot')
  let c := certifiedIxVMLinkedBelowStream_of_driverCertifiedFusedStream_guarded
    hFrontDrv hLinkDrv hGate hBind hRunTrans
    ((IxCC.AiurBackend.StreamBindings.guardedLinked_of_check hLinked).sound
      hCut hClock.1 hClock.2.1 hClock.2.2)
  have hProgC : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry pc.cert :=
    verifiedIxVMProgramBoundedArgsWithCap_of_certifiedBelowStream_fused c pc.cert
      (bigPtrEqClockBudgetRelative_of_cutoverFusedStream_checkActivePtrEq hElim hGate hPtrEq)
      hDepthCap hHfuel
  have hProgL : VerifiedIxVMProgramFields16BoundedWithCap rowCap l.prepared.environment.source
      l.entry L.cert :=
    Internal.verifiedIxVMProgram_cast_fullQrom hLcert hProgC
  have hplainC := Internal.constraintsPlainOk_of_keyedPlainOk_fullQrom hsys hcommit hplain hfixed
  obtain ⟨_, _, sys', hsys', hbs, -, hadm, _, _⟩ := Pinned.keyOk_checks hkey
  rw [hsys] at hsys'
  cases hsys'
  obtain ⟨_, _, _, hcpow, _, _, _⟩ := keyOk_to_innerV6_checked hkey hsys
  exact ⟨{
    hMod := hMod
    hPinFacts := hfacts
    hClaimLen := hclaimLen
    hImported := himported
    L := L
    hProgL := hProgL
    hUnit := hLUnit
    hfixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadm).1
    hplainC := hplainC
    hbs := hbs
    hcpow := hcpow }⟩

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`IxVm2p23_4096ShShape` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion for shipped per-chip
`IxVM-C` (`CompiledCertOfPerChip`, `IxVMKeyPinFactsPerChip`). -/
def MultiHopIxVMQrom64ConclusionPerChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := multiHopInnerStepMax BV BO
  let chunkMax := multiHopInnerChunkMax sysV BV sysO BO
  let rowMax := multiHopInnerRowMax sysV sysO
  IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysV.fri.numQueries + 1) 59 ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithInnerSpongeQuery sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptV : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × (Fin k → Digest) →
      MultiHopWithInnerSpongeQuery sysV BV sysO BO × (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dV_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ dV : Digest16,
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dV_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ dV : Digest16,
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

/-- Unified explicit-chain `k`-hop concrete `64.0b`-per-term (`Aggr2p22 + IxVm2p23` + per-hop
`Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) single-shared-QRO conclusion for shipped per-chip
`IxVM-C` (`CompiledCertOfPerChip`, `IxVMKeyPinFactsPerChip`). -/
def MultiHopAggrIxVMQrom64ConclusionPerChip
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapV : Nat} {lV : TypedLinked} {idV : String → Except String Nat}
    (pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (k : ℕ) (sysO : Fin k → System Goldilocks Digest)
    (TO : Fin k → FixedTrace Goldilocks) (BO : Fin k → BatchBounds)
    (basesO : Fin k → Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  letI : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := multiHopTwoInnerStepMax BA BV BO
  let chunkMax := multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO
  let rowMax := multiHopTwoInnerRowMax sysA sysV sysO
  IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × (Fin k → Digest) → ℕ →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds step, IsUnitary (advU ds step))
    {ψ0 : QState (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvA NvV : ℕ} {NvO : Fin k → ℕ}
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysV TV +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysA TA +
        ∑ j : Fin k, fixedRootQueries starkModel (sysO j) (TO j)) ≤ 2 ^ 64)
    (_hQO : ∀ j : Fin k, Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
      (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
        ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i)) ≤ 2 ^ 64)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvO : ∀ j : Fin k,
      (BO j).toBounds.shards * shardQueriesPinnedSponge (sysO j) (BO j).toBounds 32 ≤ NvO j)
    (attemptA attemptV : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    (attemptO : Digest × Digest × (Fin k → Digest) →
      MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      Fin k → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
        let ds := (dA_H, dV_H, dO_H)
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        (∀ j : Fin k,
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
            H (dO_H j) (attemptO ds a j) ∧
          BatchLogDegLE 23 (attemptO ds a j)) ∧
        ∃ (aDig bDig : Digest8) (dV : Digest16),
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          ¬ (AggrConcl aDig bDig ∧
             IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
             MultiHopNarrowMirrorHolds basesO
               (fun j => (attemptO ds a j).batch.preamble)))],
    let NTA := fixedRootQueries starkModel sysA TA
    let NTV := fixedRootQueries starkModel sysV TV
    let NTO := fun j : Fin k => fixedRootQueries starkModel (sysO j) (TO j)
    (1 / (Fintype.card
        (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := fun j : Fin k => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          (∀ j : Fin k,
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ (sysO j) (BO j)
              H (dO_H j) (attemptO ds a j) ∧
            BatchLogDegLE 23 (attemptO ds a j)) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            ¬ (AggrConcl aDig bDig ∧
               IxVMCompiledConclusion Ix.Kernel.VSet.{u} dV ∧
               MultiHopNarrowMirrorHolds basesO
                 (fun j => (attemptO ds a j).batch.preamble)))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   fun j => sharedFixedRootH s₀ (sysO j) (TO j) stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) *
        (((Q + NvA + 2 * NTA + ((NTV + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) *
        (((Q + NvV + 2 * NTV + ((NTA + ∑ j : Fin k, NTO j : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2) +
      ∑ j : Fin k,
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * NTO j +
            ((NTA + NTV + ∑ i ∈ Finset.univ.erase j, NTO i : ℕ) : ℝ) : ℝ) / 2 ^ 64) ^ 2)

section FullQromPerChip

variable
  (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {rowCapV : Nat}
  {bytesV : ByteArray} {equationsV : Lean.Json} {rootsV : List String}
  {noInlineAddrsV : List IxCC.Ixon.Address} {limitsV : Ix.Kernel.Admission.Limits}
  {frontOptsV : FrontOptions} {frV : Front}
  (hFrontDrvV : frontCertified bytesV equationsV rootsV noInlineAddrsV limitsV frontOptsV = .ok frV)
  {envV? : Option IxCC.Ixon.V3.Env} {rootIdxV : Nat} {schedV : CircuitSchedule}
  {compressionV : CompressionOptions} {fuelEraseV : Bool} {fuelEraseMinV : Nat}
  {deadFieldEraseV constFoldV partialEvalTargetedV : Bool} {lV : TypedLinked}
  (hLinkDrvV : linkTypedWithEnv envV? frV.levels.src frV.levels.fir rootIdxV schedV
    true false false compressionV fuelEraseV fuelEraseMinV deadFieldEraseV
    constFoldV partialEvalTargetedV true true true profileRows = .ok lV)
  (hStrictV : (evaluateCertifiedCutoverChecks lV fuelEraseMinV true rootIdxV (some frV)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFoldV true true true).strictOk = true)
  {manifestRootV : IxCC.Src.CId} {transCIdsV : PureVerifyCIds}
  (hBindV : checkTranslatorBinding frV.levels frV.input.env rootIdxV manifestRootV transCIdsV = true)
  (hRunTransV : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run frV.levels.src k manifestRootV
      [encVerifyParams transCIdsV p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlopeV bindSlackV maxDepthV : Nat}
  (hLinkedV : IxCC.AiurBackend.StreamBindings.checkLinked lV = true)
  (hClockV : 63 ≤ bindSlopeV ∧ 139 ≤ bindSlackV ∧ maxDepthV ≤ IxCC.AiurBackend.Lower.natLimit)
  {groupsV : List (String × List String)} {exV : Aiur.Execution.Export Fp}
  {pCfgV : PerChipConfig}
  {idV : String → Except String Nat}
  {pcV : CompiledCertOfPerChip lV.prepared.environment.source lV.entry idV}
  {entryIdxV : Nat} {keyV : Key} {sysV : System Goldilocks Digest}
  {packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray}
  (hbV : buildFromExportPerChip lV.prepared.environment.source lV.entry groupsV exV pCfgV = .ok ⟨idV, pcV⟩)
  (hkV : formalKeyOfCertPerChip pcV exV entryIdxV = .ok keyV)
  (hsysV : keyV.toPinnedSystem = some sysV)
  (hdecV : decodeKey vkBytesV = some keyV)
  (hkeyV : Pinned.keyOk keyV = true)
  (hplainV : Pinned.keyedPlainOk keyV = true)
  (hfixedV : Pinned.noFixedOk keyV = false)
  (hrootV : rootChecksFields16B pcV.cert (callableIndexFast (certBytecodeOf pcV.cert exV)) entryIdxV = true)
  (hpinV : checkCompiledIxVMKeyPinPerChip pcV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV = true)
  (hDepthCapV :
    IxCC.AiurBackend.InlineFuseDriverBridge.inlineFuseDepthBound
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth
      (groupedCallDepth rowCapV
        pcV.cert.compiled.inlined.program.functions.length
        pcV.cert.compiled.inlined.maxExpandDepth) ≤ maxDepthV)
  (hHfuelV :
    checkStaticHfuelParametric true rowCapV fuelEraseMinV
      pcV.cert.compiled.inlined.program.functions.length
      pcV.cert.compiled.inlined.maxExpandDepth
      bindSlopeV bindSlackV
      (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (activePtrEqSlack (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
      (effectiveRomDepthBound pcV.cert.compiled.system pcV.cert.specialized.program.enums
        (activePtrEqSlope (functionsOnly lV.firWork) lV.lowered.cert lV.resolvedSched lV.bigNatPlan)
        rowCapV)
      IxCC.AiurBackend.InlineFuseDriverBridge.u32SpecDepth constFoldV = true)
  (hTV : fixedTraceOk sysV
    (FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables) = true)

include hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
  hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV

/-- **Shipped Per-Chip (`IxVM-C`) Single-Circuit Zero-Loss `ShardedTopo` Standard-QRO Concrete
`64.0b` (`IxVm2p23_4096ShShape`, `BatchLogDegLE 23`):** ZERO factor-of-`(m + 1)` union-bound loss
across `1` binding leaf + `m` shard leaves. -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots) (_hslots : sysV.fri.numQueries + 1 ≤ slots) (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest → ℕ →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (SharedSpongeQuery stepMax chunkMax rowMax ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ d k, IsUnitary (advU d k))
      {ψ0 : QState (SharedSpongeQuery stepMax chunkMax rowMax ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvV : ℕ} (m : ℕ)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptBind : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest →
        SharedSpongeQuery stepMax chunkMax rowMax × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind dV_H a) ∧
          BatchLogDegLE 23 (attemptBind dV_H a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j) ∧
            BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
          ∃ (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))],
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
  let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
  let rowMax := pinnedSpongeRowMax sysV 3 3
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    le_rfl le_rfl le_rfl (Internal.singleKeygenCompFull stepMax chunkMax rowMax sysV TV) default id 0
    (by simpa using Internal.queryBound_singleKeygenCompFull stepMax chunkMax rowMax sysV TV)
    (fun H => Internal.run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H)
    hfslots hslots (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth
    hAdvU hψ0 (m + 1) (by simpa using hQV) hNvV
    (fun d a => attemptBind d a :: List.ofFn (attemptShard d a))
    (fun _ _ => by simp)
  have hSumEq :
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) =
      (1 / (Fintype.card
          (SharedSpongeQuery stepMax chunkMax rowMax → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H, measProb (fun a =>
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind dV_H a) ∧
            BatchLogDegLE 23 (attemptBind dV_H a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
                BV H dV_H (attemptShard dV_H a j) ∧
              BatchLogDegLE 23 (attemptShard dV_H a j)) ∧
            ∃ (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind dV_H a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard dV_H a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs))
            (runWithOracle H (advU ((Internal.singleKeygenCompFull stepMax chunkMax rowMax sysV TV).run H))
              (permOracleV pinnedOpY) ψ0 Q) := by
    congr 1
    refine Finset.sum_congr rfl fun H _ =>
      Internal.measProb_congr_pred_full (fun _ => Iff.rfl) (by rw [Internal.run_singleKeygenCompFull s₀])
  rw [hSumEq]
  refine (Internal.avg_measProb_mono_full (fun H a hBad => ?_) hV).trans_eq (by push_cast; ring)
  obtain ⟨hQB, hDegB, hQS, bindRef, b, shardSpecs, dB, dS, hBindDe, hclB, hDigB, hShards, hTopo,
    hNot⟩ := hBad
  have hrun := Internal.run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H
  dsimp only
  rw [hrun]
  refine ⟨fun pa hmem => ?_, ?_⟩
  · rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB.1, hQB.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS j).1.1, (hQS j).1.2.1, (hQS j).2⟩
  · by_contra hAllFB
    push Not at hAllFB
    have hFBB := hAllFB (attemptBind (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a)
      List.mem_cons_self
    have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB
      (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB.2.1) hclB hFBB
    have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
      compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS j).1
        (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS j).1.2.1) (hShards j).1
        (hAllFB (attemptShard (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a j)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact hNot (shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo)

/-- **Shipped Per-Chip (`IxVM-C`) 2-Circuit Single-Shared-QRO Concrete `~63.5b`
(`Ep1V6Tiling2SingleShape + IxVm2p23_4096ShShape`, `BatchLogDegLE 23`) `CheckEnv` `no-False`
+ Constructive Bridge-Free `LeanTiling2V1` Option C:** lifts
`CompiledIxVMOuterQrom.compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptV : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            ∃ (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptV _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptV)
  obtain ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, refClaim, refRoleBytes, refConstBytes, rt, falseAddr,
    hclV, hFalse, hNot⟩ := hE
  exact ⟨hQO_acc, hDegO, hQV_acc, hDegV, dV, hclV, fun ⟨hMir, hConc⟩ =>
    hNot ⟨hMir, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse⟩⟩

/-- **Shipped Per-Chip (`IxVM-C`) 2-Circuit Three-Attempt Single-Shared-QRO Concrete `~63.5b`
Two-Run `Binding + CheckEnv` `no-False` + Constructive Bridge-Free `LeanTiling2V1` Option C:**
lifts `CompiledIxVMOuterQrom.compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := twoCircuitStepMax BO BV
    let chunkMax := twoCircuitChunkMax sysO BO sysV BV
    let rowMax := twoCircuitRowMax sysO sysV
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max 59 (sysV.fri.numQueries + 1) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysO BO sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvO NvV : ℕ}
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + 2 * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO ≤ 2 ^ 64)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptO attemptB attemptA : Digest × Digest →
        TwoCircuitSpongeQuery sysO BO sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dO_H, dV_H)
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptB ds a) ∧
          BatchLogDegLE 23 (attemptB ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
            IsFalseBindingAndCheckEnvClaimFor dB dA
              refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
               @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
               @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                 (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                 dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))],
      let NTO := fixedRootQueries starkModel sysO TO
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysO BO sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dO_H, dV_H)
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptB ds a) ∧
            BatchLogDegLE 23 (attemptB ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            ∃ (dB dA : Digest16) (refClaimB refClaimT refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptB ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              batchClaimsFp (attemptA ds a).batch.preamble = [claimFp entryIdxV dA] ∧
              IsFalseBindingAndCheckEnvClaimFor dB dA
                refClaimB refClaimT refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble ∧
                 @IxVMTwoRunCheckEnvConclusion.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) dA dB ∧
                 @IxVMNoFalseBindingAndCheckEnvCollision.{u + 1} Ix.Kernel.VSet.{u}
                   (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ)
                   dB dA refClaimB refClaimT refRoleBytes refConstBytes rt))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvO + 2 * NTO + NTV : ℝ) (Q + 2 * NvV + 2 * NTV + NTO : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨hMod, hPin, hCl, hImp, hBound⟩ :=
    compiled_ixvm_two_run_ep1_tiling2_single_narrow_qrom63_5_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO hshapeV
  refine ⟨hMod, hPin, hCl, hImp, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvO NvV hQO hQV hNvO hNvV attemptO attemptB attemptA _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQO hQV hNvO hNvV attemptO attemptB attemptA)
  obtain ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, refClaimB, refClaimT,
    refRoleBytes, refConstBytes, rt, falseAddr, hclB, hclA, hFalse, hNot⟩ := hE
  refine ⟨hQO_acc, hDegO, hQB_acc, hDegB, hQA_acc, hDegA, dB, dA, hclB, hclA,
    fun ⟨hMir, hTwo⟩ => ?_⟩
  have hTwoCE := ixvmTwoRunCheckEnvConclusion_of_conclusions Ix.Kernel.VSet.{u} hTwo.1 hTwo.2.1
  exact hNot ⟨hMir, hTwoCE, ixvmNoFalseBindingAndCheckEnvCollision_of_twoRun_VSet hΩ hTwoCE hFalse⟩

/-- **Shipped Per-Chip (`IxVM-C`) Arbitrary `k`-Hop Explicit-Chain Single-Shared-QRO Concrete
`64.0b`-per-term (`IxVm2p23` + `k`× `Ep1V6Tiling2SingleShape`) Compiled `IxVM-C` + `LeanTiling2V1`:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1! -/
theorem compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV k sysO TO BO (fun j => (LO j).base) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV NvO hQV hQO hNvV hNvO attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (Internal.le_multiHopInnerStepMax_in BV BO)
    (Internal.le_multiHopInnerChunkMax_in sysV BV sysO BO)
    (Internal.le_multiHopInnerRowMax_in sysV sysO)
    (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default) Prod.fst _
    (Internal.queryBound_multiHopInnerKeygenComp_in sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithInnerSpongeQuery sysV BV sysO BO → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H
            let d := dout.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopInnerStepMax BV BO)
                (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (Internal.le_multiHopInnerStepMax_hop BV BO j)
      (Internal.le_multiHopInnerChunkMax_hop sysV BV sysO BO j)
      (Internal.le_multiHopInnerRowMax_hop sysV sysO j)
      (Internal.multiHopInnerKeygenComp sysV TV BV sysO TO BO) (default, fun _ => default)
      (fun p => p.2 j) _
      (Internal.queryBound_multiHopInnerKeygenComp_hop sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2 j) (Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H))
      hfslots ((le_max_right _ _).trans hslots) hwidth hAdvU hψ0 (hQO j) (hNvO j)
      (fun ds a => attemptO ds a j)
  refine (Internal.multiHopInner_combine_qrom s₀ sysV TV BV sysO TO BO hV hO fun H a hBad => ?_)
  obtain ⟨hQV_acc, hDegV, hQO_acc, dV, hclV, hNot⟩ := hBad
  have hrun := Internal.run_multiHopInnerKeygenComp s₀ sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBV := Classical.byContradiction fun hnv => hcon.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysV TV (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopInnerStepMax BV BO)
          (multiHopInnerChunkMax sysV BV sysO BO) (multiHopInnerRowMax sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  exact hNot ⟨compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
      (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Compiled `IxVM-C` + `LeanTiling2V1`:** -/
theorem compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip
    {BV : BatchBounds} (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true) :
    MultiHopIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV maxAiurHops sysO TO BO (fun j => (LO j).base) :=
  compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip hΩ
    hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    hshapeV maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO

section AggrFullQromPerChip

variable
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)

include linkA unitA hEntryA hsysA hkeyA hplainCA hTA

/-- **Shipped Per-Chip (`IxVM-C`) 3-Key Single-Shared-QRO Concrete `64.0b`-per-term
(`Aggr2p22_16ShShape + IxVm2p23_4096ShShape + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`)
Compiled Aggregator + Zero-Loss `ShardedTopo` + Constructive Bridge-Free EP1 `LeanTiling2V1`:**
completes all 4 production root shapes for `IxVM-C` alongside `CompiledIxVMOuterQrom` Section 4D! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ} (m : ℕ)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptBind attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
            batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
            IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
              addr64OfDigest16 dB ∧
            (∀ j : Fin m,
              batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
              Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
              IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress
                (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
            (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
              shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
              IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
              @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
            ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              Ix.Claim.de bindRef = .ok (.binding (IxCCAiur.IxVM.Wire.addressOfAddr64 IxCCAiur.IxVM.Wire.specDigest64) b) ∧
              batchClaimsFp (attemptBind ds a).batch.preamble = [claimFp entryIdxV dB] ∧
              IxCCAiur.IxVM.WireLift.addr64OfAddress (_root_.Address.blake3Pure bindRef) =
                addr64OfDigest16 dB ∧
              (∀ j : Fin m,
                batchClaimsFp (attemptShard ds a j).batch.preamble = [claimFp entryIdxV (dS j)] ∧
                Ix.Claim.de (shardSpecs j).1 = .ok (shardSpecs j).2 ∧
                IxCCAiur.IxVM.PartitionGlue.ShardClaimInScope b (shardSpecs j).2 ∧
                IxCCAiur.IxVM.WireLift.addr64OfAddress
                  (_root_.Address.blake3Pure (shardSpecs j).1) = addr64OfDigest16 (dS j)) ∧
              (∀ (pBind : IxCCAiur.IxVM.VerifyParams)
                  (shards : List IxCCAiur.IxVM.PartitionGlue.ShardLeafInput),
                shards.map (fun s => (s.claimBytes, s.claim)) = List.ofFn shardSpecs →
                IxCCAiur.IxVM.PartitionGlue.VerifiedPartition pBind bindRef b shards →
                @IxCC.AiurBackend.PartitionCoherence.TopoShardOrdered.{u + 1} Ix.Kernel.VSet.{u}
                  (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) pBind b shards) ∧
              ¬ ((∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTA + NTV : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_threeCircuitStepMax_1 BA BV BO)
    (Internal.le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_1 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (Internal.queryBound_threeKeygenCompFull_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (Internal.le_threeCircuitStepMax_2 BA BV BO)
    (Internal.le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_2 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.1) _
    (Internal.queryBound_threeKeygenCompFull_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (Internal.le_threeCircuitStepMax_3 BA BV BO)
    (Internal.le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_3 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.2) _
    (Internal.queryBound_threeKeygenCompFull_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2)
      (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQO hNvO attemptO
  refine (Internal.three_circuit_combine_full s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQS_acc, hQO_acc, hDegO, aDig, bDig, bindRef, b,
    shardSpecs, dB, dS, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysV TV (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H,
    sharedFixedRootH s₀ sysO TO (threeCircuitStepMax BA BV BO)
      (threeCircuitChunkMax sysA BA sysV BV sysO BO) (threeCircuitRowMax sysA sysV sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (Internal.lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **Shipped Per-Chip (`IxVM-C`) 3-Key Single-Shared-QRO Concrete `64.0b`-per-term
(`Aggr2p22 + IxVm2p23 + Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) `IxVM-C + Aggr (DynamicLink DLC)
+ Constructive EP1` Explicit `CheckEnv` `no-False` Headline:** lifts
`CompiledIxVMOuterQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip`. -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks} {BO : BatchBounds}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFactsPerChip pcV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysA.fri.numQueries + 1) (max (sysV.fri.numQueries + 1) 59) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest → ℕ →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV NvO : ℕ}
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV) ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptA attemptV attemptO : Digest × Digest × Digest →
        ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H, dO_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
            (rt : WRoleTable) (falseAddr : Addr64),
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
            ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
               IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : ThreeCircuitSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H, dO_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptV ds a) ∧
            BatchLogDegLE 23 (attemptV ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (aDig bDig : Digest8) (dV : Digest16) (refClaim refRoleBytes refConstBytes : ByteArray)
              (rt : WRoleTable) (falseAddr : Addr64),
              batchClaimsFp (attemptA ds a).batch.preamble =
                [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
              batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
              IsFalseCheckEnvClaimFor dV refClaim refRoleBytes refConstBytes rt falseAddr ∧
              ¬ (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA aDig bDig ∧
                 IxVMNoFalseCheckEnvRunCollision dV refClaim refRoleBytes refConstBytes ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + (NTV + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + (NTA + NTO) : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + (NTA + NTV) : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  obtain ⟨hMod, hPin, hBound⟩ :=
    compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip hΩ
      hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
      hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
      linkA unitA hEntryA hsysA hkeyA hplainCA hTA
      LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO hshapeA hshapeV hshapeO hDLTrace
  refine ⟨hMod, hPin, fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU
    ψ0 hψ0 Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  refine Internal.avg_measProb_mono_full (fun H a hE => ?_)
    (hBound s₀ hfslots hslots hwidth hAdvU hψ0 hQA hQV hQO hNvA hNvV hNvO
      attemptA attemptV attemptO)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, refClaim, refRoleBytes,
    refConstBytes, rt, falseAddr, hclA, hclV, hFalse, hNot⟩ := hE
  exact ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, hDegO, aDig, bDig, dV, hclA, hclV,
    fun ⟨hDL, hConc, hMir⟩ =>
      hNot ⟨hDL, ixvmNoFalseCheckEnvRunCollision_of_compiledConclusion_VSet hΩ hConc hFalse, hMir⟩⟩

private theorem multihop_aggr_ixvm_qrom64_core_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (k : ℕ) {sysO : Fin k → System Goldilocks Digest}
    {TO : Fin k → FixedTrace Goldilocks} {BO : Fin k → BatchBounds}
    (LO : (j : Fin k) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j : Fin k, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j : Fin k, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j : Fin k, fixedTraceOk (sysO j) (TO j) = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA k sysO TO BO
      (fun j => (LO j).base) AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := exists_driverIxVMSetupPerChipFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV
    hLinkedV hClockV hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : ∀ j : Fin k, (sysO j).FixedOk := fun j =>
    (Cryptix.CertiFRI.Stark.System.admissible_sound (hshapeO j).hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO hQA hQV hQO hNvA hNvV hNvO attemptA attemptV attemptO _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf pcV.cert exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_multiHopTwoInnerStepMax_1 BA BV BO)
    (Internal.le_multiHopTwoInnerChunkMax_1 sysA BA sysV BV sysO BO)
    (Internal.le_multiHopTwoInnerRowMax_1 sysA sysV sysO)
    (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) Prod.fst _
    (Internal.queryBound_multiHopTwoInnerKeygenComp_1 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg Prod.fst
      (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots ((le_max_left _ _).trans hslots) (hcpowA.trans hwidth)
    (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (Internal.le_multiHopTwoInnerStepMax_2 BA BV BO)
    (Internal.le_multiHopTwoInnerChunkMax_2 sysA BA sysV BV sysO BO)
    (Internal.le_multiHopTwoInnerRowMax_2 sysA sysV sysO)
    (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
    (default, default, fun _ => default) (fun p => p.2.1) _
    (Internal.queryBound_multiHopTwoInnerKeygenComp_2 sysA TA BA sysV TV BV sysO TO BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hO : ∀ j : Fin k,
      (1 / (Fintype.card
          (MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : MultiHopWithTwoInnerSpongeQuery sysA BA sysV BV sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dout := (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H
            let d := dout.2.2 j
            batchPinnedPrunedSpongeAccepts s₀ starkModel ((sysO j).withFixedCommit d) true
              (sharedSpongeOracle (multiHopTwoInnerStepMax BA BV BO)
                (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
                (multiHopTwoInnerRowMax sysA sysV sysO) H)
              (attemptO dout a j) = true ∧
            BatchCoveredPinned ((sysO j).withFixedCommit d) (BO j).toBounds (attemptO dout a j) ∧
            BatchLogDegLE 23 (attemptO dout a j) ∧
            ¬ BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
                (attemptO dout a j).batch.preamble)
            (runWithOracle H
              (advU ((Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO).run H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          (((Q + NvO j + 2 * fixedRootQueries starkModel (sysO j) (TO j) +
            ((fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV +
              ∑ i ∈ Finset.univ.erase j, fixedRootQueries starkModel (sysO i) (TO i) : ℕ) : ℝ) : ℝ) /
            2 ^ 64) ^ 2) := fun j =>
    ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ (sysO j) (TO j) (BO j) (hshapeO j) (hTO j)
      (Internal.le_multiHopTwoInnerStepMax_hop BA BV BO j)
      (Internal.le_multiHopTwoInnerChunkMax_hop sysA BA sysV BV sysO BO j)
      (Internal.le_multiHopTwoInnerRowMax_hop sysA sysV sysO j)
      (Internal.multiHopTwoInnerKeygenComp sysA TA BA sysV TV BV sysO TO BO)
      (default, default, fun _ => default) (fun p => p.2.2 j) _
      (Internal.queryBound_multiHopTwoInnerKeygenComp_hop sysA TA BA sysV TV BV sysO TO BO j)
      (fun H => congrArg (fun p => p.2.2 j)
        (Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H))
      hfslots (((le_max_right _ _).trans (le_max_right _ _)).trans hslots) hwidth
      hAdvU hψ0 (hQO j) (hNvO j) (fun ds a => attemptO ds a j)
  refine (Internal.multiHopTwoInner_combine_qrom s₀ sysA TA BA sysV TV BV sysO TO BO hA hV hO
    fun H a hBad => ?_)
  obtain ⟨hQA_acc, hDegA, hQV_acc, hDegV, hQO_acc, aDig, bDig, dV, hclA, hclV, hNot⟩ := hBad
  have hrun := Internal.run_multiHopTwoInnerKeygenComp s₀ sysA TA BA sysV TV BV sysO TO BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  push Not at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBO : ∀ j : Fin k, BatchStatementHoldsFieldBase starkModel (sysO j) (TO j) (BO j)
      (attemptO (sharedFixedRootH s₀ sysA TA (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        sharedFixedRootH s₀ sysV TV (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H,
        fun i => sharedFixedRootH s₀ (sysO i) (TO i) (multiHopTwoInnerStepMax BA BV BO)
          (multiHopTwoInnerChunkMax sysA BA sysV BV sysO BO)
          (multiHopTwoInnerRowMax sysA sysV sysO) H)
        a j).batch.preamble := fun j =>
    Classical.byContradiction fun hno =>
      hcon.2.2 j ⟨(hQO_acc j).1.1, (hQO_acc j).1.2.1, (hQO_acc j).2, hno⟩
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (Internal.lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  have cV := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  exact hNot ⟨hLiftA hw, cV,
    fun j => outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase (LO j) prepO hmO
      (hsrcO j) hfindO hresO (hretO j) (hfixedO j) (hplainCO j) (hTO j)
      (hQO_acc j).1 (hFBO j)⟩

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-16 `Catalog` (`.ixc`) + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax x, sem.Checked bM Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem bM Ax y) → ValidElem bM Ax x) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-17 `DynamicLink` (DLC) + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
      sem.DynamicLinkValid s →
      accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **Shipped Per-Chip (`IxVM-C`) Concrete 8-Hop (`maxAiurHops = 8`) Explicit-Chain
Single-Shared-QRO Concrete `64.0b`-per-term Shape-18 Mode 1/3a `LinkedCheckEnv` + Compiled `IxVM-C`
+ Constructive `LeanTiling2V1`:** -/
theorem compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    {sysO : Fin maxAiurHops → System Goldilocks Digest}
    {TO : Fin maxAiurHops → FixedTrace Goldilocks}
    {BO : Fin maxAiurHops → BatchBounds}
    (LO : (j : Fin maxAiurHops) → OuterTiling2SingleLink (sysO j) (TO j))
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : ∀ j, (LO j).base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : ∀ j, tiling2RetainedOkB retainedNamesRec (LO j).base = true)
    (hshapeO : ∀ j, Ep1V6Tiling2SingleShape (sysO j) (BO j))
    (hplainCO : ∀ j, Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk (sysO j) = true)
    (hTO : ∀ j, fixedTraceOk (sysO j) (TO j) = true)
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) → (Ix.DynamicLink.LinkedCircuitEntry → Prop) →
      _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ bM Ax EA x, sem.Checked bM Ax (fun _ => False) EA x →
      (∀ y, sem.Dep x y → ValidLinked bM Ax EA y) → ValidLinked bM Ax EA x) :
    MultiHopAggrIxVMQrom64ConclusionPerChip (rowCapV := rowCapV) (lV := lV) hΩ
      pcV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV kA sysA TA BA idxA maxAiurHops sysO TO BO
      (fun j => (LO j).base)
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  multihop_aggr_ixvm_qrom64_core_perChip hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV hLinkedV hClockV
    hbV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA hshapeA hshapeV
    maxAiurHops LO prepO hmO hsrcO hfindO hresO hretO hshapeO hplainCO hTO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

end AggrFullQromPerChip

end FullQromPerChip

/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_balanced_tiling2_single_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_tiling2_single_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_multihop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.exists_driverIxVMSetupPerChipFull' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_driverIxVMSetupPerChipFull

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_ep1_tiling2_single_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_two_run_ep1_tiling2_single_binding_checkEnv_no_False_VSet_qrom63_5_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_ep1_tiling2_single_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_dynamicLink_checkEnv_no_False_VSet_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_catalog_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_dynamicLink_vset_qrom64_withCap_fused_stream_fromExport_perChip

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_8hop_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_withCap_fused_stream_fromExport_perChip

end Refine.EndToEnd.CompiledIxVMFullQrom
