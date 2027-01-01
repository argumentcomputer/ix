import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiCircuitEngine

/-!
# 4-Circuit Full-Stack Single-Shared-QRO (`Frontend + IxVM + Aggr + Constructive EP1`)

Submodule 3 of `Refine.EndToEnd.CompiledIxVMFullQrom` (parallel sibling to `ShardedTopo` and
`MultiHopAndPerChip`):
- `FourCircuitFullStackQrom61_5Conclusion`, `FourCircuitFullStackQrom64Conclusion`, and
  8 full-stack 4-circuit single-shared-QRO headlines across `Catalog`, `DynamicLink`,
  `LinkedCheckEnv`, and zero-loss `(m + 1)`-leaf `ShardedTopo`.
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
open Refine.EndToEnd.CompiledIxVMQrom
open Refine.EndToEnd.CompiledIxVMOuterQrom

universe u


/-! ## Section 3: 4-Circuit Full-Stack Single-Shared-QRO (`Frontend + Compiled IxVM +
    Compiled Aggregator + Constructive EP1 LeanTiling2V1`) -/

/-- Unified 4-circuit full-cap (`~61.5b`-per-term) single-shared-QRO conclusion composing
`Frontend → IxonLite → Compiled IxVM`, a compiled-aggregator conclusion `AggrConcl`, and
constructive bridge-free EP1 `LeanTiling2V1` (`OuterTiling2NarrowMirrorLenientHolds`) over ONE
shared `FourCircuitSpongeQuery` with ZERO `ChildKnowledgeAfter` and ZERO `MirrorBridge`. -/
def FourCircuitFullStackQrom61_5Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {lV : TypedLinked} {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (idxA : Nat)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) (BO : BatchBounds)
    (baseO : Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  let stepMax := fourCircuitStepMax BF BV BA BO
  let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
  let rowMax := fourCircuitRowMax sysF sysV sysA sysO
  IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
  (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysF.fri.numQueries + 1)
      (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × Digest × Digest → ℕ →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvF NvV NvA NvO : ℕ}
    (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQV : (Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
    (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
    (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
    (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
      FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
        let ds := (dF_H, dV_H, dA_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
          (attemptF ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
          (attemptO ds a) ∧
        ∃ (dF dV : Digest16) (aDig bDig : Digest8),
          batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
             AggrConcl aDig bDig ∧
             OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))],
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let NTA := fixedRootQueries starkModel sysA TA
    let NTO := fixedRootQueries starkModel sysO TO
    (1 / (Fintype.card
        (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               AggrConcl aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123)

/-- Unified 4-circuit concrete `64.0b`-per-term (`BatchLogDegLE 23`) single-shared-QRO conclusion
composing `Frontend → IxonLite → Compiled IxVM`, a compiled-aggregator conclusion `AggrConcl`, and
constructive bridge-free EP1 `LeanTiling2V1` (`OuterTiling2NarrowMirrorLenientHolds`) over ONE
shared `FourCircuitSpongeQuery` with ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, and ZERO
static `hk` on EP1. -/
def FourCircuitFullStackQrom64Conclusion
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF rowCapV : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {lV : TypedLinked} {idF : String → Except String Nat}
    (certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF)
    (exF : Aiur.Execution.Export Fp) (entryIdxF : Nat)
    (keyF : Key) (sysF : System Goldilocks Digest) (BF : BatchBounds)
    (packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray)
    {idV : String → Except String Nat}
    (certV : CompiledCertOf lV.prepared.environment.source lV.entry idV)
    (exV : Aiur.Execution.Export Fp) (entryIdxV : Nat)
    (keyV : Key) (sysV : System Goldilocks Digest) (BV : BatchBounds)
    (packageBytesV vkBytesV sourceBytesV pinnedPkgDigestV pinnedVkDigestV : ByteArray)
    (kA : Key) (sysA : System Goldilocks Digest) (TA : FixedTrace Goldilocks) (BA : BatchBounds)
    (idxA : Nat)
    (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks) (BO : BatchBounds)
    (baseO : Tiling2ExportBase)
    (AggrConcl : Digest8 → Digest8 → Prop) : Prop :=
  Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let stepMax := fourCircuitStepMax BF BV BA BO
  let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
  let rowMax := fourCircuitRowMax sysF sysV sysA sysO
  IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
  (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
  IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
    pinnedPkgDigestV pinnedVkDigestV ∧
  ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
  (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
  ∀ (s₀ : Digest) {fslots slots width : ℕ}
    (_hfslots : 32 ≤ fslots)
    (_hslots : max (sysF.fri.numQueries + 1)
      (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
    (_hwidth : 32 ≤ width)
    {W_aux : Type} [Fintype W_aux]
    {advU : Digest × Digest × Digest × Digest → ℕ →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux)) →
      QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
    (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
    {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
      (PinnedSpongeAns fslots slots width × W_aux))}
    (_hψ0 : IsUnitState ψ0)
    {Q NvF NvV NvA NvO : ℕ}
    (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
      (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQV : Q + NvV + 2 * fixedRootQueries starkModel sysV TV +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
    (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
      (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
    (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
    (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
    (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
    (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
    (attemptF attemptV attemptA attemptO : Digest × Digest × Digest × Digest →
      FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux) →
      PAttemptPruned Goldilocks GoldilocksExt3 Digest)
    [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
        PinnedSpongeAns fslots slots width,
      DecidablePred (fun a =>
        let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
        let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
        let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
        let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
        let ds := (dF_H, dV_H, dA_H, dO_H)
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
          (attemptF ds a) ∧
        BatchLogDegLE 23 (attemptF ds a) ∧
        QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
          (attemptV ds a) ∧
        BatchLogDegLE 23 (attemptV ds a) ∧
        QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
        BatchLogDegLE 23 (attemptA ds a) ∧
        QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
          (attemptO ds a) ∧
        BatchLogDegLE 23 (attemptO ds a) ∧
        ∃ (dF dV : Digest16) (aDig bDig : Digest8),
          batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
          batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
          batchClaimsFp (attemptA ds a).batch.preamble =
            [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
          ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
             AggrConcl aDig bDig ∧
             OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))],
    let NTF := fixedRootQueries starkModel sysF TF
    let NTV := fixedRootQueries starkModel sysV TV
    let NTA := fixedRootQueries starkModel sysA TA
    let NTO := fixedRootQueries starkModel sysO TO
    (1 / (Fintype.card
        (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width) : ℝ)) *
      ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        measProb (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptV ds a) ∧
          BatchLogDegLE 23 (attemptV ds a) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF dV : Digest16) (aDig bDig : Digest8),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
            batchClaimsFp (attemptV ds a).batch.preamble = [claimFp entryIdxV dV] ∧
            batchClaimsFp (attemptA ds a).batch.preamble =
              [claimFpOf idxA (tupleWords (digestPair aDig bDig))] ∧
            ¬ (FrontendIxVMComposedConclusion hΩ dF dV ∧
               AggrConcl aDig bDig ∧
               OuterTiling2NarrowMirrorLenientHolds baseO (attemptO ds a).batch.preamble))
          (runWithOracle H
            (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                   sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
            (permOracleV pinnedOpY) ψ0 Q) ≤
      (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
      (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2)

section FourCircuitFullStackQrom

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
  {rowCapF : Nat} {frontF : Front} {idxF : Nat}
  (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
    (fun d => (List.ofFn d).map .field))
  {ptrSlopeF ptrSlackF : Nat}
  (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
    cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
  {groupsF : List (String × List String)} {idF : String → Except String Nat}
  {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
  {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
  {keyF : Key} {sysF : System Goldilocks Digest}
  {packageBytesF vkBytesF sourceBytesF pinnedPkgDigestF pinnedVkDigestF : ByteArray}
  (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
  (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
  (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
  (hsysF : keyF.toPinnedSystem = some sysF)
  (hdecF : decodeKey vkBytesF = some keyF)
  (hkeyF : Pinned.keyOk keyF = true)
  (hplainF : Pinned.keyedPlainOk keyF = true)
  (hfixedF : Pinned.noFixedOk keyF = false)
  (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
  (hpinF : checkCompiledIxVMKeyPin certF exF packageBytesF vkBytesF sourceBytesF
    pinnedPkgDigestF pinnedVkDigestF = true)
  (hDepthCapF : groupedCallDepth rowCapF certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
  (hHfuelF : checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums
      ptrSlopeF rowCapF) 0 = true)
  (hTF : fixedTraceOk sysF
    (FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
  {sourceA : Source Fp} {entryA : String} {kA : Key} {sysA : System Goldilocks Digest}
  {TA : FixedTrace Goldilocks} {idxA : Nat}
  (linkA : DigestLink sourceA entryA kA sysA TA idxA)
  (unitA : linkA.result = .tuple [])
  (hEntryA : CompiledAggrEntrySound sourceA entryA)
  (hsysA : kA.toPinnedSystem = some sysA)
  (hkeyA : Pinned.keyOk kA = true)
  (hplainCA : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysA = true)
  (hTA : fixedTraceOk sysA TA = true)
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
  (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
  (hTO : fixedTraceOk sysO TO = true)

include hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
  hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
  cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
  linkA unitA hEntryA hsysA hkeyA hplainCA hTA
  LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO

private theorem fourCircuit_qrom61_5_core
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := Internal.exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (Internal.le_fourCircuitStepMax_1 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (Internal.queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyV sysV TV hkeyV hsysV hTV
    (Internal.le_fourCircuitStepMax_2 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (Internal.queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth
    hAdvU hψ0 hQV hNvV attemptV
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (Internal.le_fourCircuitStepMax_3 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (Internal.queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (Internal.le_fourCircuitStepMax_4 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (Internal.queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
  refine (Internal.four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hQV_acc, hQA_acc, hQO_acc, dF, dV, aDig, bDig, hclF, hclV, hclA, hNot⟩ := hBad
  have hrun := Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hnv⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQV_acc.2.1) hclV hFBV
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (Internal.lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    hLiftA hw,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

private theorem fourCircuit_qrom64_core
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
    {AggrConcl : Digest8 → Digest8 → Prop}
    (hLiftA : ∀ {aDig bDig w}, CompiledAggrStepWitness sourceA entryA aDig bDig w →
      AggrConcl aDig bDig) :
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base AggrConcl := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := Internal.exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptV attemptA attemptO _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (Internal.le_fourCircuitStepMax_1 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (Internal.queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysV TV BV hshapeV hTV
    (Internal.le_fourCircuitStepMax_2 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (Internal.queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 hQV hNvV attemptV
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_fourCircuitStepMax_3 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (Internal.queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (Internal.le_fourCircuitStepMax_4 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (Internal.queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQO hNvO attemptO
  refine (Internal.four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQV_acc, hDegV, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, dV, aDig, bDig, hclF, hclV, hclA, hNot⟩ := hBad
  have hrun := Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  have hFBV := Classical.byContradiction fun hnv => hcon.2.1 ⟨hQV_acc.1, hQV_acc.2.1, hDegV, hnv⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeF hQF_acc.2.1) hclF hFBF
  have cV_concl := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQV_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQV_acc.2.1) hclV hFBV
  obtain ⟨w, hw⟩ := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA
    hplainCA hTA hQA_acc (Internal.lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl cV_concl,
    hLiftA hw,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-16 `Catalog` (`.ixc`)
Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1 LeanTiling2V1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO `balanceKeyOk`, ZERO `statementOk`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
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
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-17 `DynamicLink` (DLC)
Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1 LeanTiling2V1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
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
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Shape-18 Mode 1/3a
`LinkedCheckEnv` Headline (`Frontend + IxVM + Compiled Aggregator + Constructive EP1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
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
    FourCircuitFullStackQrom61_5Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA idxA sysO TO BO LO.base
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  fourCircuit_qrom61_5_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hfriO hadmO hpinOkO hmainOkO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-16 `Catalog` (`.ixc`)
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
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
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrCatalogConclusion sem batchClaim ValidElem sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrCatalogConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-17 `DynamicLink` (DLC)
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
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
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrDynamicLinkConclusion accepts sem batchClaim sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrDynamicLinkConclusion_of_stepWitness hDLTrace hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Shape-18 Mode 1/3a `LinkedCheckEnv`
Headline (ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1!).** -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO)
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
    FourCircuitFullStackQrom64Conclusion (rowCapF := rowCapF) (rowCapV := rowCapV)
      (lV := lV) hΩ cF
      certF exF entryIdxF keyF sysF BF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF
      certV exV entryIdxV keyV sysV BV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV
      kA sysA TA BA idxA sysO TO BO LO.base
      (QromAggrLinkedCheckEnvConclusion sem batchClaim ValidLinked sourceA entryA) :=
  fourCircuit_qrom64_core hΩ hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V hBindFidsV
    hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV hTV
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF hrootF hpinF hDepthCapF hHfuelF hTF
    linkA unitA hEntryA hsysA hkeyA hplainCA hTA
    LO prepO hmO hsrcO hfindO hresO hretO hplainCO hTO
    hshapeF hshapeV hshapeA hshapeO
    (fun hw => qromAggrLinkedCheckEnvConclusion_of_stepWitness hWf hStep hw)

/-- **4-Circuit Full-Stack Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Zero-Loss `ShardedTopo`
Headline (`Frontend + (m + 1)-Leaf ShardedTopo IxVM + Compiled Aggregator + Constructive EP1`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO factor-of-`(m + 1)` loss on `sysV`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BF := (Pinned.aiurProfile keyF).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let BA := (Pinned.aiurProfile kA).bounds
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ} (m : ℕ)
      (_hQF : (Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO)) ^ 2 ≤ 2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA)) ^ 2 ≤ 2 ^ 123)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptBind attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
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
            ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
               (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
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
              ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
                 (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTF + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := Internal.exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO m hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptBind attemptA attemptO attemptShard _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BF := (Pinned.aiurProfile keyF).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  let BA := (Pinned.aiurProfile kA).bounds
  have hF := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ keyF sysF TF hkeyF hsysF hTF
    (Internal.le_fourCircuitStepMax_1 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (Internal.queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (Internal.le_fourCircuitStepMax_2 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (Internal.queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 (m + 1)
    hQV hNvV (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (Internal.le_fourCircuitStepMax_3 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (Internal.queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (Internal.le_fourCircuitStepMax_4 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (Internal.queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
  refine (Internal.four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hQB_acc, hQS_acc, hQA_acc, hQO_acc, dF, aDig, bDig, bindRef, b, shardSpecs,
    dB, dS, hclF, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hnf⟩
  let ds := (sharedFixedRootH s₀ sysF TF (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysV TV (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysA TA (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysO TO (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SF.hbs hQF_acc.2.1) hclF hFBF
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (Internal.lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl hConcB, hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **4-Circuit Full-Stack Single-Shared-QRO Concrete `64.0b`-per-term (`IxVm2p23` Frontend +
`IxVm2p23` IxVM + `Aggr2p22` + `Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Zero-Loss `ShardedTopo` Headline:**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1, ZERO factor-of-`(m + 1)`
loss on `sysV`! -/
theorem compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap
    {BF BV BA : BatchBounds}
    (hshapeF : IxVm2p23_4096ShShape sysF BF)
    (hshapeV : IxVm2p23_4096ShShape sysV BV)
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeO : Ep1V6Tiling2SingleShape sysO BO) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TF := FixedTables.fixedTrace sysF
      (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := fourCircuitStepMax BF BV BA BO
    let chunkMax := fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO
    let rowMax := fourCircuitRowMax sysF sysV sysA sysO
    IxVMKeyPinFacts certF exF packageBytesF vkBytesF sourceBytesF
      pinnedPkgDigestF pinnedVkDigestF ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyF) ∧
    (Pinned.aiurProfile keyF).keyChecksPinnedImported .binary vkBytesF TF false true = true ∧
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max (sysF.fri.numQueries + 1)
        (max (sysV.fri.numQueries + 1) (max (sysA.fri.numQueries + 1) 59)) ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest × Digest × Digest → ℕ →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvF NvV NvA NvO : ℕ} (m : ℕ)
      (_hQF : Q + NvF + 2 * fixedRootQueries starkModel sysF TF +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysA TA +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysO TO) ≤ 2 ^ 64)
      (_hQO : Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysF TF + fixedRootQueries starkModel sysV TV +
          fixedRootQueries starkModel sysA TA) ≤ 2 ^ 64)
      (_hNvF : BF.toBounds.shards * shardQueriesPinnedSponge sysF BF.toBounds 32 ≤ NvF)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvO : BO.toBounds.shards * shardQueriesPinnedSponge sysO BO.toBounds 32 ≤ NvO)
      (attemptF attemptBind attemptA attemptO : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest × Digest × Digest →
        FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO ×
          (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
          PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
          let ds := (dF_H, dV_H, dA_H, dO_H)
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
            (attemptF ds a) ∧
          BatchLogDegLE 23 (attemptF ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
          BatchLogDegLE 23 (attemptO ds a) ∧
          ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
            (shardSpecs : Fin m → ByteArray × Ix.Claim)
            (dB : Digest16) (dS : Fin m → Digest16),
            batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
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
            ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
               (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
               OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))],
      let NTF := fixedRootQueries starkModel sysF TF
      let NTV := fixedRootQueries starkModel sysV TV
      let NTA := fixedRootQueries starkModel sysA TA
      let NTO := fixedRootQueries starkModel sysO TO
      (1 / (Fintype.card
          (FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : FourCircuitSpongeQuery sysF BF sysV BV sysA BA sysO BO →
            PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dF_H := sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dO_H := sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H
            let ds := (dF_H, dV_H, dA_H, dO_H)
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapF s₀ keyF sysF BF H dF_H
              (attemptF ds a) ∧
            BatchLogDegLE 23 (attemptF ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
            BatchLogDegLE 23 (attemptO ds a) ∧
            ∃ (dF : Digest16) (aDig bDig : Digest8) (bindRef : ByteArray) (b : _root_.Address)
              (shardSpecs : Fin m → ByteArray × Ix.Claim)
              (dB : Digest16) (dS : Fin m → Digest16),
              batchClaimsFp (attemptF ds a).batch.preamble = [claimFp entryIdxF dF] ∧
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
              ¬ (FrontendIxVMComposedConclusion hΩ dF dB ∧
                 (∃ w, CompiledAggrStepWitness sourceA entryA aDig bDig w) ∧
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs) ∧
                 OuterTiling2NarrowMirrorLenientHolds LO.base (attemptO ds a).batch.preamble))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysF TF stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysO TO stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) * (((Q + NvF + 2 * NTF + NTV + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTF + NTA + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTF + NTV + NTO : ℝ) / 2 ^ 64) ^ 2) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTF + NTV + NTA : ℝ) / 2 ^ 64) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SF⟩ := Internal.exists_frontendSetupFull cF hbudF hbF hexF hkF hsysF hdecF hkeyF hplainF hfixedF
    hrootF hpinF hDepthCapF hHfuelF
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SF.hPinFacts, SF.hClaimLen, SF.hImported,
    SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvF NvV NvA NvO m hQF hQV hQA hQO hNvF hNvV hNvA hNvO
      attemptF attemptBind attemptA attemptO attemptShard _ => ?_⟩
  let TF := FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hF := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysF TF BF hshapeF hTF
    (Internal.le_fourCircuitStepMax_1 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_1 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_1 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) Prod.fst _
    (Internal.queryBound_fourKeygenComp_1 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg Prod.fst
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots ((le_max_left _ _).trans hslots) (SF.hcpow.trans hwidth)
    (by rw [hshapeF.hqueryPow]; omega) hwidth hAdvU hψ0 hQF hNvF attemptF
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (Internal.le_fourCircuitStepMax_2 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_2 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_2 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.1) _
    (Internal.queryBound_fourKeygenComp_2 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) (SV.hcpow.trans hwidth)
    (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_fourCircuitStepMax_3 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_3 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_3 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.1) _
    (Internal.queryBound_fourKeygenComp_3 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.1)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hO := ep1Tiling2Single_fixedKeygenFieldBase_stdQro64_shared s₀ sysO TO BO hshapeO hTO
    (Internal.le_fourCircuitStepMax_4 BF BV BA BO)
    (Internal.le_fourCircuitChunkMax_4 sysF BF sysV BV sysA BA sysO BO)
    (Internal.le_fourCircuitRowMax_4 sysF sysV sysA sysO)
    (Internal.fourKeygenComp sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (default, default, default, default) (fun p => p.2.2.2) _
    (Internal.queryBound_fourKeygenComp_4 sysF sysV sysA sysO TF TV TA TO BF BV BA BO)
    (fun H => congrArg (fun p => p.2.2.2)
      (Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H))
    hfslots (((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hslots)
    hwidth hAdvU hψ0 hQO hNvO attemptO
  refine (Internal.four_circuit_combine_qrom s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO hF hV hA hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQF_acc, hDegF, hQB_acc, hDegB, hQS_acc, hQA_acc, hDegA, hQO_acc, hDegO,
    dF, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclF, hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_fourKeygenComp s₀ sysF sysV sysA sysO TF TV TA TO BF BV BA BO H
  by_contra hcon
  rw [not_or, not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBF := Classical.byContradiction fun hnf => hcon.1 ⟨hQF_acc.1, hQF_acc.2.1, hDegF, hnf⟩
  let ds := (sharedFixedRootH s₀ sysF TF (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysV TV (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysA TA (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H,
    sharedFixedRootH s₀ sysO TO (fourCircuitStepMax BF BV BA BO)
      (fourCircuitChunkMax sysF BF sysV BV sysA BA sysO BO)
      (fourCircuitRowMax sysF sysV sysA sysO) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2.1 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
  have hFBA := Classical.byContradiction fun hna => hcon.2.2.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hDegO, hno⟩
  have cF_concl := compiledElabIxonLiteConclusion_of_qrom_shared_fieldBase_withCap SF.LF SF.hProgF
    SF.hUnit SF.hfixedOk SF.hplainC hTF hQF_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeF hQF_acc.2.1) hclF hFBF
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j).1
      (Internal.lookupRows_lt_of_ixVm2p23_fullQrom hshapeV (hQS_acc j).1.2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (Internal.lookupRows_lt_of_aggr2p22_fullQrom hshapeA hQA_acc.2.1) hclA hFBA
  exact hNot ⟨frontendIxVMComposedConclusion_of_conclusions hΩ cF_concl hConcB, hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

end FourCircuitFullStackQrom

/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_catalog_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_dynamicLink_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_linkedCheckEnv_vset_qrom64_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap

end Refine.EndToEnd.CompiledIxVMFullQrom
