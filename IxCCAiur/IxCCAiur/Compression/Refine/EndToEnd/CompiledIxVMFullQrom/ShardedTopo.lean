import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMFullQrom.MultiCircuitEngine

/-!
# Zero-Loss `ShardedTopo` Multi-Shard Standard-QRO Headlines

Submodule 2 of `Refine.EndToEnd.CompiledIxVMFullQrom` (parallel sibling to `FourCircuit` and
`MultiHopAndPerChip`):
- 6 zero-factor-of-`(m + 1)`-loss `ShardedTopo` standard-QRO headlines via `*_shared_many`:
  single-circuit `kV` (`61.5b` & `64.0b`), 2-key `kA + kV` (`~61.0b` & `~63.5b`), and 3-key
  `kA + kV + Constructive EP1 LeanTiling2V1` (`~61.5b` & `~64.0b`).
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


section ShardedTopoQromHeadlines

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

/-- **Single-Circuit Zero-Loss Full-Cap `61.5b` `ShardedTopo` Multi-Shard Standard-QRO Headline
(`PartitionGlue` + `TopoShardOrdered`, `VSet.{u}`):**
For ANY shard count `m : ℕ`, discharges `ShardedPartitionGluedOutcome` over `1` binding leaf +
`m` shard leaves verified against ONE shared standard QRO with **ZERO factor-of-`(m + 1)`
union-bound loss** (prefactor remains `7/8` with only `(m + 1) * NvV` in the query budget). -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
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
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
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
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard dV_H a j)) ∧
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
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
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
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BV := (Pinned.aiurProfile keyV).bounds
  let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
  let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
  let rowMax := pinnedSpongeRowMax sysV 3 3
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV le_rfl le_rfl le_rfl (Internal.singleKeygenCompFull stepMax chunkMax rowMax sysV TV) default id 0
    (by simpa using Internal.queryBound_singleKeygenCompFull stepMax chunkMax rowMax sysV TV)
    (fun H => Internal.run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H)
    hfslots hslots hwidth hAdvU hψ0 (m + 1) (by simpa using hQV) hNvV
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
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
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
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard dV_H a j)) ∧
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
  obtain ⟨hQB, hQS, bindRef, b, shardSpecs, dB, dS, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ :=
    hBad
  have hrun := Internal.run_singleKeygenCompFull s₀ stepMax chunkMax rowMax sysV TV H
  dsimp only
  rw [hrun]
  refine ⟨fun pa hmem => ?_, ?_⟩
  · rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB.1, hQB.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS j).1, (hQS j).2.1⟩
  · by_contra hAllFB
    push Not at hAllFB
    have hFBB := hAllFB (attemptBind (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a)
      List.mem_cons_self
    have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB
      (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB.2.1) hclB hFBB
    have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
      compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
        SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS j)
        (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS j).2.1) (hShards j).1
        (hAllFB (attemptShard (sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H) a j)
          (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
    exact hNot (shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo)

/-- **Single-Circuit Zero-Loss Tightened `64.0b` (`IxVm2p23_4096ShShape`, `BatchLogDegLE 23`)
`ShardedTopo` Multi-Shard Standard-QRO Headline (`VSet.{u}`):**
ZERO factor-of-`(m + 1)` union-bound loss across `1` binding leaf + `m` shard leaves! -/
theorem compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap
    {BV : BatchBounds}
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := pinnedSpongeMaxSteps BV.toBounds 32
    let chunkMax := pinnedSpongeChunkMax sysV BV.toBounds 3 32
    let rowMax := pinnedSpongeRowMax sysV 3 3
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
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
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvV m hQV hNvV attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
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

section AggrShardedTopo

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

/-- **2-Key Single-Shared-QRO Full-Cap (`~61.0b`) Compiled Aggregator + Zero-Loss `ShardedTopo`
(`PartitionGlue` + `TopoShardOrdered`, `VSet.{u}`, ZERO `ChildKnowledgeAfter`!):**
composes `CompiledAggrStepWitness` (aggregator `kA`) with `(m + 1)`-leaf `ShardedPartitionGluedOutcome`
(`kV`, zero factor-of-`(m + 1)` loss via `*_shared_many`) over ONE shared standard QRO. -/
theorem compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ} (m : ℕ)
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV) ^ 2 ≤ 2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA) ^ 2 ≤ 2 ^ 123)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptBind : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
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
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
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
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + (m + 1) * NvV + 2 * NTV + NTA : ℝ) /
            (2 : ℝ) ^ 61) ^ 2) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1

  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV m hQA hQV hNvA hNvV attemptA attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (Internal.le_twoCircuitStepMax_1 BA BV)
    (Internal.le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (Internal.le_twoCircuitRowMax_1 sysA sysV)
    (Internal.twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (Internal.queryBound_twoKeygenCompFull_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots) hwidth
    hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (Internal.le_twoCircuitStepMax_2 BA BV)
    (Internal.le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (Internal.le_twoCircuitRowMax_2 sysA sysV)
    (Internal.twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (Internal.queryBound_twoKeygenCompFull_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots) hwidth
    hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a))
    (fun _ _ => by simp)
  refine ((Internal.two_circuit_combine_full s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans_eq
    (by push_cast; ring)).trans (Internal.qrom61_two_term_le_max_full (by positivity) (by positivity))
  obtain ⟨hQA_acc, hQB_acc, hQS_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (Internal.lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW, shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
    hConcB (fun j => (hShards j).2) hConcS hTopo⟩

/-- **2-Key Single-Shared-QRO Concrete `~63.5b` (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape`,
`BatchLogDegLE 23`) Compiled Aggregator + Zero-Loss `ShardedTopo` Headline (ZERO
`ChildKnowledgeAfter`!).** -/
theorem compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap
    {BA BV : BatchBounds}
    (hshapeA : Aggr2p22_16ShShape sysA BA)
    (hshapeV : IxVm2p23_4096ShShape sysV BV) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := twoCircuitStepMax BA BV
    let chunkMax := twoCircuitChunkMax sysA BA sysV BV
    let rowMax := twoCircuitRowMax sysA sysV
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
      pinnedPkgDigestV pinnedVkDigestV ∧
    ConsumerKeyCheck.ixvmClaimLength ≤ max 3 (Pinned.maxLookupLen keyV) ∧
    (Pinned.aiurProfile keyV).keyChecksPinnedImported .binary vkBytesV TV false true = true ∧
    ∀ (s₀ : Digest) {fslots slots width : ℕ}
      (_hfslots : 32 ≤ fslots)
      (_hslots : max sysA.fri.numQueries sysV.fri.numQueries + 1 ≤ slots)
      (_hwidth : 32 ≤ width)
      {W_aux : Type} [Fintype W_aux]
      {advU : Digest × Digest → ℕ →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux)) →
        QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
          (PinnedSpongeAns fslots slots width × W_aux))}
      (_hAdvU : ∀ ds k, IsUnitary (advU ds k))
      {ψ0 : QState (TwoCircuitSpongeQuery sysA BA sysV BV ×
        (PinnedSpongeAns fslots slots width × W_aux))}
      (_hψ0 : IsUnitState ψ0)
      {Q NvA NvV : ℕ} (m : ℕ)
      (_hQA : Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        fixedRootQueries starkModel sysV TV ≤ 2 ^ 64)
      (_hQV : Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        fixedRootQueries starkModel sysA TA ≤ 2 ^ 64)
      (_hNvA : BA.toBounds.shards * shardQueriesPinnedSponge sysA BA.toBounds 32 ≤ NvA)
      (_hNvV : BV.toBounds.shards * shardQueriesPinnedSponge sysV BV.toBounds 32 ≤ NvV)
      (attemptA attemptBind : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      (attemptShard : Digest × Digest →
        TwoCircuitSpongeQuery sysA BA sysV BV × (PinnedSpongeAns fslots slots width × W_aux) →
        Fin m → PAttemptPruned Goldilocks GoldilocksExt3 Digest)
      [∀ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
        DecidablePred (fun a =>
          let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
          let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
          let ds := (dA_H, dV_H)
          QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
          BatchLogDegLE 23 (attemptA ds a) ∧
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          BatchLogDegLE 23 (attemptBind ds a) ∧
          (∀ j : Fin m,
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptShard ds a j) ∧
            BatchLogDegLE 23 (attemptShard ds a j)) ∧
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
               ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))],
      let NTA := fixedRootQueries starkModel sysA TA
      let NTV := fixedRootQueries starkModel sysV TV
      (1 / (Fintype.card
          (TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width) : ℝ)) *
        ∑ H : TwoCircuitSpongeQuery sysA BA sysV BV → PinnedSpongeAns fslots slots width,
          measProb (fun a =>
            let dA_H := sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H
            let dV_H := sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H
            let ds := (dA_H, dV_H)
            QromAcceptedBatchShared stepMax chunkMax rowMax s₀ kA sysA BA H dA_H (attemptA ds a) ∧
            BatchLogDegLE 23 (attemptA ds a) ∧
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            BatchLogDegLE 23 (attemptBind ds a) ∧
            (∀ j : Fin m,
              QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
                (attemptShard ds a j) ∧
              BatchLogDegLE 23 (attemptShard ds a j)) ∧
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
                 ShardedPartitionGluedOutcome.{u} hΩ bindRef b (List.ofFn shardSpecs)))
            (runWithOracle H
              (advU (sharedFixedRootH s₀ sysA TA stepMax chunkMax rowMax H,
                     sharedFixedRootH s₀ sysV TV stepMax chunkMax rowMax H))
              (permOracleV pinnedOpY) ψ0 Q) ≤
        (7 / 8 : ℝ) *
          ((max (Q + NvA + 2 * NTA + NTV : ℝ) (Q + (m + 1) * NvV + 2 * NTV + NTA : ℝ)) ^ 2 /
            (2 : ℝ) ^ 127) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV m hQA hQV hNvA hNvV attemptA attemptBind attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hA := aggr2p22_16sh_fixedKeygenFieldBase_stdQro64_shared s₀ sysA TA BA hshapeA hTA
    (Internal.le_twoCircuitStepMax_1 BA BV)
    (Internal.le_twoCircuitChunkMax_1 sysA BA sysV BV)
    (Internal.le_twoCircuitRowMax_1 sysA sysV)
    (Internal.twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.fst _
    (Internal.queryBound_twoKeygenCompFull_1 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.fst (Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_left _ _) 1) hslots)
    (hcpowA.trans hwidth) (by rw [hshapeA.hqueryPow]; omega) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := ixVm2p23_4096sh_fixedKeygenFieldBase_stdQro64_shared_many s₀ sysV TV BV hshapeV hTV
    (Internal.le_twoCircuitStepMax_2 BA BV)
    (Internal.le_twoCircuitChunkMax_2 sysA BA sysV BV)
    (Internal.le_twoCircuitRowMax_2 sysA sysV)
    (Internal.twoKeygenCompFull sysA sysV TA TV BA BV) (default, default) Prod.snd _
    (Internal.queryBound_twoKeygenCompFull_2 sysA sysV TA TV BA BV)
    (fun H => congrArg Prod.snd (Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H))
    hfslots (le_trans (Nat.add_le_add_right (Nat.le_max_right _ _) 1) hslots)
    (SV.hcpow.trans hwidth) (by rw [hshapeV.hqueryPow]; omega) hwidth hAdvU hψ0 (m + 1) hQV hNvV
    (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a))
    (fun _ _ => by simp)
  refine ((Internal.two_circuit_combine_full s₀ sysA sysV TA TV BA BV hA hV fun H a hBad => ?_).trans_eq
    (by push_cast; ring)).trans (Internal.qrom63_5_two_term_le_max_full (by positivity) (by positivity))
  obtain ⟨hQA_acc, hDegA, hQB_acc, hDegB, hQS_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_twoKeygenCompFull s₀ sysA sysV TA TV BA BV H
  by_contra hcon
  rw [not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hDegA, hna⟩
  let ds := (sharedFixedRootH s₀ sysA TA (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H,
    sharedFixedRootH s₀ sysV TV (twoCircuitStepMax BA BV)
      (twoCircuitChunkMax sysA BA sysV BV) (twoCircuitRowMax sysA sysV) H)
  have hAllV : ∀ pa ∈ attemptBind ds a :: List.ofFn (attemptShard ds a),
      BatchStatementHoldsFieldBase starkModel sysV TV BV pa.batch.preamble := by
    by_contra hnotAll
    push Not at hnotAll
    refine hcon.2 ⟨fun pa hmem => ?_, hnotAll⟩
    rcases List.mem_cons.mp hmem with rfl | hmemS
    · exact ⟨hQB_acc.1, hQB_acc.2.1, hDegB⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1.1, (hQS_acc j).1.2.1, (hQS_acc j).2⟩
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
  exact hNot ⟨hW, shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
    hConcB (fun j => (hShards j).2) hConcS hTopo⟩

/-- **3-Key Single-Shared-QRO Full-Cap (`~61.5b`-per-term) Compiled Aggregator + Zero-Loss
`ShardedTopo` + Constructive Bridge-Free EP1 `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO factor-of-`(m + 1)` loss on `sysV`! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap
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
    (hfriO : sysO.fri = FriParams.compact400KBBalanced)
    (hadmO : sysO.admissible = true)
    (hpinOkO : Cryptix.CertiFRI.Stark.Admissible.pinningOk Goldilocks.order 3 8 BO sysO = true)
    (hmainOkO : Cryptix.CertiFRI.Stark.Admissible.mainWidthOk sysO = true)
    (hplainCO : Cryptix.CertiFRI.Stark.Admissible.constraintsPlainOk sysO = true)
    (hTO : fixedTraceOk sysO TO = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact lV.prepared) ∧
    let TV := FixedTables.fixedTrace sysV
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let BA := (Pinned.aiurProfile kA).bounds
    let BV := (Pinned.aiurProfile keyV).bounds
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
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
      (_hQA : (Q + NvA + 2 * fixedRootQueries starkModel sysA TA +
        (fixedRootQueries starkModel sysV TV + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQV : (Q + (m + 1) * NvV + 2 * fixedRootQueries starkModel sysV TV +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysO TO)) ^ 2 ≤
          2 ^ 123)
      (_hQO : (Q + NvO + 2 * fixedRootQueries starkModel sysO TO +
        (fixedRootQueries starkModel sysA TA + fixedRootQueries starkModel sysV TV)) ^ 2 ≤
          2 ^ 123)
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
          QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
            (attemptBind ds a) ∧
          (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
            BV H dV_H (attemptShard ds a j)) ∧
          QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
            (attemptO ds a) ∧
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
            QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV BV H dV_H
              (attemptBind ds a) ∧
            (∀ j : Fin m, QromAcceptedBatchSharedWithCap stepMax chunkMax rowMax rowCapV s₀ keyV sysV
              BV H dV_H (attemptShard ds a j)) ∧
            QromAcceptedEp1OuterBatchShared stepMax chunkMax rowMax s₀ sysO BO H dO_H
              (attemptO ds a) ∧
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
        (7 / 8 : ℝ) * (((Q + NvA + 2 * NTA + NTV + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + (m + 1) * NvV + 2 * NTV + NTA + NTO : ℝ) ^ 2) / (2 : ℝ) ^ 123) +
        (7 / 8 : ℝ) * (((Q + NvO + 2 * NTO + NTA + NTV : ℝ) ^ 2) / (2 : ℝ) ^ 123) := by
  classical
  let : Ix.Kernel.SetTheory Ix.Kernel.VSet.{u} := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, sysA', hsysA', hbsA, -, hadmA, _, _⟩ := Pinned.keyOk_checks hkeyA
  rw [hsysA] at hsysA'
  cases hsysA'
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmO).1

  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  let BA := (Pinned.aiurProfile kA).bounds
  let BV := (Pinned.aiurProfile keyV).bounds
  have hA := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared s₀ kA sysA TA hkeyA hsysA hTA
    (Internal.le_threeCircuitStepMax_1 BA BV BO)
    (Internal.le_threeCircuitChunkMax_1 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_1 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default) Prod.fst _
    (Internal.queryBound_threeKeygenCompFull_1 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg Prod.fst (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots ((le_max_left _ _).trans hslots) hwidth hAdvU hψ0 hQA hNvA attemptA
  have hV := innerV6_keyOk_fixedKeygenFieldBase_stdQro61_5_shared_many s₀ keyV sysV TV hkeyV hsysV
    hTV
    (Internal.le_threeCircuitStepMax_2 BA BV BO)
    (Internal.le_threeCircuitChunkMax_2 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_2 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.1) _
    (Internal.queryBound_threeKeygenCompFull_2 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.1)
      (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots (((le_max_left _ _).trans (le_max_right _ _)).trans hslots) hwidth hAdvU hψ0 (m + 1)
    hQV hNvV (fun ds a => attemptBind ds a :: List.ofFn (attemptShard ds a)) (fun _ _ => by simp)
  have hO := ep1Balanced_fixedKeygenFieldBase_stdQro61_5_shared s₀ sysO TO BO hadmO hmainOkO hTO
    (Internal.le_threeCircuitStepMax_3 BA BV BO)
    (Internal.le_threeCircuitChunkMax_3 sysA BA sysV BV sysO BO)
    (Internal.le_threeCircuitRowMax_3 sysA sysV sysO)
    (Internal.threeKeygenCompFull sysA sysV sysO TA TV TO BA BV BO) (default, default, default)
    (fun p => p.2.2) _
    (Internal.queryBound_threeKeygenCompFull_3 sysA sysV sysO TA TV TO BA BV BO)
    (fun H => congrArg (fun p => p.2.2)
      (Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H))
    hfslots hwidth hAdvU hψ0 hQO hNvO attemptO hfriO hpinOkO
    (((le_max_right _ _).trans (le_max_right _ _)).trans hslots)
  refine (Internal.three_circuit_combine_full s₀ sysA sysV sysO TA TV TO BA BV BO hA hV hO
    fun H a hBad => ?_).trans_eq (by push_cast; ring)
  obtain ⟨hQA_acc, hQB_acc, hQS_acc, hQO_acc, aDig, bDig, bindRef, b, shardSpecs, dB, dS,
    hclA, hBindDe, hclB, hDigB, hShards, hTopo, hNot⟩ := hBad
  have hrun := Internal.run_threeKeygenCompFull s₀ sysA sysV sysO TA TV TO BA BV BO H
  by_contra hcon
  rw [not_or, not_or] at hcon
  dsimp only at hcon
  rw [hrun] at hcon
  dsimp only at hcon
  have hFBA := Classical.byContradiction fun hna => hcon.1 ⟨hQA_acc.1, hQA_acc.2.1, hna⟩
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
    · exact ⟨hQB_acc.1, hQB_acc.2.1⟩
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmemS
      exact ⟨(hQS_acc j).1, (hQS_acc j).2.1⟩
  have hFBO := Classical.byContradiction fun hno => hcon.2.2 ⟨hQO_acc.1, hQO_acc.2.1, hno⟩
  have hW := compiledAggrStepWitness_of_qrom_shared_fieldBase linkA unitA hEntryA hfixedA hplainCA
    hTA hQA_acc (Internal.lookupRows_lt_of_aiurProfile_fullQrom hbsA hQA_acc.2.1) hclA hFBA
  have hConcB := compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
    SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV hQB_acc
    (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs hQB_acc.2.1) hclB (hAllV _ List.mem_cons_self)
  have hConcS : ∀ j : Fin m, IxVMCompiledConclusion Ix.Kernel.VSet.{u} (dS j) := fun j =>
    compiledIxVMConclusion_of_qrom_shared_fieldBase_withCap Ix.Kernel.VSet.{u}
      SV.L SV.hProgL SV.hUnit SV.hfixedOk SV.hplainC hTV (hQS_acc j)
      (Internal.lookupRows_lt_of_aiurProfile_fullQrom SV.hbs (hQS_acc j).2.1) (hShards j).1
      (hAllV _ (List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)))
  exact hNot ⟨hW,
    shardedPartitionGluedOutcome_of_compiledConclusions_topoOrdered hΩ hBindDe hDigB
      hConcB (fun j => (hShards j).2) hConcS hTopo,
    outerTiling2SingleNarrowMirrorLenientHolds_of_qrom_ep1_fieldBase LO prepO hmO hsrcO
      hfindO hresO hretO hfixedO hplainCO hTO hQO_acc hFBO⟩

/-- **3-Key Single-Shared-QRO Concrete `64.0b`-per-term (`Aggr2p22_16ShShape + IxVm2p23_4096ShShape
+ Ep1V6Tiling2SingleShape`, `BatchLogDegLE 23`) Compiled Aggregator + Zero-Loss `ShardedTopo` + Constructive
Bridge-Free EP1 `LeanTiling2V1` Option C (`SingleCircuit`):**
ZERO `ChildKnowledgeAfter`, ZERO `MirrorBridge`, ZERO static `hk` on EP1, ZERO factor-of-`(m + 1)`
loss on `sysV`! -/
theorem compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap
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
      (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    let stepMax := threeCircuitStepMax BA BV BO
    let chunkMax := threeCircuitChunkMax sysA BA sysV BV sysO BO
    let rowMax := threeCircuitRowMax sysA sysV sysO
    IxVMKeyPinFacts certV exV packageBytesV vkBytesV sourceBytesV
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
  obtain ⟨SV⟩ := Internal.exists_driverIxVMSetupFull hFrontDrvV hLinkDrvV hStrictV hBindV hRunTransV c23V
    hBindFidsV hbV hexV hkV hsysV hdecV hkeyV hplainV hfixedV hrootV hpinV hDepthCapV hHfuelV
  obtain ⟨_, _, _, hcpowA, hadmA, _, _⟩ := keyOk_to_innerV6_checked hkeyA hsysA
  have hfixedA : sysA.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hadmA).1
  have hfixedO : sysO.FixedOk := (Cryptix.CertiFRI.Stark.System.admissible_sound hshapeO.hadm).1
  refine ⟨SV.hMod, SV.hPinFacts, SV.hClaimLen, SV.hImported,
    fun s₀ fslots slots width hfslots hslots hwidth W_aux _ advU hAdvU ψ0 hψ0
      Q NvA NvV NvO m hQA hQV hQO hNvA hNvV hNvO attemptA attemptBind attemptO attemptShard _ => ?_⟩
  let TV := FixedTables.fixedTrace sysV
    (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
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

end AggrShardedTopo

end ShardedTopoQromHeadlines

/-! ### Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences -/

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_sharded_topoOrdered_vset_qrom64_ixvm2p23_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom61_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_sharded_topoOrdered_vset_qrom63_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom61_5_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMFullQrom.compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_aggr_ep1_tiling2_single_sharded_topoOrdered_vset_qrom64_strict_withCap

end Refine.EndToEnd.CompiledIxVMFullQrom
