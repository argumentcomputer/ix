import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.Compression.Refine.H3.CompiledIxVMOuterE2E

/-!
# Full 4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled `IxVM` → Aggregation → Outer STARK E2E Soundness (`Refine.H3.FrontendOuterE2E`)

Composes the complete 4-stage proof stack over **ONE shared lazily sampled `ByteAns` random oracle**
(`frontendOuterJointExp`), connecting Lean surface syntax all the way through `IxonLite`,
driver-certified compiled `IxVM`, arbitrary-depth recursive aggregation (BOTH compiled aggregator
AND production fixed-leaf-VK handwritten aggregator `FixedIxvmKey`), and outer STARK compression
(BOTH transparent `OuterCompact` AND hiding/ZK `OuterZkCompact` `--stark-zk`):

1. **Section 1 — Shared-Oracle 4-Stage Joint Experiment, Marginal Reductions & Arithmetic:**
   - `frontendJointFrontAdv`, `frontendJointOuterAdv`, `frontendJointInnerAdv` (with query-bound,
     `v6Batch`, `v6Single`, and `twoKeyLoad` cost lemmas);
   - `frontendOuterJointExp`, `prob_frontendOuterJoint_frontend_le`,
     `prob_frontendOuterJoint_outer_le`, `prob_frontendOuterJoint_inner_le`, and
     `prob_frontendOuterJoint_union_le`;
   - `FrontendPcdShardedTopoFails` (extending `PcdCompiledLeafShardedTopoFails` with tree-wide
     `FrontendIxVMComposedConclusion hΩ dF dV` across EVERY kind-0 compiled-`IxVM` leaf at depth
     `≤ d` via `frontendIxVMComposedConclusion_of_conclusions`, at **zero** extra error cost);
   - Exact bit-budget arithmetic:
     - Transparent `OuterCompact`: `workF / 2^124 + workO / 2^124 + workI / 2^123 + ∑ κ`
       `≤ (workF + workO + workI) / 2^123 + ∑ κ ≤ max (max workF workO) workI / 2^122 + ∑ κ`
       (**zero bit loss** relative to 3-stage `CompiledIxVMOuterE2E` since `1/2^124 + 1/2^124 + 1/2^123 = 1/2^122`!);
     - Hiding/ZK `OuterZkCompact` (`--stark-zk`):
       `workF / 2^124 + workO / 2^123.7 + workI / 2^123 + ∑ κ`
       `≤ (workF + workO + workI) / 2^123 + ∑ κ ≤ max (max workF workO) workI / 2^121 + ∑ κ`.

2. **Section 2 — 4-Stage Transparent `OuterCompact` Headlines (122–123 bits):**
   - `compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap`
     (Frontend `verifyElabIxonLitePure` → Compiled `IxVM` → Compiled Aggregator → Transparent `OuterCompact`);
   - `compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap`
     (Frontend `verifyElabIxonLitePure` → Compiled `IxVM` → Production Fixed-VK Handwritten Aggregator
     `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure` → Transparent `OuterCompact`).

3. **Section 3 — 4-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) Headlines:**
   - `compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap`
     (Frontend `verifyElabIxonLitePure` → Compiled `IxVM` → Compiled Aggregator → `--stark-zk` `OuterZkCompact`);
   - `compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap`
     (Frontend `verifyElabIxonLitePure` → Compiled `IxVM` → Production Fixed-VK Handwritten Aggregator
     `FixedIxvmKey` → `--stark-zk` `OuterZkCompact`).

4. **Section 4 — Mechanical `#guard_msgs` Axiom Audit Fences:**
   strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero
   `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.H3.FrontendOuterE2E

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open CertiFri CertiFri.P3 CertiFri.Oracle CertiFri.Oracle.OracleComp
open CertiFri.Exec CertiFri.Exec.Stark CertiFri.Stark
open CertiFri.P3.ByteOracle CertiFri.P3.ByteLink CertiFri.P3.ByteLinkPinned
open CertiFri.P3.ByteLinkPinnedFixed CertiFri.P3.VerifyBytesCompactSingle
open CertiFri.P3.VerifyBytesZkKeyed CertiFri.P3.VerifyBytesZkSingleSound
open CertiFri.P3.VerifyBytesZkSingleKeyed CertiFri.P3.CompactZkTransfer
open CertiFri.P3.TranscriptSim CertiFri.P3.TightBound
open CertiFri.P3.Wire (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open CertiFri.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.CompiledVerifierIngress (CheckedBatch DigestLink)
open IxCC.AiurBackend.CompiledSourceLink (digest32OfDigest8)
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.Sq5BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields8B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   frontendIxVMComposedConclusion_of_conclusions
   compiled_frontend_elab_ixon_lite_certified_bits_124_withCap)
open Refine.Outer
  (OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.H3.CompiledPcd
  (CompiledAggrEntrySound CompiledAggrStepWitness CompiledAggrWitnessedRel)
open Refine.H3.CompiledIxVMAggrE2E
open Refine.H3.CompiledIxVMOuterE2E

universe u

/-! ## Section 1: Shared-Oracle 4-Stage Joint Experiment, Marginal Reductions & Bit-Budget Arithmetic -/

section FourStageJoint

private theorem acceptedBatchInWithCap_dlookup (rowCap : ℕ) (key : Key)
    (d : Digest) (o : ByteArray × ByteArray × ByteArray) :
    DLookupInvariant (fun (_ : Unit) l => AcceptedBatchInWithCap rowCap key l d o) := by
  intro _ l₁ l₂ hl
  constructor <;> rintro ⟨⟨G, hG, hacc⟩, hpol⟩
  · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).trans hxy), hacc⟩, hpol⟩
  · exact ⟨⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), hacc⟩, hpol⟩

private theorem acceptedBatchInWithCap_prefix_anti {rowCap : ℕ} {key : Key}
    {d : Digest} {o : ByteArray × ByteArray × ByteArray} {l₁ l₂ : Log ByteAns}
    (hpre : l₁ <+: l₂) (h : AcceptedBatchInWithCap rowCap key l₂ d o) :
    AcceptedBatchInWithCap rowCap key l₁ d o := by
  rcases h with ⟨⟨G, hG, hacc⟩, hpol⟩
  exact ⟨⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hacc⟩, hpol⟩

/-- Reduction adversary passed into the compiled frontend (`verifyElabIxonLitePure`) 124-bit
single-run keyed experiment. -/
def frontendJointFrontAdv {KAV KO A AttO : Type}
    (setupAV : OracleComp ByteAns KAV)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A) :
    ByteArray → OracleComp ByteAns (KAV × (KO × A)) := fun vkF =>
  setupAV.bind fun kAV =>
    specO.setupO.bind fun ko =>
      (adv ((kAV, vkF), specO.vkBytesO ko)).bind fun a =>
        .pure (kAV, (ko, a))

theorem frontendJointFrontAdv_queryBound {KAV KO A AttO : Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specO : ThreeStageOuterSpec KO AttO)
    {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (vkF : ByteArray) :
    (frontendJointFrontAdv setupAV specO adv vkF).QueryBound
      (NSAV + specO.queryBoundSetupO + Q) := by
  unfold frontendJointFrontAdv
  refine (hSAV.bind fun kAV =>
    specO.setupO_queryBound.bind fun ko =>
      (hQ ((kAV, vkF), specO.vkBytesO ko)).bind fun _ =>
        queryBound_pure _ 0).mono (by omega)

theorem frontendJointFrontAdv_queryCost_v6Batch {KAV KO A AttO : Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specO : ThreeStageOuterSpec KO AttO) (B : ℕ)
    {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {WF : ℕ}
    (hWF : ∀ p, (adv p).QueryCost (transcriptLoad .v6Batch B) WF) (vkF : ByteArray) :
    (frontendJointFrontAdv setupAV specO adv vkF).QueryCost (transcriptLoad .v6Batch B)
      ((NSAV + specO.queryBoundSetupO) * B + WF) := by
  unfold frontendJointFrontAdv
  have hS1 := hSAV.queryCost (fun x => transcriptLoad_le .v6Batch B x)
  have hS2 := specO.setupO_queryBound.queryCost (fun x => transcriptLoad_le .v6Batch B x)
  refine (hS1.bind fun kAV =>
    hS2.bind fun ko =>
      (hWF ((kAV, vkF), specO.vkBytesO ko)).bind fun _ =>
        queryCost_pure _ 0).mono ?_
  have hmul : (NSAV + specO.queryBoundSetupO) * B = NSAV * B + specO.queryBoundSetupO * B :=
    Nat.add_mul _ _ _
  omega

/-- Reduction adversary passed into the outer STARK (`OuterCompact` / `OuterZkCompact`) keyed
experiment. -/
def frontendJointOuterAdv {KAV A : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) :
    ByteArray → OracleComp ByteAns ((KAV × Digest) × (A × Bool)) := fun vkO =>
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      (adv ((kAV, vkBytesF rF), vkO)).bind fun a =>
        (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
          .pure ((kAV, rF), (a, okF))

theorem frontendJointOuterAdv_queryBound {KAV A : Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkO : ByteArray) :
    (frontendJointOuterAdv setupAV setupF vkBytesF verifyMF adv outF vkO).QueryBound
      (NSAV + NTF + Q + NDF) := by
  unfold frontendJointOuterAdv
  refine (hSAV.bind fun kAV =>
    hSF.bind fun rF =>
      (hQ ((kAV, vkBytesF rF), vkO)).bind fun a =>
        (hVF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          queryBound_pure _ 0).mono (by omega)

theorem frontendJointOuterAdv_queryCost_v6Single {KAV A : Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkO : ByteArray) :
    (frontendJointOuterAdv setupAV setupF vkBytesF verifyMF adv outF vkO).QueryCost
      (transcriptLoad .v6Single 2) ((NSAV + NTF + NDF) * 2 + WO) := by
  unfold frontendJointOuterAdv
  have h1 := hSAV.queryCost (fun x => transcriptLoad_le .v6Single 2 x)
  have h2 := hSF.queryCost (fun x => transcriptLoad_le .v6Single 2 x)
  have h3 := fun x => (hVF x).queryCost (fun y => transcriptLoad_le .v6Single 2 y)
  refine (h1.bind fun kAV =>
    h2.bind fun rF =>
      (hWO ((kAV, vkBytesF rF), vkO)).bind fun a =>
        (h3 (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          queryCost_pure _ 0).mono (by omega)

/-- Reduction adversary passed into the inner two-key PCD experiment. -/
def frontendJointInnerAdv {KAV KO A AttO : Type}
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    KAV → OracleComp ByteAns (((Digest × KO) × A) × (Bool × Bool)) := fun kAV =>
  setupF.bind fun rF =>
    specO.setupO.bind fun ko =>
      (adv ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
        (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
          (specO.verifyO (specO.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
            .pure (((rF, ko), a), (okF, okO))

theorem frontendJointInnerAdv_queryBound {KAV KO A AttO : Type}
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specO : ThreeStageOuterSpec KO AttO)
    {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray) (kAV : KAV) :
    (frontendJointInnerAdv setupF vkBytesF verifyMF specO adv outF outerOut kAV).QueryBound
      (NTF + specO.queryBoundSetupO + Q + NDF + specO.queryBoundVerifyO) := by
  unfold frontendJointInnerAdv
  refine (hSF.bind fun rF =>
    specO.setupO_queryBound.bind fun ko =>
      (hQ ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
        (hVF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          (specO.verifyO_queryBound (specO.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
            queryBound_pure _ 0).mono (by omega)

theorem frontendJointInnerAdv_loadBounded {KAV KO A AttO : Type}
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specO : ThreeStageOuterSpec KO AttO)
    (PA PV : Profile) {adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A} {WI : Bool → ℕ}
    (hWI : ∀ b p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b))
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → ByteNode) :
    LoadBounded (twoKeyLoad PA PV)
      (fun b =>
        (NTF + specO.queryBoundSetupO + NDF + specO.queryBoundVerifyO) *
          ((bif b then PA else PV).bounds.shards + 1) + WI b)
      (((Digest × KO) × A) × (Bool × Bool))
      (frontendJointInnerAdv setupF vkBytesF verifyMF specO adv outF outerOut) rootI := by
  intro b kAV
  unfold frontendJointInnerAdv
  let B := (bif b then PA else PV).bounds.shards + 1
  have hwt : ∀ x, twoKeyLoad PA PV b x ≤ B := fun x => transcriptLoad_le .v6Batch _ x
  have h1 := hSF.queryCost hwt
  have h2 := specO.setupO_queryBound.queryCost hwt
  have h3 := fun x => (hVF x).queryCost hwt
  have h4 := fun att => (specO.verifyO_queryBound att).queryCost hwt
  refine (h1.bind fun rF =>
    h2.bind fun ko =>
      (hWI b ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
        (h3 (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          (h4 (specO.attemptO ko (outerOut (kAV, a)))).bind fun _ =>
            queryCost_pure _ 0).mono ?_
  have hmul : (NTF + specO.queryBoundSetupO + NDF + specO.queryBoundVerifyO) * B =
      NTF * B + specO.queryBoundSetupO * B + NDF * B + specO.queryBoundVerifyO * B := by
    simp only [Nat.add_mul]
  dsimp only
  dsimp only [B] at hmul ⊢
  omega

/-- **Shared-oracle 4-stage joint experiment:** samples inner `(kA, kV)` setup `setupAV`,
frontend `verifyElabIxonLitePure` setup `setupF`, and outer STARK setup `specO.setupO`; runs one
stateful byte-ROM adversary `adv` against all 4 pinned verifying keys; and executes ALL THREE
byte verifiers (`verifyMF`, `specO.verifyO`, and `V_I.verifyM`) against ONE common lazily sampled
`ByteAns` random oracle. -/
def frontendOuterJointExp {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → Node) :
    OracleComp ByteAns ((KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) :=
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      specO.setupO.bind fun ko =>
        (adv ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            (specO.verifyO (specO.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
              (V_I.verifyM (rootI (kAV, (((rF, ko), a), (okF, okO))))).bind fun okI =>
                .pure ((kAV, (((rF, ko), a), (okF, okO))), okI)

theorem frontendOuterJointExp_eq_innerExperiment {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → Node) :
    frontendOuterJointExp setupAV setupF vkBytesF verifyMF specO adv outF outerOut V_I rootI =
      Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv setupF vkBytesF verifyMF specO adv outF outerOut))
        rootI := by
  unfold frontendOuterJointExp Ix.Cert.Aggr.Recursion.experiment afterSetup frontendJointInnerAdv
  simp only [bind_assoc, pure_bind]

private def frontendOuterStageF {KAV KO A AttO : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × ((Digest × KO) × (A × Bool))) :=
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      specO.setupO.bind fun ko =>
        (adv ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            .pure (kAV, ((rF, ko), (a, okF)))

private def frontendOuterStageO {KAV KO A AttO : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × (((Digest × KO) × A) × (Bool × Bool))) :=
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      specO.setupO.bind fun ko =>
        (adv ((kAV, vkBytesF rF), specO.vkBytesO ko)).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            (specO.verifyO (specO.attemptO ko (outerOut (kAV, a)))).bind fun okO =>
              .pure (kAV, (((rF, ko), a), (okF, okO)))

/-- Frontend marginal reduction: drops `specO.verifyO` and `V_I.verifyM` (`prob_bind_le_prob`)
and commutes `setupAV` past `setupF` (`prob_bind_comm`). -/
theorem prob_frontendOuterJoint_frontend_le {KAV KO A AttO Node : Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → Node)
    (FrontBad : (ByteArray × ByteArray × ByteArray) → Prop) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        FrontBad (outF (out.1.1, out.1.2.1.2)))
      (frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun d => encodeKey (keyWith keyF d))
        verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        FrontBad (outF (r.1.2.1, r.1.2.2.2)))
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendJointFrontAdv setupAV specO adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] := by
  have hSplit :
      frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun d => encodeKey (keyWith keyF d))
        verifyMF specO adv outF outerOut V_I rootI =
      (frontendOuterStageF setupAV (keygenRoot sysF TF) (fun d => encodeKey (keyWith keyF d))
        verifyMF specO adv outF).bind fun q =>
        (specO.verifyO (specO.attemptO q.2.1.2 (outerOut (q.1, q.2.2.1)))).bind fun okO =>
          (V_I.verifyM (rootI (q.1, (((q.2.1.1, q.2.1.2), q.2.2.1), (q.2.2.2, okO))))).bind fun okI =>
            .pure ((q.1, (((q.2.1.1, q.2.1.2), q.2.2.1), (q.2.2.2, okO))), okI) := by
    unfold frontendOuterJointExp frontendOuterStageF
    simp only [bind_assoc, pure_bind]
  rw [hSplit]
  have hDrop :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          FrontBad (outF (out.1.1, out.1.2.1.2)))
        ((frontendOuterStageF setupAV (keygenRoot sysF TF) (fun d => encodeKey (keyWith keyF d))
          verifyMF specO adv outF).bind fun q =>
          (specO.verifyO (specO.attemptO q.2.1.2 (outerOut (q.1, q.2.2.1)))).bind fun okO =>
            (V_I.verifyM (rootI (q.1, (((q.2.1.1, q.2.1.2), q.2.2.1), (q.2.2.2, okO))))).bind fun okI =>
              .pure ((q.1, (((q.2.1.1, q.2.1.2), q.2.2.1), (q.2.2.2, okO))), okI)) [] ≤
      prob (fun q l =>
          AcceptedBatchInWithCap rowCapF keyF l q.2.1.1 (outF (q.1, q.2.2.1)) ∧
          FrontBad (outF (q.1, q.2.2.1)))
        (frontendOuterStageF setupAV (keygenRoot sysF TF) (fun d => encodeKey (keyWith keyF d))
          verifyMF specO adv outF) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hRest ⟨hAcc, hBad⟩ => ?_
    obtain ⟨okO, l₁, hO, hRest2⟩ := outcome_bind.mp hRest
    obtain ⟨okI, l₂, hI, hP⟩ := outcome_bind.mp hRest2
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨acceptedBatchInWithCap_prefix_anti (hO.prefix.trans hI.prefix) hAcc, hBad⟩
  refine hDrop.trans_eq ?_
  have hInv :
      DLookupInvariant (fun (q : KAV × ((Digest × KO) × (A × Bool))) l =>
        AcceptedBatchInWithCap rowCapF keyF l q.2.1.1 (outF (q.1, q.2.2.1)) ∧
        FrontBad (outF (q.1, q.2.2.1))) := by
    intro q l₁ l₂ hl
    exact and_congr
      (acceptedBatchInWithCap_dlookup rowCapF keyF q.2.1.1 (outF (q.1, q.2.2.1)) () l₁ l₂ hl)
      Iff.rfl
  unfold frontendOuterStageF
  rw [prob_bind_comm hInv setupAV (keygenRoot sysF TF)]
  let repack : KAV × ((Digest × KO) × (A × Bool)) → (Digest × (KAV × (KO × A))) × Bool :=
    fun q => ((q.2.1.1, (q.1, (q.2.1.2, q.2.2.1))), q.2.2.2)
  have hExp :
      byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendJointFrontAdv setupAV specO adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2)) =
      ((keygenRoot sysF TF).bind fun rF =>
        setupAV.bind fun kAV =>
          specO.setupO.bind fun ko =>
            (adv ((kAV, encodeKey (keyWith keyF rF)), specO.vkBytesO ko)).bind fun a =>
              (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                .pure (kAV, ((rF, ko), (a, okF)))).bind fun q => .pure (repack q) := by
    unfold byteExperiment keyedAdversary frontendJointFrontAdv
    simp only [bind_assoc, pure_bind, repack]
  rw [hExp, prob_bind_pure]

/-- Outer marginal reduction: drops `V_I.verifyM` (`prob_bind_le_prob`) and commutes
`(setupAV, setupF)` past `specO.setupO` (`prob_bind_comm`). -/
theorem prob_frontendOuterJoint_outer_le {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → Node) :
    prob (fun out l =>
        specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)))
      (frontendOuterJointExp setupAV setupF vkBytesF verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun out l =>
        specO.OuterAccepts out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)) l ∧
        ¬ specO.OuterStmt out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko =>
          (frontendJointOuterAdv setupAV setupF vkBytesF verifyMF adv outF (specO.vkBytesO ko)).bind
            fun ka => .pure (ko, ka))
        (fun p => specO.attemptO p.1 (outerOut (p.2.1.1, p.2.2.1)))) [] := by
  have hSplit :
      frontendOuterJointExp setupAV setupF vkBytesF verifyMF specO adv outF outerOut V_I rootI =
      (frontendOuterStageO setupAV setupF vkBytesF verifyMF specO adv outF outerOut).bind fun q =>
        (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI) := by
    unfold frontendOuterJointExp frontendOuterStageO
    simp only [bind_assoc, pure_bind]
  rw [hSplit]
  have hDrop :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)))
        ((frontendOuterStageO setupAV setupF vkBytesF verifyMF specO adv outF outerOut).bind fun q =>
          (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI)) [] ≤
      prob (fun q l =>
          specO.OuterAccepts q.2.1.1.2 (outerOut (q.1, q.2.1.2)) l ∧
          ¬ specO.OuterStmt q.2.1.1.2 (outerOut (q.1, q.2.1.2)))
        (frontendOuterStageO setupAV setupF vkBytesF verifyMF specO adv outF outerOut) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨okI, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨specO.outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDrop.trans_eq ?_
  have hInv :
      DLookupInvariant (fun (q : KAV × (((Digest × KO) × A) × (Bool × Bool))) l =>
        specO.OuterAccepts q.2.1.1.2 (outerOut (q.1, q.2.1.2)) l ∧
        ¬ specO.OuterStmt q.2.1.1.2 (outerOut (q.1, q.2.1.2))) := by
    intro q l₁ l₂ hl
    exact and_congr (specO.outerAccepts_dlookup q.2.1.1.2 (outerOut (q.1, q.2.1.2)) () l₁ l₂ hl)
      Iff.rfl
  let setupAVF : OracleComp ByteAns (KAV × Digest) :=
    setupAV.bind fun kAV => setupF.bind fun rF => .pure (kAV, rF)
  have hStageO :
      frontendOuterStageO setupAV setupF vkBytesF verifyMF specO adv outF outerOut =
      setupAVF.bind fun p =>
        specO.setupO.bind fun ko =>
          (adv ((p.1, vkBytesF p.2), specO.vkBytesO ko)).bind fun a =>
            (verifyMF (p.2, pinnedBatchOf (outF (p.1, a)).2.2)).bind fun okF =>
              (specO.verifyO (specO.attemptO ko (outerOut (p.1, a)))).bind fun okO =>
                .pure (p.1, (((p.2, ko), a), (okF, okO))) := by
    unfold frontendOuterStageO setupAVF
    simp only [bind_assoc, pure_bind]
  rw [hStageO, prob_bind_comm hInv setupAVF specO.setupO]
  let repack : KAV × (((Digest × KO) × A) × (Bool × Bool)) →
      (KO × ((KAV × Digest) × (A × Bool))) × Bool :=
    fun q => ((q.2.1.1.2, ((q.1, q.2.1.1.1), (q.2.1.2, q.2.2.1))), q.2.2.2)
  have hExp :
      byteExperiment specO.verifyO
        (specO.setupO.bind fun ko =>
          (frontendJointOuterAdv setupAV setupF vkBytesF verifyMF adv outF (specO.vkBytesO ko)).bind
            fun ka => .pure (ko, ka))
        (fun p => specO.attemptO p.1 (outerOut (p.2.1.1, p.2.2.1))) =
      (specO.setupO.bind fun ko =>
        setupAVF.bind fun p =>
          (adv ((p.1, vkBytesF p.2), specO.vkBytesO ko)).bind fun a =>
            (verifyMF (p.2, pinnedBatchOf (outF (p.1, a)).2.2)).bind fun okF =>
              (specO.verifyO (specO.attemptO ko (outerOut (p.1, a)))).bind fun okO =>
                .pure (p.1, (((p.2, ko), a), (okF, okO)))).bind fun q => .pure (repack q) := by
    unfold byteExperiment frontendJointOuterAdv setupAVF
    simp only [bind_assoc, pure_bind, repack]
  rw [hExp, prob_bind_pure]

/-- Inner marginal reduction: exact definitional identity into the inner two-key PCD experiment. -/
theorem prob_frontendOuterJoint_inner_le {KAV KO A AttO Node : Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l => out.2 = true ∧ InnerBad (rootI out.1) l)
      (frontendOuterJointExp setupAV setupF vkBytesF verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv setupF vkBytesF verifyMF specO adv outF outerOut))
        rootI) [] := by
  rw [frontendOuterJointExp_eq_innerExperiment]

/-- **Full 4-Stage Frontend → `IxonLite` → Compiled `IxVM` → Aggregation Failure Event:**
combines `PcdCompiledLeafShardedTopoFails` (full single/two-run `VSet.{u}` consistency & 3-way
`no-False`, `hCoh`-free `TopoShardOrdered` `PartitionGlue` gluing, and `hCoh`-free
`TopoShardOrdered` `CompiledLeaf` sharded kernel model) WITH tree-wide
`FrontendIxVMComposedConclusion hΩ dF dV` across EVERY kind-0 compiled-`IxVM` leaf at depth `≤ d`
in the aggregation tree! -/
def FrontendPcdShardedTopoFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch n₀ d l ∨
  (∃ (dF : Digest8) (p : List ℕ) (n : ByteNode) (dV : Digest8),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

/-- **Zero-cost Frontend × IxVM tree-wide composition step:** if the frontend claim succeeds
(`CompiledElabIxonLiteConclusion dF`) AND the inner PCD tree succeeds
(`¬ PcdCompiledLeafShardedTopoFails`), then `FrontendIxVMComposedConclusion hΩ dF dV` holds for
EVERY kind-0 compiled-`IxVM` leaf in the depth-`d` tree! -/
theorem not_frontendPcdShardedTopoFails_of_not_front_and_inner
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig}
    {view : IxVM.Refinement.View} {hashedBlobs refs : List ByteArray}
    {b₀ : _root_.Address} {entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry}
    {Dep : _root_.Address → _root_.Address → Prop}
    {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hFrontOk : ∀ dF : Digest8, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF)
    (hInnerOk : ¬ PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
      kA kV idxV ch n₀ d l) :
    ¬ FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF claimsF kA kV idxV ch n₀ d l := by
  rintro (hInner | ⟨dF, p, n, dV, hclF, hp, hn, hVm, hclV, hNotComp⟩)
  · exact hInnerOk hInner
  · have hF : CompiledElabIxonLiteConclusion dF := hFrontOk dF hclF
    have hLeafFull : IxVMVSetFullLeafConclusion hΩ dV :=
      Classical.byContradiction fun hNotLeaf =>
        hInnerOk (Or.inl (Or.inl ⟨p, n, dV, hp, hn, hVm, hclV, hNotLeaf⟩))
    exact hNotComp (frontendIxVMComposedConclusion_of_conclusions hΩ hF hLeafFull.1.1)

/-- **Unified 4-Stage Shared-Oracle ROM Union Bound:** splits joint 4-stage bad acceptance
(outer failure OR frontend failure OR full tree-wide `FrontendPcdShardedTopoFails` while frontend,
outer, AND inner verifiers all accept) into the exact 3-way sum of the frontend, outer, and inner
marginal errors over ONE shared `ByteAns` random oracle (zero extra probability for tree-wide
`FrontendIxVMComposedConclusion`). -/
theorem prob_frontendOuterJoint_union_le
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {KAV KO A AttO : Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns ByteNode)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → ByteNode)
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    (entryIdxF : ℕ) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode) (d : ℕ) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
          (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
            ¬ CompiledElabIxonLiteConclusion dF) ∨
          FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
            entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
      (frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (r.1.2.1, r.1.2.2.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF)
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendJointFrontAdv setupAV specO adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] +
    prob (fun out l =>
        specO.OuterAccepts out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)) l ∧
        ¬ specO.OuterStmt out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko =>
          (frontendJointOuterAdv setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF adv outF (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
        (fun p => specO.attemptO p.1 (outerOut (p.2.1.1, p.2.2.1)))) [] +
    prob (fun r l =>
        r.2 = true ∧
        PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          kA kV idxV ch (rootI r.1) d l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv (keygenRoot sysF TF)
          (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut))
        rootI) [] := by
  let E_F := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
    ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
      ¬ CompiledElabIxonLiteConclusion dF
  let E_O := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
    ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2))
  let E_I := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    out.2 = true ∧
    PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
      kA kV idxV ch (rootI out.1) d l
  have hSplit1 := prob_le_add_of_outcome
    (E := fun out l =>
      AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
      specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
        (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF) ∨
        FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
          entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
    (E₁ := fun out l => E_F out l ∨ E_O out l)
    (E₂ := E_I)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun out l _ ⟨hAccF, hAccO, hAccI, hDisj⟩ => by
      by_cases hFBad : ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF
      · exact Or.inl (Or.inl ⟨hAccF, hFBad⟩)
      · rcases hDisj with hNotO | hFBad' | hTreeBad
        · exact Or.inl (Or.inr ⟨hAccO, hNotO⟩)
        · exact False.elim (hFBad hFBad')
        · refine Or.inr ⟨hAccI, Classical.byContradiction fun hInnerOk => ?_⟩
          have hFrontOk : ∀ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 →
              CompiledElabIxonLiteConclusion dF :=
            fun dF hcl => Classical.byContradiction fun hnot => hFBad ⟨dF, hcl, hnot⟩
          exact not_frontendPcdShardedTopoFails_of_not_front_and_inner hΩ hFrontOk hInnerOk hTreeBad
  have hSplit2 := prob_le_add_of_outcome
    (E := fun out l => E_F out l ∨ E_O out l) (E₁ := E_F) (E₂ := E_O)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun _ _ _ h => h
  have hF := prob_frontendOuterJoint_frontend_le rowCapF keyF sysF TF setupAV verifyMF specO adv
    outF outerOut V_I rootI (fun o => ∃ dF : Digest8, ClaimsFor entryIdxF dF o.1 ∧
      ¬ CompiledElabIxonLiteConclusion dF)
  have hO := prob_frontendOuterJoint_outer_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
  have hI := prob_frontendOuterJoint_inner_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
    (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV ch · d ·)
  exact hSplit1.trans (add_le_add (hSplit2.trans (add_le_add hF hO)) hI)

/-- **Zero-bit-loss 4-stage transparent arithmetic (`1/2^124 + 1/2^124 + 1/2^123 = 1/2^122`):**
adding the 124-bit frontend proof alongside the 124-bit transparent outer proof and 123-bit inner
PCD proof preserves the exact 122-bit max-work ceiling and 123-bit sum-work bound! -/
theorem front124_outer124_aggr123_le {wF wO wI : ℝ}
    (hwF : 0 ≤ wF) (hwO : 0 ≤ wO) (_hwI : 0 ≤ wI) :
    wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 + wI / (2 : ℝ) ^ 123 ≤
      (wF + wO + wI) / (2 : ℝ) ^ 123 ∧
    wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 + wI / (2 : ℝ) ^ 123 ≤
      max (max wF wO) wI / (2 : ℝ) ^ 122 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 123 := by positivity
  have hpow124 : (2 : ℝ) ^ 124 = 2 * (2 : ℝ) ^ 123 := by ring
  have hpow122 : (2 : ℝ) ^ 123 = 2 * (2 : ℝ) ^ 122 := by ring
  have hFO1 : wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 ≤ (wF + wO) / (2 : ℝ) ^ 123 := by
    rw [hpow124]
    have h1 : wF / (2 * (2 : ℝ) ^ 123) + wO / (2 * (2 : ℝ) ^ 123) =
        ((wF + wO) / 2) / (2 : ℝ) ^ 123 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hSum : wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 + wI / (2 : ℝ) ^ 123 ≤
      (wF + wO + wI) / (2 : ℝ) ^ 123 := by
    have h := add_le_add hFO1 (le_refl (wI / (2 : ℝ) ^ 123))
    have heq : (wF + wO) / (2 : ℝ) ^ 123 + wI / (2 : ℝ) ^ 123 = (wF + wO + wI) / (2 : ℝ) ^ 123 := by
      ring
    rwa [heq] at h
  have hMax : wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 + wI / (2 : ℝ) ^ 123 ≤
      max (max wF wO) wI / (2 : ℝ) ^ 122 := by
    let M := max (max wF wO) wI
    have hFM : wF ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hOM : wO ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hIM : wI ≤ M := le_max_right _ _
    have h1 : wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ 124 + wI / (2 : ℝ) ^ 123 =
        ((wF + wO) / 2 + wI) / (2 : ℝ) ^ 123 := by
      rw [hpow124]; ring
    have h2 : M / (2 : ℝ) ^ 122 = (2 * M) / (2 : ℝ) ^ 123 := by
      rw [hpow122]; ring
    rw [h1, h2]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  exact ⟨hSum, hMax⟩

/-- **4-stage hiding / ZK (`--stark-zk`) arithmetic (`wF / 2^124 + wO / 2^123.7 + wI / 2^123`):**
bounds the exact sum by `(wF + wO + wI) / 2^123` AND by `max (max wF wO) wI / 2^121`. -/
theorem front124_outer123_7_aggr123_le {wF wO wI : ℝ}
    (hwF : 0 ≤ wF) (hwO : 0 ≤ wO) (hwI : 0 ≤ wI) :
    wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123 ≤
      (wF + wO + wI) / (2 : ℝ) ^ 123 ∧
    wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123 ≤
      max (max wF wO) wI / (2 : ℝ) ^ 121 := by
  have hpos : (0 : ℝ) < (2 : ℝ) ^ 123 := by positivity
  have hpow124 : (2 : ℝ) ^ 124 = 2 * (2 : ℝ) ^ 123 := by ring
  have hpow121 : (2 : ℝ) ^ 123 = 4 * (2 : ℝ) ^ 121 := by ring
  have hF123 : wF / (2 : ℝ) ^ 124 ≤ wF / (2 : ℝ) ^ 123 := by
    rw [hpow124]
    have h1 : wF / (2 * (2 : ℝ) ^ 123) = (wF / 2) / (2 : ℝ) ^ 123 := by ring
    rw [h1]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  have hOI : wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123 ≤ (wO + wI) / (2 : ℝ) ^ 123 :=
    outer123_7_add_aggr123_le hwO
  have hSum : wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123 ≤
      (wF + wO + wI) / (2 : ℝ) ^ 123 := by
    have h := add_le_add hF123 hOI
    have heq1 : wF / (2 : ℝ) ^ 124 + (wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123) =
        wF / (2 : ℝ) ^ 124 + wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / (2 : ℝ) ^ 123 := by ring
    have heq2 : wF / (2 : ℝ) ^ 123 + (wO + wI) / (2 : ℝ) ^ 123 =
        (wF + wO + wI) / (2 : ℝ) ^ 123 := by ring
    rw [heq1, heq2] at h
    exact h
  have hMax : (wF + wO + wI) / (2 : ℝ) ^ 123 ≤ max (max wF wO) wI / (2 : ℝ) ^ 121 := by
    let M := max (max wF wO) wI
    have hFM : wF ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hOM : wO ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    have hIM : wI ≤ M := le_max_right _ _
    have hM0 : 0 ≤ M := le_trans hwI hIM
    have h2 : M / (2 : ℝ) ^ 121 = (4 * M) / (2 : ℝ) ^ 123 := by
      rw [hpow121]; ring
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) hpos.le
  exact ⟨hSum, hSum.trans hMax⟩

end FourStageJoint

/-! ## Section 2: 4-Stage Transparent `OuterCompact` Headlines (122–123 Bits, Zero Bit Loss) -/

section TransparentFourStage

/-- **4-Stage Shared-Oracle Transparent `OuterCompact` → Compiled Aggregator → Certified Compiled
`IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded
Gluing in `VSet.{u}` (122–123 bits):**
Over ONE shared lazily sampled `ByteAns` random oracle (`frontendOuterJointExp`), composes:
1. 124-bit compiled frontend (`compiled_frontend_elab_ixon_lite_certified_bits_124_withCap`),
2. 124-bit transparent outer compression (`outerVerify_source_sound_closed`), AND
3. 123-bit compiled-`IxVM`-in-compiled-aggregation depth-`d` PCD
   (`compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap`),
simultaneously certifying `OuterMirrorLenientHolds`, `CompiledElabIxonLiteConclusion`,
`PcdCompiledLeafShardedTopoFails` (single/two-run `VSet.{u}` consistency & 3-way `no-False`,
`TopoShardOrdered` `PartitionGlue`, `CompiledLeaf` sharded kernel model), AND tree-wide
`FrontendIxVMComposedConclusion hΩ dF dV` across EVERY kind-0 leaf at depth `≤ d` at
`≤ (workF + workO + workI) / 2^123 + ∑ κ` and `≤ max (max workF workO) workI / 2^122 + ∑ κ`! -/
theorem compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer Transparent `OuterCompact`
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    -- 3. Compiled Aggregator
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hpinV_facts, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := TightBound.prob_le_of_min_le
    (htb (((Digest × Digest) × Digest) × (A × Bool))
      (frontendJointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
      (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
      ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
      (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
      (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
      (fun p => outerOut (p.1.1, p.2.1)))
    (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT _ _)
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩

/-- **Grand Production 4-Stage Shared-Oracle Transparent `OuterCompact` → Production Fixed-Leaf-VK
Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) →
Driver-Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free
`TopoShardOrdered` Sharded Gluing in `VSet.{u}` (122–123 bits):**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to transparent outer STARK
over ONE shared `ByteAns` random oracle with zero bit loss (`≤ max / 2^122 + ∑ κ`). -/
theorem compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer Transparent `OuterCompact`
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    -- 3. Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := TightBound.prob_le_of_min_le
    (htb (((Digest × Digest) × Digest) × (A × Bool))
      (frontendJointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
      (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
      ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
      (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
      (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
      (fun p => outerOut (p.1.1, p.2.1)))
    (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT _ _)
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩


/-- **4-Stage Shared-Oracle Transparent `OuterCompact` → Production Handwritten Aggregator
(`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}`
(122–123 bits):**
Pins `AggregateProgramAstPinned MultiStark.aggregateProgram = true`,
`RecursionVerifierAstPinned MultiStark.recursionProgram = true`, `Nonempty (ModulesArtifact l.prepared)`,
and both frontend & IxVM `IxVMKeyPinFacts` over ONE shared `ByteAns` random oracle with zero bit
loss (`≤ max (max workF workO) workI / 2^122 + ∑ κ`). -/
theorem compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := TightBound.prob_le_of_min_le
    (htb (((Digest × Digest) × Digest) × (A × Bool))
      (frontendJointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
      (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
      ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
      (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
      (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
      (fun p => outerOut (p.1.1, p.2.1)))
    (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT _ _)
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩

end TransparentFourStage

/-! ## Section 3: 4-Stage Hiding / ZK `OuterZkCompact` (`--stark-zk`) Headlines -/

section ZkFourStage

/-- **4-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Compiled Aggregator →
Certified Compiled `IxVM` + Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free
`TopoShardOrdered` Sharded Gluing in `VSet.{u}`:**
ZK parity counterpart to
`compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap`,
bound `≤ workF / 2^124 + workO / 2^123.7 + workI / 2^123 + ∑ κ ≤ (workF + workO + workI) / 2^123 + ∑ κ`. -/
theorem compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer Hiding / ZK `OuterZkCompact` (`--stark-zk`)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    -- 3. Compiled Aggregator
    {sourceA : Generic.Source Fp} {entryA : String} {idxA : ℕ}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink sourceA entryA kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntryA : CompiledAggrEntrySound sourceA entryA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (execChildren : Digest8 → Digest8 → AggregatePure.AggrStepWitness → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        (∀ k Q, 0 ≤ κ k Q) →
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (CompiledAggrWitnessedRel sourceA entryA execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              CompiledAggrWitnessedRel sourceA entryA execChildren kA kV n (ch l n)) ∧
            (∀ l n, Valid l n → IsVmNode kA kV n → CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hpinV_facts, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_aggr_compiledLeaf_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA linkA unitA hEntryA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro execChildren children calls R specO Class κ hκ0 hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, -, hLeafV, hG, hVm, hInnerProb⟩ :=
    hpcd execChildren children calls Class κ hκ0 hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hLeafV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := hOuterBound (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩

/-- **Grand Production 4-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) →
Production Fixed-Leaf-VK Handwritten Aggregator
(`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM`
+ Compiled Frontend (`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in
`VSet.{u}`:**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to `--stark-zk` hiding outer
STARK over ONE shared `ByteAns` random oracle (`≤ (workF + workO + workI) / 2^123 + ∑ κ`). -/
theorem compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer Hiding / ZK `OuterZkCompact` (`--stark-zk`)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    -- 3. Production Fixed-Leaf-VK Handwritten Aggregator (`FixedIxvmKey`)
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := hOuterBound (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩


/-- **4-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten
Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` + Compiled Frontend
(`verifyElabIxonLitePure`) + `hCoh`-Free `TopoShardOrdered` Sharded Gluing in `VSet.{u}`:**
ZK parity counterpart to
`compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap`. -/
theorem compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := hOuterBound (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI cfg view hashedBlobs refs b₀ entries Dep
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩

end ZkFourStage

/-! ## Section 3B: 4-Stage Shared-Oracle `Frontend → IxonLite → Compiled IxVM → Aggregation → Outer STARK → Catalog VSet.{u}` Capstones (Transparent & `--stark-zk` × Both Production Aggregators) -/

section CatalogFourStage

/-- **Full 4-Stage Frontend → `IxonLite` → Compiled `IxVM` → Multi-Member Shape-16 `Catalog` (`.ixc`)
Aggregation Failure Event:**
combines `PcdCatalogVSetFails` (single/two-run `VSet.{u}` consistency & 3-way `no-False`,
arbitrary-binding `TopoShardOrdered` `PartitionGlue` gluing, Shape-16 `Catalog` `AggrDerivation19 ∧
AggrNodeHolds ∧ dynamicLinkDischarges = 0 ∧ ValidElem`, and per-member unconditional `Ax = ∅`
`TopoShardOrdered` concrete `VSet.{u}` `Model` + `Consistent` + `SeedStoredAt`) WITH tree-wide
`FrontendIxVMComposedConclusion hΩ dF dV` across EVERY kind-0 compiled-`IxVM` leaf at depth `≤ d`
in the aggregation tree! -/
def FrontendPcdCatalogVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l ∨
  (∃ (dF : Digest8) (p : List ℕ) (n : ByteNode) (dV : Digest8),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

/-- **Zero-cost Frontend × Catalog PCD composition step:** if the frontend claim succeeds
(`CompiledElabIxonLiteConclusion dF`) AND the inner Catalog PCD tree succeeds
(`¬ PcdCatalogVSetFails`), then `FrontendIxVMComposedConclusion hΩ dF dV` holds for EVERY kind-0
compiled-`IxVM` leaf in the depth-`d` catalog aggregation tree! -/
theorem not_frontendPcdCatalogVSetFails_of_not_front_and_inner
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hFrontOk : ∀ dF : Digest8, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF)
    (hInnerOk : ¬ PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch n₀ d l) :
    ¬ FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
      entryIdxF claimsF kA kV idxV ch n₀ d l := by
  rintro (hInner | ⟨dF, p, n, dV, hclF, hp, hn, hVm, hclV, hNotComp⟩)
  · exact hInnerOk hInner
  · have hF : CompiledElabIxonLiteConclusion dF := hFrontOk dF hclF
    have hLeafFull : IxVMVSetFullLeafConclusion hΩ dV :=
      Classical.byContradiction fun hNotLeaf =>
        hInnerOk (Or.inl (Or.inl ⟨p, n, dV, hp, hn, hVm, hclV, hNotLeaf⟩))
    exact hNotComp (frontendIxVMComposedConclusion_of_conclusions hΩ hF hLeafFull.1.1)

/-- **Unified 4-Stage Shared-Oracle Catalog ROM Union Bound:** splits joint 4-stage bad acceptance
(outer failure OR frontend failure OR full tree-wide `FrontendPcdCatalogVSetFails` while frontend,
outer, AND inner verifiers all accept) into the exact 3-way sum of the frontend, outer, and inner
Catalog PCD marginal errors over ONE shared `ByteAns` random oracle. -/
theorem prob_frontendOuterJoint_catalog_union_le
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {KAV KO A AttO : Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specO : ThreeStageOuterSpec KO AttO)
    (adv : (KAV × ByteArray) × ByteArray → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (outerOut : KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns ByteNode)
    (rootI : KAV × (((Digest × KO) × A) × (Bool × Bool)) → ByteNode)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (entryIdxF : ℕ) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode) (d : ℕ) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
          (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
            ¬ CompiledElabIxonLiteConclusion dF) ∨
          FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
            entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
      (frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (r.1.2.1, r.1.2.2.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF)
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendJointFrontAdv setupAV specO adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] +
    prob (fun out l =>
        specO.OuterAccepts out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)) l ∧
        ¬ specO.OuterStmt out.1.1 (outerOut (out.1.2.1.1, out.1.2.2.1)))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko =>
          (frontendJointOuterAdv setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF adv outF (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
        (fun p => specO.attemptO p.1 (outerOut (p.2.1.1, p.2.2.1)))) [] +
    prob (fun r l =>
        r.2 = true ∧
        PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI r.1) d l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv (keygenRoot sysF TF)
          (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut))
        rootI) [] := by
  let E_F := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
    ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
      ¬ CompiledElabIxonLiteConclusion dF
  let E_O := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
    ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2))
  let E_I := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    out.2 = true ∧
    PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch (rootI out.1) d l
  have hSplit1 := prob_le_add_of_outcome
    (E := fun out l =>
      AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
      specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
        (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF) ∨
        FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
          entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
    (E₁ := fun out l => E_F out l ∨ E_O out l)
    (E₂ := E_I)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun out l _ ⟨hAccF, hAccO, hAccI, hDisj⟩ => by
      by_cases hFBad : ∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF
      · exact Or.inl (Or.inl ⟨hAccF, hFBad⟩)
      · rcases hDisj with hNotO | hFBad' | hTreeBad
        · exact Or.inl (Or.inr ⟨hAccO, hNotO⟩)
        · exact False.elim (hFBad hFBad')
        · refine Or.inr ⟨hAccI, Classical.byContradiction fun hInnerOk => ?_⟩
          have hFrontOk : ∀ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 →
              CompiledElabIxonLiteConclusion dF :=
            fun dF hcl => Classical.byContradiction fun hnot => hFBad ⟨dF, hcl, hnot⟩
          exact not_frontendPcdCatalogVSetFails_of_not_front_and_inner hΩ hFrontOk hInnerOk hTreeBad
  have hSplit2 := prob_le_add_of_outcome
    (E := fun out l => E_F out l ∨ E_O out l) (E₁ := E_F) (E₂ := E_O)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun _ _ _ h => h
  have hF := prob_frontendOuterJoint_frontend_le rowCapF keyF sysF TF setupAV verifyMF specO adv
    outF outerOut V_I rootI (fun o => ∃ dF : Digest8, ClaimsFor entryIdxF dF o.1 ∧
      ¬ CompiledElabIxonLiteConclusion dF)
  have hO := prob_frontendOuterJoint_outer_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
  have hI := prob_frontendOuterJoint_inner_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
    (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV ch · d ·)
  exact hSplit1.trans (add_le_add (hSplit2.trans (add_le_add hF hO)) hI)

/-- **4-Stage Shared-Oracle Transparent `OuterCompact` (122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` +
Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone:**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to multi-member Shape-16
`Catalog` roots over ONE shared `ByteAns` random oracle (`FrontendPcdCatalogVSetFails`). -/
theorem compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer STARK
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    -- 3. Production Handwritten Aggregator
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := TightBound.prob_le_of_min_le
    (htb (((Digest × Digest) × Digest) × (A × Bool))
      (frontendJointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
      (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
      ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
      (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
      (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
      (fun p => outerOut (p.1.1, p.2.1)))
    (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT _ _)
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_catalog_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI sem batchClaim ValidElem
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩


/-- **4-Stage Shared-Oracle Transparent `OuterCompact` (122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM` +
Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone:**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to multi-member Shape-16
`Catalog` roots over ONE shared `ByteAns` random oracle (`FrontendPcdCatalogVSetFails`). -/
theorem compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer STARK
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    -- 3. Production Handwritten Aggregator
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × CertiFri.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
          OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO)
        (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ :=
            (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) +
              ((NS + NTF + (NTF + NF)) * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := TightBound.prob_le_of_min_le
    (htb (((Digest × Digest) × Digest) × (A × Bool))
      (frontendJointOuterAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
      (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
      ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
          ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
      (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
      (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
      (fun p => outerOut (p.1.1, p.2.1)))
    (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT _ _)
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_catalog_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI sem batchClaim ValidElem
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩


/-- **4-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled `IxVM` +
Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone:**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to multi-member Shape-16
`Catalog` roots over ONE shared `ByteAns` random oracle (`FrontendPcdCatalogVSetFails`). -/
theorem compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer STARK
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    -- 3. Production Handwritten Aggregator
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared _root_.MultiStark.aggregateProgram)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := hOuterBound (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_catalog_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI sem batchClaim ValidElem
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩


/-- **4-Stage Shared-Oracle Hiding / ZK `OuterZkCompact` (`--stark-zk`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled `IxVM` +
Compiled Frontend (`verifyElabIxonLitePure`) → Multi-Member Shape-16 `Catalog` (`.ixc`) +
`VSet.{u}` Capstone:**
Unites ALL FOUR production stages end-to-end from Lean surface syntax to multi-member Shape-16
`Catalog` roots over ONE shared `ByteAns` random oracle (`FrontendPcdCatalogVSetFails`). -/
theorem compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hWf : WellFounded (fun y x => sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
    -- 1. Compiled Frontend (`verifyElabIxonLitePure`, parametric `rowCapF ≤ 2^39`)
    {rowCapF : Nat} {frontF : Front} {idxF : Nat}
    (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
      (fun d => (List.ofFn d).map .field))
    {ptrSlopeF ptrSlackF : Nat}
    (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
      cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
    {groupsF : List (String × List String)}
    {idF : String → Except String Nat}
    {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
    {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
    {keyF : Key} {sysF : System Goldilocks Digest}
    {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
    (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
    (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
    (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
    (hsysF : keyF.toPinnedSystem = some sysF)
    (hdecF : decodeKey vkBytesF = some keyF)
    (hkeyF : Pinned.keyOk keyF = true)
    (hbaseF : Pinned.keyedBaseOk keyF = true)
    (hplainF : Pinned.keyedPlainOk keyF = true)
    (hfixedF : Pinned.noFixedOk keyF = false)
    (hrootF : rootChecksFields8B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
    (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
    (hTF : fixedTraceOk sysF
      (FixedTables.fixedTrace sysF
        (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
    (hDepthCapF :
      groupedCallDepth rowCapF
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
    (hHfuelF :
      checkStaticHfuelParametric false rowCapF cF.minFuel
        certF.compiled.inlined.program.functions.length
        certF.compiled.inlined.maxExpandDepth
        cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
        (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
        0 = true)
    (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
    (hqpowF : keyF.params.queryPowBits = 20)
    -- 2. Outer STARK
    {profile : String} {Pf : Profile} {pre : HidingPreset}
    (hP : outerProfile true profile = some Pf) (hpre : outerHidingPreset profile = some pre)
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.key.wireOk = true)
    (hrwO : keyO.randomizerWidth < 65536) (hmlO : keyO.minLogDegree < 65536)
    (hrootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (hkcO : Pf.zkKeyChecksSingleImported pre (encodeZkKey keyO) TO false true = true)
    -- 3. Production Handwritten Aggregator
    {progA : Aiur.Modules.Program Fp}
    {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    -- 4. Driver-Certified Compiled `IxVM` Leaf (`strictOk = true`, parametric `rowCapV ≤ 2^39`)
    {rowCapV : Nat}
    {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
    {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
    {frontOpts : FrontOptions} {fr : Front}
    (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
    {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
    {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
    {deadFieldErase partialEvalTargeted : Bool} {l : TypedLinked}
    (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
      false false false compression fuelErase fuelEraseMin deadFieldErase
      false partialEvalTargeted true true = .ok l)
    (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)).strictOk = true)
    {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
    (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
    (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 : Nat),
      ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
        [encVerifyParams transCIds p,
         .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7] =
        .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7)))
    {bindSlope bindSlack maxDepth : Nat}
    (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
      l.prepared.environment.source bindSlope bindSlack maxDepth)
    (hBindFids : c23.bindings23.map Prod.fst = l.boundFunIds)
    {groupsV : List (String × List String)}
    {idV : String → Except String Nat}
    {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
    {exV : Aiur.Execution.Export Fp} {idxV : Nat}
    {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
    {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
    (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
    (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
    (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
    (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
    (hsV : kV.toPinnedSystem = some sysV)
    (hdecV : decodeKey vkV = some kV)
    (hfixedV : Pinned.noFixedOk kV = false)
    (hrootV : rootChecksFields8B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
    (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
    (hDepthCapV :
      groupedCallDepth rowCapV
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
    (hHfuelV :
      checkStaticHfuelParametric false rowCapV fuelEraseMin
        certV.compiled.inlined.program.functions.length
        certV.compiled.inlined.maxExpandDepth
        bindSlope bindSlack
        (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
        (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
          (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
          rowCapV)
        0 = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    let profF := aiurProfile keyF
    let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
    let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
    ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
      (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO)
        (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
          ByteQueries.byteBatchQueries sysO.fri.numQueries 1) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (preparedA : Aiur.Modules.Prepared progA)
        (argsOf : ByteArray → List (Aiur.SourceValue Fp))
        (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
        (children : Log ByteAns → ByteNode → List ByteNode)
        (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let R := twoKeyRecSystem (aiurProfile kA) (aiurProfile kV) kA kV Pinned.proofMessagesBytes
          hvA hvV children calls
        let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
          (fun _ cp => OuterMirrorLenientHolds
            (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
        ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
        ChildKnowledgeAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
          Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
          (Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV) κ →
        ∀ (A : Type) (adv : ((Digest × Digest) × ByteArray) × ByteArray → OracleComp ByteAns A)
          (Q WF : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
          ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
            (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
            (rootI : (Digest × Digest) × (((Digest × Digest) × A) × (Bool × Bool)) → ByteNode),
          Class (((Digest × Digest) × A) × (Bool × Bool))
            (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut) rootI →
          ∀ WI : Bool → ℕ,
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ d : ℕ,
          let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
          let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
          let Q_in := NTF + NTO + Q + (NTF + NF) + (NTO + NO)
          let W_in : Bool → ℕ := fun b =>
            (NTF + NTO + (NTF + NF) + (NTO + NO)) *
              ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + WI b
          let workF : ℝ :=
            (((NTF + (NS + NTO + Q)) + (NTF + NF) + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
          let workO : ℝ := (((NTO + (NS + NTF + Q + (NTF + NF))) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
          ∃ (Valid : Log ByteAns → ByteNode → Prop)
            (ch : Log ByteAns → ByteNode → List ByteNode),
            (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
              Ix.Cert.Aggr.HandwrittenAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV n (ch l n)) ∧
            (∀ l n, R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
            (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
            let p := prob (fun out l =>
                AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
                specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
                out.2 = true ∧
                (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                  (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                    ¬ CompiledElabIxonLiteConclusion dF) ∨
                  FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
                    entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
              (frontendOuterJointExp
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
                verifyMF specO adv outF outerOut R.verifier rootI) []
            p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
            p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in := by
  obtain ⟨hpinF_facts, -, -, verifyMF, hvF, hFront124⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨vO, hvO, hOuterBound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, vA, hvA, vV, hvV, hpcd⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCapV hHfuelV s₀
  refine ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts, verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
  let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
  let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
  have hSF_QB : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × Digest) × A) × (Bool × Bool))
        (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut) rootI :=
    frontendJointInnerAdv_loadBounded hSF_QB _ hvF.queryBound specO
      (aiurProfile kA) (aiurProfile kV) hWI outF outerOut rootI
  have hInnerQB :
      ∀ k, (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut k).QueryBound Q_in :=
    frontendJointInnerAdv_queryBound hSF_QB _ hvF.queryBound specO hQ outF outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK (((Digest × Digest) × A) × (Bool × Bool))
      (frontendJointInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontProb := (hFront124 ((Digest × Digest) × (Digest × A))
    (frontendJointFrontAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specO adv)
    (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
    (frontendJointFrontAdv_queryBound hNS_QB specO hQ)
    (frontendJointFrontAdv_queryCost_v6Batch hNS_QB specO _ hWF)
    (fun p => outF (p.1, p.2.2))).1
  have hOuterProb := hOuterBound (((Digest × Digest) × Digest) × (A × Bool))
    (frontendJointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF adv outF)
    (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards))
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest8, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem
              entryIdxF (outF (out.1.1, out.1.2.1.2)).1 kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_catalog_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI sem batchClaim ValidElem
      entryIdxF kA kV idxV ch d
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩

end CatalogFourStage

/-! ## Section 4: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.H3.FrontendOuterE2E.prob_frontendOuterJoint_frontend_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_frontend_le

/-- info: 'Refine.H3.FrontendOuterE2E.prob_frontendOuterJoint_outer_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_outer_le

/-- info: 'Refine.H3.FrontendOuterE2E.prob_frontendOuterJoint_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_union_le

/-- info: 'Refine.H3.FrontendOuterE2E.not_frontendPcdShardedTopoFails_of_not_front_and_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_frontendPcdShardedTopoFails_of_not_front_and_inner

/-- info: 'Refine.H3.FrontendOuterE2E.front124_outer124_aggr123_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms front124_outer124_aggr123_le

/-- info: 'Refine.H3.FrontendOuterE2E.front124_outer123_7_aggr123_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms front124_outer123_7_aggr123_le

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_compiledLeaf_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap


/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.not_frontendPcdCatalogVSetFails_of_not_front_and_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_frontendPcdCatalogVSetFails_of_not_front_and_inner

/-- info: 'Refine.H3.FrontendOuterE2E.prob_frontendOuterJoint_catalog_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_catalog_union_le

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.H3.FrontendOuterE2E.compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.H3.FrontendOuterE2E
