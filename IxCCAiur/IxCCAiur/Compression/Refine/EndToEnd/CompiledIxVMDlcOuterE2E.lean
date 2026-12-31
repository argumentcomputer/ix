import IxCCAiur.Frontend.CompiledEndToEnd
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendOuterE2E

/-!
# 3-Stage & 4-Stage Outer STARK E2E Soundness for Shape-17 `DynamicLink` (DLCs) & Shape-18 Linked `CheckEnv`
(`Refine.EndToEnd.CompiledIxVMDlcOuterE2E`)

Provides the 3-stage and 4-stage Outer STARK E2E soundness theorems for:
* **Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`)** via
  `CompiledIxVMAggrE2E.PcdDynamicLinkVSetFails` and `FrontendPcdDynamicLinkVSetFails`, and
* **Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`** via
  `CompiledIxVMAggrE2E.PcdLinkedCheckEnvVSetFails` and `FrontendPcdLinkedCheckEnvVSetFails`,

across the complete 4-dimensional production matrix (`2 × 2 × 2 × 6 = 48` headline capstones):
* **Stages (2):**
  - 3-stage `Compiled IxVM → Aggregation → Outer STARK` over ONE shared `ByteAns` random oracle
    (`threeStageJointExp`: `124 + 123 → 123 / 122` bits transparent,
    `123.7 + 123 → 123 / 122` bits hiding/`--stark-zk`), and
  - 4-stage `Frontend (verifyElabIxonLitePure) → IxonLite → Compiled IxVM → Aggregation → Outer STARK`
    over ONE shared `ByteAns` random oracle (`frontendOuterJointExp`:
    `124 + 124 + 123 → 123 / 122` bits transparent [zero bit loss!],
    `124 + 123.7 + 123 → 123 / 121` bits hiding/`--stark-zk`).
* **Root Shapes (2):** Shape-17 `DynamicLink` & Shape-18 Linked `CheckEnv`.
* **Production Aggregators (2):** Handwritten `MultiStark.aggregateProgram` (`handwritten_aggr`) &
  fixed-leaf-VK `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV` (`fixed_ixvm_aggr`).
* **Outer STARK Modes (6):**
  1. Transparent `OuterCompact` (`OuterMirrorLenientHolds`),
  2. Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3 live path),
  3. Constructive bridge-free transparent `LeanTiling2V1` Option C (`SingleCircuit`, unguarded,
     ZERO `OuterTiling2SingleMirrorBridge`),
  4. Constructive bridge-free transparent `LeanTiling2V1` Option B (`MixedCompact`, strict unguarded
     `outerProfileStrict false`, ZERO `OuterTiling2MixedMirrorBridge`),
  5. Constructive bridge-free pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`,
     unguarded, ZERO `OuterTiling2SingleMirrorBridge`),
  6. Constructive bridge-free pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact`, strict
     unguarded `outerProfileStrict true`, ZERO `OuterTiling2MixedMirrorBridge`).

## Module Structure
1. **Section 1:** Factored 4-stage failure events (`FrontendComposeFails`,
   `FrontendPcdDynamicLinkVSetFails`, `FrontendPcdLinkedCheckEnvVSetFails`), generic 4-stage union
   bound (`prob_frontendOuterJoint_compose_union_le`), reusable outer/inner/3-stage/4-stage
   soundness predicates and master composition combinators
   (`threeStage_{transparent,zk}_outer_pcd_compose`,
   `fourStage_{transparent,zk}_outer_pcd_compose`), and 6 thin outer-source adapters.
2. **Section 2:** Shape-17 `DynamicLink` × Production Handwritten Aggregator (`handwritten_aggr`,
   6 three-stage + 6 four-stage = 12 headlines).
3. **Section 3:** Shape-17 `DynamicLink` × Production Fixed-Leaf-VK Handwritten Aggregator
   (`fixed_ixvm_aggr`, 6 three-stage + 6 four-stage = 12 headlines).
4. **Section 4:** Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Handwritten Aggregator
   (`handwritten_aggr`, 6 three-stage + 6 four-stage = 12 headlines).
5. **Section 5:** Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Fixed-Leaf-VK
   Handwritten Aggregator (`fixed_ixvm_aggr`, 6 three-stage + 6 four-stage = 12 headlines).
6. **Section 6:** Mechanical `#guard_msgs (whitespace := lax) in #print axioms` audit fences on
   every public combinator and all 48 headline capstones.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings;
strictly standard axioms `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMDlcOuterE2E

/- The row profile of the link (`--profile-rows`): untrusted advice. Theorems below that mention
it hold for every profile, so they cover the profile-guided link that ships. -/
variable {profileRows : Std.HashMap String Nat}

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 Digest16 ClaimsFor callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.BigNatWholeProof (BigPtrEqClockBudgetRelative)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (AcceptedBatchInWithCap rootChecksFields16B)
open IxCCAiur.Frontend (verifyElabIxonLitePure)
open IxCCAiur.Frontend.CompiledEndToEnd
  (CertifiedFrontendLinkedBelow CompiledElabIxonLiteConclusion FrontendIxVMComposedConclusion
   frontendIxVMComposedConclusion_of_conclusions
   compiled_frontend_elab_ixon_lite_certified_bits_124_withCap)
open Refine.Outer
  (OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E

universe u

/-! ## Section 1: Factored Failure Events, Soundness Predicates & 3-Stage / 4-Stage Master Combinators -/

/-- **Generic 4-Stage Frontend × PCD Tree-Wide Composition Failure Event (`FrontendComposeFails`):**
extends any depth-`d` inner PCD failure event `InnerFails` with tree-wide
`FrontendIxVMComposedConclusion hΩ dF dV` across EVERY kind-0 compiled-`IxVM` leaf at depth `≤ d`. -/
def FrontendComposeFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  InnerFails ch n₀ d l ∨
  (∃ (dF : Digest16) (p : List ℕ) (n : ByteNode) (dV : Digest16),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

/-- **4-Stage Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) + `VSet.{u}` +
`TopoShardOrdered` + Frontend Composition Failure Event (`FrontendPcdDynamicLinkVSetFails`):**
combines `PcdDynamicLinkVSetFails` with tree-wide `FrontendIxVMComposedConclusion hΩ dF dV` across
every kind-0 compiled-`IxVM` leaf at depth `≤ d` in the aggregation tree. -/
def FrontendPcdDynamicLinkVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (accepts : Ix.DynamicLink.TraceRelation)
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l ∨
  (∃ (dF : Digest16) (p : List ℕ) (n : ByteNode) (dV : Digest16),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

/-- **4-Stage Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` + `VSet.{u}` + `TopoShardOrdered` +
Frontend Composition Failure Event (`FrontendPcdLinkedCheckEnvVSetFails`):**
combines `PcdLinkedCheckEnvVSetFails` with tree-wide `FrontendIxVMComposedConclusion hΩ dF dV`
across every kind-0 compiled-`IxVM` leaf at depth `≤ d` in the aggregation tree. -/
def FrontendPcdLinkedCheckEnvVSetFails (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry)
    (batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop)
    (ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (entryIdxF : ℕ) (claimsF : ByteArray)
    (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l ∨
  (∃ (dF : Digest16) (p : List ℕ) (n : ByteNode) (dV : Digest16),
    ClaimsFor entryIdxF dF claimsF ∧
    p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ IsVmNode kA kV n ∧
    ClaimsFor idxV dV n.2.1 ∧
    ¬ FrontendIxVMComposedConclusion hΩ dF dV)

/-- **Zero-cost Frontend × PCD tree-wide composition step:** if the frontend claim succeeds
(`CompiledElabIxonLiteConclusion dF`) AND any inner PCD failure event `InnerFails` containing
`CompiledIxVMVSetFullConsumerFails` does not occur, then `FrontendComposeFails` does not occur. -/
theorem not_frontendComposeFails_of_not_front_and_inner
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hFullImp : CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l)
    (hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF)
    (hInnerOk : ¬ InnerFails ch n₀ d l) :
    ¬ FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV ch n₀ d l := by
  rintro (hInner | ⟨dF, p, n, dV, hclF, hp, hn, hVm, hclV, hNotComp⟩)
  · exact hInnerOk hInner
  · have hF : CompiledElabIxonLiteConclusion dF := hFrontOk dF hclF
    have hLeafFull : IxVMVSetFullLeafConclusion hΩ dV :=
      Classical.byContradiction fun hNotLeaf =>
        hInnerOk (hFullImp (Or.inl ⟨p, n, dV, hp, hn, hVm, hclV, hNotLeaf⟩))
    exact hNotComp (frontendIxVMComposedConclusion_of_conclusions hΩ hF hLeafFull.1.1)

/-- Zero-cost Frontend × Shape-17 `DynamicLink` PCD composition step. -/
theorem not_frontendPcdDynamicLinkVSetFails_of_not_front_and_inner
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {accepts : Ix.DynamicLink.TraceRelation}
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF)
    (hInnerOk : ¬ PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV ch n₀ d l) :
    ¬ FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim
      entryIdxF claimsF kA kV idxV ch n₀ d l :=
  not_frontendComposeFails_of_not_front_and_inner hΩ Or.inl hFrontOk hInnerOk

/-- Zero-cost Frontend × Shape-18 Linked `CheckEnv` PCD composition step. -/
theorem not_frontendPcdLinkedCheckEnvVSetFails_of_not_front_and_inner
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
      _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
      Ix.DynamicLink.LinkedCircuitEntry}
    {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
      (_root_.Address → Prop) → (_root_.Address → Prop) →
      (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
    {ValidLinked : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    {entryIdxF : ℕ} {claimsF : ByteArray}
    {kA kV : Key} {idxV : ℕ}
    {ch : Log ByteAns → ByteNode → List ByteNode} {n₀ : ByteNode} {d : ℕ} {l : Log ByteAns}
    (hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF claimsF → CompiledElabIxonLiteConclusion dF)
    (hInnerOk : ¬ PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV ch n₀ d l) :
    ¬ FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked
      entryIdxF claimsF kA kV idxV ch n₀ d l :=
  not_frontendComposeFails_of_not_front_and_inner hΩ Or.inl hFrontOk hInnerOk

/-- **Unified 4-Stage Shared-Oracle ROM Union Bound (`prob_frontendOuterJoint_compose_union_le`):**
splits joint 4-stage bad acceptance (outer failure OR frontend failure OR `FrontendComposeFails`)
into the exact 3-way sum of frontend, outer, and inner marginal errors over ONE shared `ByteAns`
random oracle, for ANY inner PCD failure event `InnerFails` containing
`CompiledIxVMVSetFullConsumerFails`. -/
theorem prob_frontendOuterJoint_compose_union_le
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
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (entryIdxF : ℕ) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode) (d : ℕ)
    (hFullImp : ∀ n₀ l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
        out.2 = true ∧
        (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
          (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
            ¬ CompiledElabIxonLiteConclusion dF) ∨
          FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
            kA kV idxV ch (rootI out.1) d l))
      (frontendOuterJointExp setupAV (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specO adv outF outerOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (r.1.2.1, r.1.2.2.2)).1 ∧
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
    prob (fun r l => r.2 = true ∧ InnerFails ch (rootI r.1) d l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV (frontendJointInnerAdv (keygenRoot sysF TF)
          (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut))
        rootI) [] := by
  let E_F := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
    ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
      ¬ CompiledElabIxonLiteConclusion dF
  let E_O := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
    ¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2))
  let E_I := fun (out : (KAV × (((Digest × KO) × A) × (Bool × Bool))) × Bool) (l : Log ByteAns) =>
    out.2 = true ∧ InnerFails ch (rootI out.1) d l
  have hSplit1 := prob_le_add_of_outcome
    (E := fun out l =>
      AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
      specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
      out.2 = true ∧
      (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
        (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF) ∨
        FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
          kA kV idxV ch (rootI out.1) d l))
    (E₁ := fun out l => E_F out l ∨ E_O out l)
    (E₂ := E_I)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun out l _ ⟨hAccF, hAccO, hAccI, hDisj⟩ => by
      by_cases hFBad : ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF
      · exact Or.inl (Or.inl ⟨hAccF, hFBad⟩)
      · rcases hDisj with hNotO | hFBad' | hTreeBad
        · exact Or.inl (Or.inr ⟨hAccO, hNotO⟩)
        · exact False.elim (hFBad hFBad')
        · refine Or.inr ⟨hAccI, Classical.byContradiction fun hInnerOk => ?_⟩
          have hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 →
              CompiledElabIxonLiteConclusion dF :=
            fun dF hcl => Classical.byContradiction fun hnot => hFBad ⟨dF, hcl, hnot⟩
          exact not_frontendComposeFails_of_not_front_and_inner hΩ
            (hFullImp (rootI out.1) l) hFrontOk hInnerOk hTreeBad
  have hSplit2 := prob_le_add_of_outcome
    (E := fun out l => E_F out l ∨ E_O out l) (E₁ := E_F) (E₂ := E_O)
    (c := frontendOuterJointExp setupAV (keygenRoot sysF TF)
      (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI)
    (l := []) fun _ _ _ h => h
  have hF := prob_frontendOuterJoint_frontend_le rowCapF keyF sysF TF setupAV verifyMF specO adv
    outF outerOut V_I rootI (fun o => ∃ dF : Digest16, ClaimsFor entryIdxF dF o.1 ∧
      ¬ CompiledElabIxonLiteConclusion dF)
  have hO := prob_frontendOuterJoint_outer_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
  have hI := prob_frontendOuterJoint_inner_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specO adv outF outerOut V_I rootI
    (InnerFails ch · d ·)
  exact hSplit1.trans (add_le_add (hSplit2.trans (add_le_add hF hO)) hI)

/-! ### Reusable Soundness Interface Predicates (Outer, Inner PCD, Frontend, 3-Stage & 4-Stage) -/

/-- **124-bit Transparent Imported Outer Soundness (`OuterTransparent124Bound`):**
unified outer verifier + 124-bit ROM soundness interface satisfied by transparent `OuterCompact`
(`OuterMirrorLenientHolds`) AND constructive bridge-free `LeanTiling2V1` Options C (`SingleCircuit`)
and B (`MixedCompact`, strict unguarded) (`OuterTiling2NarrowMirrorLenientHolds`). -/
def OuterTransparent124Bound (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (OuterStmt : BatchPreamble Goldilocks Digest → Prop) : Prop :=
  let N := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
  let NT := fixedRootQueries GoldilocksExt3.starkModel sysO TO
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool),
    ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NT + N) vO ∧
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) W) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
              Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith keyO out.1.1))
                (output out.1.2).1 (output out.1.2).2 = true) ∧
            ¬ OuterStmt (compactSingleOf (keyWith keyO default).compactShape
              (output out.1.2).1 (output out.1.2).2).preamble)
          (byteExperiment vO (keyedAdversary keyO sysO TO adv)
            fun p => (p.1, compactSingleOf (keyWith keyO default).compactShape
              (output p.2).1 (output p.2).2)) [] ≤
          (((NT + Q) + (NT + N) + W : ℕ) : ℝ) / 2 ^ 124

/-- Monotonicity of `OuterTransparent124Bound` in the outer statement predicate. -/
theorem OuterTransparent124Bound.mono {Pf : Profile} {keyO : Key}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {S₁ S₂ : BatchPreamble Goldilocks Digest → Prop}
    (h : OuterTransparent124Bound Pf keyO sysO TO S₁) (himp : ∀ pre, S₁ pre → S₂ pre) :
    OuterTransparent124Bound Pf keyO sysO TO S₂ := by
  obtain ⟨vO, hvO, hbound⟩ := h
  exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
    (prob_mono (fun _ _ ⟨h1, h2⟩ => ⟨h1, fun hs => h2 (himp _ hs)⟩) _ _).trans
      (hbound A adv Q W hQ hW output)⟩

/-- **123.7-bit Hiding / ZK (`--stark-zk`) Imported Outer Soundness (`OuterZk1237Bound`):**
unified outer verifier + 123.7-bit ROM soundness interface satisfied by pinned-VK `--stark-zk`
`OuterZkCompact` (`OuterMirrorLenientHolds`) AND constructive bridge-free pinned-VK `--stark-zk`
`LeanTiling2V1` Options C (`SingleCircuit`) and B (`MixedCompact`, strict unguarded)
(`OuterTiling2NarrowMirrorLenientHolds`). -/
def OuterZk1237Bound (Pf : Profile) (keyO : ZkKey) (sysO : System Goldilocks Digest)
    (TO : FixedTrace Goldilocks) (OuterStmt : BatchPreamble Goldilocks Digest → Prop) : Prop :=
  let N := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
  let NT := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
  ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool),
    ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NT + N) vO ∧
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      ∀ output : A → ByteArray × ByteArray,
        prob (fun out l =>
            (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
              Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith keyO out.1.1))
                (output out.1.2).1 (output out.1.2).2 = true) ∧
            ¬ OuterStmt (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
              (output out.1.2).1 (output out.1.2).2).preamble)
          (byteExperiment vO (keyedAdversaryZk keyO sysO TO adv)
            fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape
              (output p.2).1 (output p.2).2)) [] ≤
          (((NT + Q) + (NT + N) : ℕ) : ℝ) / (2 : ℝ) ^ (123.7 : ℝ)

/-- Monotonicity of `OuterZk1237Bound` in the outer statement predicate. -/
theorem OuterZk1237Bound.mono {Pf : Profile} {keyO : ZkKey}
    {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {S₁ S₂ : BatchPreamble Goldilocks Digest → Prop}
    (h : OuterZk1237Bound Pf keyO sysO TO S₁) (himp : ∀ pre, S₁ pre → S₂ pre) :
    OuterZk1237Bound Pf keyO sysO TO S₂ := by
  obtain ⟨vO, hvO, hbound⟩ := h
  exact ⟨vO, hvO, fun A adv Q hQ output =>
    (prob_mono (fun _ _ ⟨h1, h2⟩ => ⟨h1, fun hs => h2 (himp _ hs)⟩) _ _).trans
      (hbound A adv Q hQ output)⟩

/-- **124-bit Compiled Frontend (`verifyElabIxonLitePure`) Soundness (`Frontend124Bound`):**
matches the verifier + 124-bit ROM bound produced by
`IxCCAiur.Frontend.CompiledEndToEnd.compiled_frontend_elab_ixon_lite_certified_bits_124_withCap`. -/
def Frontend124Bound (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks) : Prop :=
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool),
    ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF ∧
    ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q W : ℕ),
      (∀ vk, (adv vk).QueryBound Q) →
      (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) W) →
      ∀ out : A → ByteArray × ByteArray × ByteArray,
        let work : ℝ := (((NTF + Q) + (NTF + NF) + W : ℕ) : ℝ)
        let p := prob (fun r l =>
            AcceptedBatchInWithCap rowCapF keyF l r.1.1 (out r.1.2) ∧
            ∃ d : Digest16, ClaimsFor entryIdxF d (out r.1.2).1 ∧
              ¬ CompiledElabIxonLiteConclusion d)
          (byteExperiment verifyMF (keyedAdversary keyF sysF TF adv)
            fun p => (p.1, pinnedBatchOf (out p.2).2.2)) []
        p ≤ work / 2 ^ 124 ∧
        (work ≤ 2 ^ 60 → p ≤ 1 / (2 : ℝ) ^ 64) ∧
        (work ≤ 2 ^ 80 → p ≤ 1 / (2 : ℝ) ^ 44)

/-- **123-bit Inner Depth-`d` Two-Key PCD Soundness (`InnerPcd123Bound`):**
exact inner PCD conclusion produced by
`CompiledIxVMAggrE2E.compiled_ixvm_driver_{handwritten,fixed_ixvm}_aggr_{dynamicLink,linkedCheckEnv}_bits_123_strict_withCap`,
polymorphic in the aggregator program `progA`, witness relation `AggrRel`, and depth-`d` failure
event `InnerFails`. -/
def InnerPcd123Bound {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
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
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : Digest × Digest → OracleComp ByteAns A) (Q : ℕ),
        (∀ k, (adv k).QueryBound Q) → ∀ (root : (Digest × Digest) × A → ByteNode),
        Class A adv root →
        ∀ W : Bool → ℕ, LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let work : ℝ := (((NS + Q) + R.verifier.queries + max (W true) (W false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          prob (fun r l => r.2 = true ∧ InnerFails ch (root r.1) d l)
            (experiment R.verifier (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
              (sysV.withFixedCommit default) TV) adv) root) [] ≤
            work / 2 ^ 123 + ∑ k : Fin d, κ k Q

/-- **3-Stage Shared-Oracle Transparent Outer × Production Aggregator × Compiled IxVM Conclusion:**
exact 3-stage `threeStageJointExp` probability bound (`124 + 123 → 123 / 122` bits + `∑ κ`) over
ONE shared `ByteAns` random oracle. -/
def ThreeStageTransparentOuterPcdConclusion
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
        (fun _ cp => OuterStmt
          (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
        ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
        Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
        let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
        let Q_in := NTO + Q + (NTO + NO)
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) + (NS * 2 + WO) : ℕ) : ℝ)
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
              out.2 = true ∧
              (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                InnerFails ch (rootI out.1) d l))
            (threeStageJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specO adv outerOut R.verifier rootI) []
          p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **3-Stage Shared-Oracle Hiding / ZK (`--stark-zk`) Outer × Production Aggregator × Compiled IxVM
Conclusion:** exact 3-stage `threeStageJointExp` probability bound (`123.7 + 123 → 123 / 122` bits
+ `∑ κ`) over ONE shared `ByteAns` random oracle. -/
def ThreeStageZkOuterPcdConclusion
    (Pf : Profile) (keyO : ZkKey) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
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
        (fun _ cp => OuterStmt
          (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCap kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
      ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        ∀ (outerOut : (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) × ((Digest × A) × Bool) → ByteNode),
        Class ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
        let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
        let Q_in := NTO + Q + (NTO + NO)
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          (NTO + NO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workO : ℝ := (((NTO + (NS + Q)) + (NTO + NO) : ℕ) : ℝ)
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
              out.2 = true ∧
              (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
                InnerFails ch (rootI out.1) d l))
            (threeStageJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specO adv outerOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Transparent Frontend → `IxonLite` → Compiled IxVM → Aggregation → Outer
STARK Conclusion:** exact 4-stage `frontendOuterJointExp` probability bound
(`124 + 124 + 123 → 123 / 122` bits + `∑ κ`, zero bit loss) over ONE shared `ByteAns` oracle. -/
def FourStageTransparentOuterPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key) (sysF : System Goldilocks Digest)
    (TF : FixedTrace Goldilocks)
    (Pf : Profile) (keyO : Key) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCapV : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (FrontendInnerFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (vO : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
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
        (fun _ cp => OuterStmt
          (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble)
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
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
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
              out.2 = true ∧
              (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                FrontendInnerFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendOuterJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Hiding / ZK (`--stark-zk`) Frontend → `IxonLite` → Compiled IxVM →
Aggregation → Outer STARK Conclusion:** exact 4-stage `frontendOuterJointExp` probability bound
(`124 + 123.7 + 123 → 123 / 121` bits + `∑ κ`) over ONE shared `ByteAns` random oracle. -/
def FourStageZkOuterPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key) (sysF : System Goldilocks Digest)
    (TF : FixedTrace Goldilocks)
    (Pf : Profile) (keyO : ZkKey) (sysO : System Goldilocks Digest) (TO : FixedTrace Goldilocks)
    (OuterStmt : BatchPreamble Goldilocks Digest → Prop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCapV : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (FrontendInnerFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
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
        (fun _ cp => OuterStmt
          (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble)
      ∀ (Class : AdversaryClass ByteAns (Digest × Digest) ByteNode) (κ : ℕ → ℕ → ℝ),
      ChildKnowledgeAfter
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R
        Class (IsVmNode kA kV) (VmChildStatementWithCap rowCapV kA kV sysV TV idxV)
        (AggrRel preparedA argsOf execChildren) κ →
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
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
              out.2 = true ∧
              (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                FrontendInnerFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendOuterJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specO adv outF outerOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in

/-! ### 4 Master Composition Combinators (3-Stage & 4-Stage × Transparent & Hiding/`--stark-zk`) -/

/-- **Master 3-Stage Transparent Composition Combinator:**
composes ANY 124-bit transparent imported outer bound (`OuterTransparent124Bound`) with ANY
123-bit inner two-key PCD bound (`InnerPcd123Bound`) over ONE shared `ByteAns` random oracle. -/
theorem threeStage_transparent_outer_pcd_compose
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hOuter : OuterTransparent124Bound Pf keyO sysO TO OuterStmt)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterStmt
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WO hQ hWO
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb := hOuterBound ((Digest × Digest) × A)
    (jointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
    (NS + Q) (NS * 2 + WO)
    (jointOuterAdv_queryBound hNS_QB hQ)
    (jointOuterAdv_queryCost_v6Single hNS_QB hWO)
    outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            InnerFails ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  obtain ⟨h123, h122⟩ := outer124_add_aggr123_le (wO := workO) (wA := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master 3-Stage Hiding / ZK (`--stark-zk`) Composition Combinator:**
composes ANY 123.7-bit hiding/ZK outer bound (`OuterZk1237Bound`) with ANY 123-bit inner two-key
PCD bound (`InnerPcd123Bound`) over ONE shared `ByteAns` random oracle. -/
theorem threeStage_zk_outer_pcd_compose
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hOuter : OuterZk1237Bound Pf keyO sysO TO OuterStmt)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterStmt
      kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails := by
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q hQ
    outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workO workI
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) rootI :=
    jointInnerAdv_loadBounded specO (aiurProfile kA) (aiurProfile kV) hWI outerOut rootI
  have hInnerQB : ∀ k, (jointInnerAdv specO adv outerOut k).QueryBound Q_in :=
    jointInnerAdv_queryBound specO hQ outerOut
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      ((Digest × A) × Bool) (jointInnerAdv specO adv outerOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hOuterProb := hOuterBound ((Digest × Digest) × A)
    (jointOuterAdv
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) adv)
    (NS + Q) (jointOuterAdv_queryBound hNS_QB hQ) outerOut
  have hUnion :
      prob (fun out l =>
          specO.OuterAccepts out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1 (outerOut (out.1.1, out.1.2.1.2)) ∨
            InnerFails ch (rootI out.1) d l))
        (threeStageJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          specO adv outerOut R.verifier rootI) [] ≤
      workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_threeStageJoint_union_le
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      specO adv outerOut R.verifier rootI (InnerFails ch · d ·)
    exact (hU.trans (add_le_add hOuterProb hInnerProb)).trans_eq (add_assoc _ _ _).symm
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le (Nat.cast_nonneg _)
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master 4-Stage Transparent Composition Combinator:**
composes 124-bit compiled frontend (`Frontend124Bound`), ANY 124-bit transparent outer bound
(`OuterTransparent124Bound`), and ANY 123-bit inner PCD bound (`InnerPcd123Bound`) over ONE shared
`ByteAns` random oracle, lifting `InnerFails` to tree-wide `FrontendComposeFails` at zero bit loss. -/
theorem fourStage_transparent_outer_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key} {sysF : System Goldilocks Digest}
    {TF : FixedTrace Goldilocks}
    {Pf : Profile} {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCapV : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hOuter : OuterTransparent124Bound Pf keyO sysO TO OuterStmt)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCapV AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterStmt kA TA sysA kV TV sysV idxV rowCapV AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFront124⟩ := hFront
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  refine ⟨verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF WO hQ hWF hWO
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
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
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × Digest) × A) × (Bool × Bool))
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
    ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
      (fixedRootQueries GoldilocksExt3.starkModel sysF TF +
        ByteQueries.pinnedBatchQueries sysF.fri.numQueries (aiurProfile keyF).bounds.shards)) * 2 + WO)
    (frontendJointOuterAdv_queryBound hNS_QB hSF_QB _ hvF.queryBound hQ outF)
    (frontendJointOuterAdv_queryCost_v6Single hNS_QB hSF_QB _ hvF.queryBound hWO outF)
    (fun p => outerOut (p.1.1, p.2.1))
  have hUnion :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          specO.OuterAccepts out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) l ∧
          out.2 = true ∧
          (¬ specO.OuterStmt out.1.2.1.1.2 (outerOut (out.1.1, out.1.2.1.2)) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_compose_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
      (fun n₀ l => hFullImp ch n₀ d l)
    calc _ ≤ workF / 2 ^ 124 + workO / 2 ^ 124 +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h122⟩ := front124_outer124_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h122 le_rfl)⟩

/-- **Master 4-Stage Hiding / ZK (`--stark-zk`) Composition Combinator:**
composes 124-bit compiled frontend (`Frontend124Bound`), ANY 123.7-bit hiding/ZK outer bound
(`OuterZk1237Bound`), and ANY 123-bit inner PCD bound (`InnerPcd123Bound`) over ONE shared `ByteAns`
random oracle, lifting `InnerFails` to tree-wide `FrontendComposeFails`. -/
theorem fourStage_zk_outer_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key} {sysF : System Goldilocks Digest}
    {TF : FixedTrace Goldilocks}
    {Pf : Profile} {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    {OuterStmt : BatchPreamble Goldilocks Digest → Prop}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCapV : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hOuter : OuterZk1237Bound Pf keyO sysO TO OuterStmt)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCapV AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterStmt kA TA sysA kV TV sysV idxV rowCapV AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFront124⟩ := hFront
  obtain ⟨vO, hvO, hOuterBound⟩ := hOuter
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  refine ⟨verifyMF, hvF, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro preparedA argsOf execChildren children calls R specO Class κ hK A adv Q WF hQ hWF
    outF outerOut rootI hCl WI hWI d NS NTO NO Q_in W_in workF workO workI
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
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × Digest) × A) × (Bool × Bool))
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
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendOuterJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specO adv outF outerOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have hU := prob_frontendOuterJoint_compose_union_le hΩ rowCapF keyF sysF TF
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      verifyMF specO adv outF outerOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
      (fun n₀ l => hFullImp ch n₀ d l)
    calc _ ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) +
              (workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in) :=
          hU.trans (add_le_add (add_le_add hFrontProb hOuterProb) hInnerProb)
      _ = workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by ring
  obtain ⟨h123, h121⟩ := front124_outer123_7_aggr123_le (wF := workF) (wO := workO) (wI := workI)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  exact ⟨hUnion, hUnion.trans (add_le_add h123 le_rfl), hUnion.trans (add_le_add h121 le_rfl)⟩

/-! ### 6 Thin Outer-Source Adapters (`OuterCompact`, Pinned-VK `OuterZkCompact`, & Constructive `LeanTiling2V1`) -/

private theorem outerMirror_transparent_bits_124
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true) :
    OuterTransparent124Bound Pf keyO sysO TO OuterMirrorLenientHolds := by
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, htb⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  exact ⟨vO, hvO, fun A adv Q W hQ hW output =>
    TightBound.prob_le_of_min_le (htb A adv Q W hQ hW output)
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q W)⟩

private theorem outerMirror_zk_pinnedVk_bits_123_7
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO)
    (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      OuterZk1237Bound Pf keyO sysO TO OuterMirrorLenientHolds := by
  obtain ⟨Pf, pre, hP, hpre, hv, hbits, hckO, hwO, hrwO, hmlO, hkcEnc⟩ :=
    outerZkPinnedVk_facts hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, hbits,
    outerVerify_zk_source_sound_bits_123_7_closed hP hpre LO hret hsysO hckO hwO hrwO hmlO
      hRootO hkcEnc⟩

private theorem outerTiling2Single_narrow_bits_124
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO]) :
    OuterTransparent124Bound Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base) :=
  OuterTransparent124Bound.mono
    (outerVerify_tiling2Single_obs_sound_bits_124 hP hpre LO hdecO hsysO hkO hTO hRootO)
    fun _ h =>
      outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO h

private theorem outerTiling2MixedStrict_narrow_bits_124
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO]) :
    OuterTransparent124Bound Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base) :=
  OuterTransparent124Bound.mono
    (outerVerify_tiling2Mixed_obs_sound_of_outerCompactStrict_bits_124 hP hpre LO hdecO hsysO hkO
      hTO hRootO)
    fun _ h =>
      outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO h

private theorem outerZkTiling2Single_pinnedVk_narrow_bits_123_7
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZk1237Bound Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base) := by
  obtain ⟨Pf, hP, hv, hObs⟩ :=
    outerVerify_zk_tiling2Single_obs_sound_pinnedVk_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, OuterZk1237Bound.mono hObs fun _ h =>
    outerTiling2SingleSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO h⟩

private theorem outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO]) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZk1237Bound Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base) := by
  obtain ⟨Pf, hP, hv, hObs⟩ :=
    outerVerify_zk_tiling2Mixed_obs_sound_pinnedVkStrict_bits_123_7 LO hacc hkO hdecO hsysO hTO hRootO
  exact ⟨Pf, hP, hv, OuterZk1237Bound.mono hObs fun _ h =>
    outerTiling2MixedSourceObsHolds_to_narrow_lenient prepO hmO LO hsrcO hfindO hresO hretO h⟩

/-! ## Section 2: Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) (3-Stage & 4-Stage E2E) -/
section DynamicLink_HandwrittenAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable {accepts : Ix.DynamicLink.TraceRelation}
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
  sem.DynamicLinkValid s →
  accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hDLTrace hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-! ### 3-Stage Outer STARK E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)) -/

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` (`OuterMirrorLenientHolds`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-! ### 4-Stage Frontend → `IxonLite` → Compiled IxVM → Aggregation → Outer STARK E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)) -/
section DynamicLink_HandwrittenAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Transparent `OuterCompact` (`OuterMirrorLenientHolds`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

end DynamicLink_HandwrittenAggr_FourStage

end DynamicLink_HandwrittenAggr

/-! ## Section 3: Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) (3-Stage & 4-Stage E2E) -/
section DynamicLink_FixedIxvmAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable {accepts : Ix.DynamicLink.TraceRelation}
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
  sem.DynamicLinkValid s →
  accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

variable {progA : Aiur.Modules.Program Fp}
variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hDLTrace hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-! ### 3-Stage Outer STARK E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)) -/

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` (`OuterMirrorLenientHolds`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-! ### 4-Stage Frontend → `IxonLite` → Compiled IxVM → Aggregation → Outer STARK E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)) -/
section DynamicLink_FixedIxvmAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Transparent `OuterCompact` (`OuterMirrorLenientHolds`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`), 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

end DynamicLink_FixedIxvmAggr_FourStage

end DynamicLink_FixedIxvmAggr

/-! ## Section 4: Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) (3-Stage & 4-Stage E2E) -/
section LinkedCheckEnv_HandwrittenAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable {ValidLinked : _root_.Address → (_root_.Address → Prop) →
  (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
variable (hWf : WellFounded (fun y x => sem.Dep x y))
variable (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
  (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hWf hStep hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-! ### 3-Stage Outer STARK E2E (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)) -/

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` (`OuterMirrorLenientHolds`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-! ### 4-Stage Frontend → `IxonLite` → Compiled IxVM → Aggregation → Outer STARK E2E (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`)) -/
section LinkedCheckEnv_HandwrittenAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Transparent `OuterCompact` (`OuterMirrorLenientHolds`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun preparedA argsOf execChildren =>
          Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

end LinkedCheckEnv_HandwrittenAggr_FourStage

end LinkedCheckEnv_HandwrittenAggr

/-! ## Section 5: Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) (3-Stage & 4-Stage E2E) -/
section LinkedCheckEnv_FixedIxvmAggr

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable {ValidLinked : _root_.Address → (_root_.Address → Prop) →
  (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
variable (hWf : WellFounded (fun y x => sem.Dep x y))
variable (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
  (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

variable {progA : Aiur.Modules.Program Fp}
variable {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
variable (hdecA : decodeKey vkA = some kA)
variable (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
variable (hsA : kA.toPinnedSystem = some sysA)
variable {rowCap : Nat}
variable {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
variable {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
variable {frontOpts : FrontOptions} {fr : Front}
variable (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
variable {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
variable {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
variable {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
variable (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
  false false false compression fuelErase fuelEraseMin deadFieldErase
  constFold partialEvalTargeted true true false profileRows = .ok l)
variable (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
variable {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
variable (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
variable (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
  ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
    [encVerifyParams transCIds p,
     .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7,
         .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
    .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
variable {bindSlope bindSlack maxDepth : Nat}
variable (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
  l.prepared.environment.source bindSlope bindSlack maxDepth)
variable (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
variable {groupsV : List (String × List String)}
variable {idV : String → Except String Nat}
variable {certV : CompiledCertOf l.prepared.environment.source l.entry idV}
variable {exV : Aiur.Execution.Export Fp} {idxV : Nat}
variable {vkV : ByteArray} {kV : Key} {sysV : System Goldilocks Digest}
variable {pkgBytesV srcBytesV pinnedPkgV pinnedVkV : ByteArray}
variable (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
variable (hbV : buildExportedOf l.prepared.environment.source l.entry groupsV = .ok ⟨idV, certV⟩)
variable (hexV : l.prepared.environment.source.exportExecution [l.entry] = .ok exV)
variable (hkV : formalKeyOfCertOf certV exV idxV = .ok kV)
variable (hsV : kV.toPinnedSystem = some sysV)
variable (hdecV : decodeKey vkV = some kV)
variable (hfixedV : Pinned.noFixedOk kV = false)
variable (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
variable (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
variable (hDepthCap :
  groupedCallDepth rowCap
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
variable (hHfuel :
  checkStaticHfuelParametric false rowCap fuelEraseMin
    certV.compiled.inlined.program.functions.length
    certV.compiled.inlined.maxExpandDepth
    bindSlope bindSlack
    (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (activePtrEqSlack (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
    (effectiveRomDepthBound certV.compiled.system certV.specialized.program.enums
      (activePtrEqSlope (functionsOnly l.firWork) l.lowered.cert l.resolvedSched l.bigNatPlan)
      rowCap)
    0 constFold = true)

include hWf hStep hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel

/-! ### 3-Stage Outer STARK E2E (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)) -/

/-- **3-Stage Shared-Oracle Transparent `OuterCompact` (`OuterMirrorLenientHolds`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ThreeStageTransparentOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_transparent_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-- **3-Stage Shared-Oracle Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Driver-Certified Compiled IxVM (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits):**
composes outer STARK soundness with `CompiledIxVMAggrE2E.compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap` over ONE shared `ByteAns` random oracle. -/
theorem compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      ThreeStageZkOuterPcdConclusion Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinV_facts,
    threeStage_zk_outer_pcd_compose hOuter hInner⟩

/-! ### 4-Stage Frontend → `IxonLite` → Compiled IxVM → Aggregation → Outer STARK E2E (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`)) -/
section LinkedCheckEnv_FixedIxvmAggr_FourStage

variable {rowCapF : Nat} {frontF : Front} {idxF : Nat}
variable (cF : CertifiedFrontendLinkedBelow verifyElabIxonLitePure frontF idxF
  (fun d => (List.ofFn d).map .field))
variable {ptrSlopeF ptrSlackF : Nat}
variable (hbudF : BigPtrEqClockBudgetRelative (functionsOnly cF.P4)
  cF.shape cF.sched cF.linked.bigNatPlan ptrSlopeF ptrSlackF)
variable {groupsF : List (String × List String)}
variable {idF : String → Except String Nat}
variable {certF : CompiledCertOf cF.linked.prepared.environment.source cF.publicEntry idF}
variable {exF : Aiur.Execution.Export Fp} {entryIdxF : Nat}
variable {keyF : Key} {sysF : System Goldilocks Digest}
variable {pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF : ByteArray}
variable (hbF : buildExportedOf cF.linked.prepared.environment.source cF.publicEntry groupsF = .ok ⟨idF, certF⟩)
variable (hexF : cF.linked.prepared.environment.source.exportExecution [cF.publicEntry] = .ok exF)
variable (hkF : formalKeyOfCertOf certF exF entryIdxF = .ok keyF)
variable (hsysF : keyF.toPinnedSystem = some sysF)
variable (hdecF : decodeKey vkBytesF = some keyF)
variable (hkeyF : Pinned.keyOk keyF = true)
variable (hbaseF : Pinned.keyedBaseOk keyF = true)
variable (hplainF : Pinned.keyedPlainOk keyF = true)
variable (hfixedF : Pinned.noFixedOk keyF = false)
variable (hrootF : rootChecksFields16B certF (callableIndexFast (certBytecodeOf certF exF)) entryIdxF = true)
variable (hpinF : checkCompiledIxVMKeyPin certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF = true)
variable (hTF : fixedTraceOk sysF
  (FixedTables.fixedTrace sysF
    (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables) = true)
variable (hDepthCapF :
  groupedCallDepth rowCapF
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth ≤ cF.maxDepth)
variable (hHfuelF :
  checkStaticHfuelParametric false rowCapF cF.minFuel
    certF.compiled.inlined.program.functions.length
    certF.compiled.inlined.maxExpandDepth
    cF.bindSlope cF.bindSlack ptrSlopeF ptrSlackF
    (effectiveRomDepthBound certF.compiled.system certF.specialized.program.enums ptrSlopeF rowCapF)
    0 = true)
variable (hblF : keyF.params.logBlowup = 2) (hqnF : 128 ≤ keyF.params.numQueries)
variable (hqpowF : keyF.params.queryPowBits = 20)

include cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Transparent `OuterCompact` (`OuterMirrorLenientHolds`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO OuterMirrorLenientHolds
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerMirror_transparent_bits_124 hP hpre LO hret hsysO hckO hwO hrootO hkcO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Pinned-VK `--stark-zk` `OuterZkCompact` (`OuterMirrorLenientHolds`, `IXSTARK6` v3) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO.key sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      OuterZkSoundImportedBits (123.7 : ℝ) Pf vkBytesO keyO sysO TO ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO OuterMirrorLenientHolds
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hbits, hOuter⟩ :=
    outerMirror_zk_pinnedVk_bits_123_7 LO hret hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hbits, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {balance rejectInactive : Bool} {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerTiling2Profile balance rejectInactive profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk balance rejectInactive profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2Single_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Transparent `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 122–123 bits, zero bit loss):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfileStrict false profile = some Pf)
    (hpre : outerPreset profile = some pre)
    {vkBytesO : ByteArray} {keyO : Key} {sysO : System Goldilocks Digest}
    {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hdecO : decodeKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hkO : outerTiling2KeyCheckPinnedVk false true profile vkBytesO = true)
    (hTO : KeyChecks.fixedTraceOk sysO TO = true)
    (hRootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageTransparentOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
      Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  have hOuter :=
    outerTiling2MixedStrict_narrow_bits_124 hP hpre LO prepO hmO hsrcO hfindO hresO hretO hdecO hsysO hkO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_transparent_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option C (`SingleCircuit`, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2SingleLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAccepts true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfile true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Single_pinnedVk_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Shared-Oracle Frontend (`verifyElabIxonLitePure`) → `IxonLite` → Compiled IxVM → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Constructive Bridge-Free Pinned-VK `--stark-zk` `LeanTiling2V1` Option B (`MixedCompact` strict unguarded, ZERO `MirrorBridge`) (Shape-18 Mode 1 / Mode 3a Linked `CheckEnv`, 123 / 121 bits):**
unites all four production stages over ONE shared `ByteAns` random oracle. -/
theorem compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {profile : String} {vkBytesO claims proof : ByteArray}
    {keyO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterTiling2MixedLink sysO TO)
    (prepO : Aiur.Modules.Prepared _root_.MultiStark.StarkShrinkNarrow.recursionProgram)
    (hmO : Refine.Outer.NarrowRec.Matches prepO)
    (hsrcO : LO.base.source = prepO.environment.source)
    {selO : Aiur.Modules.Selection _root_.MultiStark.StarkShrinkNarrow.recursionProgram
      prepO.environment.assembly.instances}
    (hfindO : prepO.find? _root_.MultiStark.StarkShrinkNarrow.recursionEntry = some selO)
    (hresO : selO.resolved.name = _root_.MultiStark.StarkShrinkNarrow.recursionEntry)
    (hretO : tiling2RetainedOkB retainedNamesRec LO.base = true)
    (hacc : outerAcceptsStrict true profile vkBytesO claims proof = true)
    (hkO : outerZkKeyCheckPinnedVk profile vkBytesO = true)
    (hdecO : decodeZkKey vkBytesO = some keyO) (hsysO : keyO.toSystem = some sysO)
    (hTO : fixedTraceOkZk sysO TO = true)
    (hRootO : keyO.key.preprocessedCommit = some #[KeygenZk.fixedRootZk sysO TO])
    (s₀ : Digest) :
    ∃ Pf, outerProfileStrict true profile = some Pf ∧
      Pf.verifyCompactZkBytes vkBytesO claims proof = true ∧
      Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
      Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
      Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
      let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
      let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
      IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
      IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
      FourStageZkOuterPcdConclusion rowCapF entryIdxF keyF sysF TF
        Pf keyO sysO TO (OuterTiling2NarrowMirrorLenientHolds LO.base)
        kA TA sysA kV TV sysV idxV rowCap
        (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
          Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
        (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨Pf, hP, hv, hOuter⟩ :=
    outerZkTiling2Mixed_pinnedVkStrict_narrow_bits_123_7 LO prepO hmO hsrcO hfindO hresO hretO hacc hkO hdecO hsysO hTO hRootO
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨Pf, hP, hv, hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_zk_outer_pcd_compose hΩ hFront hOuter hInner (fun _ _ _ _ => Or.inl)⟩

end LinkedCheckEnv_FixedIxvmAggr_FourStage

end LinkedCheckEnv_FixedIxvmAggr

/-! ## Section 6: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.not_frontendComposeFails_of_not_front_and_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_frontendComposeFails_of_not_front_and_inner

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.not_frontendPcdDynamicLinkVSetFails_of_not_front_and_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_frontendPcdDynamicLinkVSetFails_of_not_front_and_inner

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.not_frontendPcdLinkedCheckEnvVSetFails_of_not_front_and_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms not_frontendPcdLinkedCheckEnvVSetFails_of_not_front_and_inner

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.prob_frontendOuterJoint_compose_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendOuterJoint_compose_union_le

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.OuterTransparent124Bound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterTransparent124Bound.mono

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.OuterZk1237Bound.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms OuterZk1237Bound.mono

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.threeStage_transparent_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeStage_transparent_outer_pcd_compose

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.threeStage_zk_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms threeStage_zk_outer_pcd_compose

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.fourStage_transparent_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_transparent_outer_pcd_compose

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.fourStage_zk_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_zk_outer_pcd_compose

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_compact_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_outer_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.CompiledIxVMDlcOuterE2E.compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap


end AxiomFences

end Refine.EndToEnd.CompiledIxVMDlcOuterE2E
