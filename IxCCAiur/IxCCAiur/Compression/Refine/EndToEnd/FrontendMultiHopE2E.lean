import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.FrontendOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcOuterE2E

/-!
# Full 4-Stage Constructive, Bridge-Free `Frontend → IxonLite → Compiled IxVM → Aggregation → Multi-Hop (k-Hop, 4-Hop, & 8-Hop MAX_AIUR_HOPS = 8) LeanTiling2V1 Outer STARK → VSet.{u}` E2E Soundness (`Refine.EndToEnd.FrontendMultiHopE2E`)

Composes the complete 4-stage proof stack over **ONE shared lazily sampled `ByteAns` random oracle**
(`frontendMultiHopJointExp`) with **ZERO `OuterTiling2SingleMirrorBridge` or
`OuterTiling2MixedMirrorBridge` hypotheses anywhere**, uniting:
1. 124-bit compiled frontend (`verifyElabIxonLitePure`, `CompiledEndToEnd`),
2. Arbitrary `(m + 1)`-hop, concrete `4`-hop (`compactFourHops = 4`), and concrete `8`-hop
   (`maxAiurHops = 8`, matching `MAX_AIUR_HOPS = 8` in `crates/stark-shrinker/src/aiur_shrinker.rs`)
   constructive bridge-free `LeanTiling2V1` (`MultiStark.StarkShrinkNarrow.recursionProgram`) outer
   chains across **transparent** (124-bit Options B & C → 122-bit max / 123-bit sum, **zero bit
   loss**!), **pinned-VK `--stark-zk`** (123.7-bit Options B & C → 123-bit sum / 121-bit max, **zero
   `WO` transcript-load hypothesis**!), AND **heterogeneous mixed** chains (e.g., transparent
   intermediate hops + pinned-VK `--stark-zk` final hop!),
3. 123-bit production recursive aggregation — BOTH `handwritten_aggr` (`MultiStark.aggregateProgram`)
   AND `fixed_ixvm_aggr` (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), and
4. Driver-certified compiled `IxVM` leaves (`strictOk = true`, parametric `rowCap ≤ 2^39`) across ALL
   FOUR production root shapes in concrete `VSet.{u}`:
   - `sharded_topoOrdered` (`FrontendPcdShardedTopoFails`, `hCoh`-free `TopoShardOrdered` sharded
     `PartitionGlue`/`CompiledLeaf`),
   - Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`),
   - Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`,
     `FrontendPcdDynamicLinkVSetFails`),
   - Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`).

## Module Structure
1. **Section 1 — 4-Stage Shared-Oracle `(m + 1)`-Hop Joint Experiment, Marginal Reductions & Generic
   Union Bound:**
   - `frontendMultiHopFrontAdv`, `frontendMultiHopOuterAdv`, `frontendMultiHopInnerAdv` (with
     query-bound, `v6Batch`, `v6Single`, and `twoKeyLoad` cost lemmas);
   - `frontendMultiHopJointExp`, `frontendMultiHopJointExp_eq_innerExperiment`,
     `prob_frontendMultiHopJoint_frontend_le`, `prob_frontendMultiHopJoint_hop_le`,
     `prob_frontendMultiHopJoint_inner_le`, and `prob_frontendMultiHopJoint_compose_union_le`.
2. **Section 2 — Inner-Agnostic 4-Stage Multi-Hop Conclusions & 3 Master Combinators:**
   - `FourStageMultiHopTransparentPcdConclusion`, `FourStageMultiHopHeterogeneousPcdConclusion`,
     `FourStageMultiHopZkPcdConclusion`;
   - `fourStage_multihop_transparent_pcd_compose` (`124 + 124 + 123 → 123 / 122`, zero bit loss),
     `fourStage_multihop_heterogeneous_pcd_compose` (`124 + 123.7 + 123 → 123 / 121`), and
     `fourStage_multihop_zk_pcd_compose` (`124 + 123.7 + 123 → 123 / 121`, zero `WO` hypothesis).
3. **Section 3 — `ShardedTopoOrdered` (`FrontendPcdShardedTopoFails`) 4-Stage Multi-Hop Capstones**
   (`{handwritten_aggr, fixed_ixvm_aggr} × {multihop, 4hop, 8hop} × {transparent, zk_pinnedVk, heterogeneous}`: 18 headlines).
4. **Section 4 — Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) 4-Stage Multi-Hop Capstones**
   (18 headlines).
5. **Section 5 — Shape-17 `DynamicLink` (DLCs, `FrontendPcdDynamicLinkVSetFails`) 4-Stage Multi-Hop Capstones**
   (18 headlines).
6. **Section 6 — Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) 4-Stage Multi-Hop Capstones**
   (18 headlines).
7. **Section 7 — Mechanical `#guard_msgs (whitespace := lax) in #print axioms` Audit Fences:**
   strictly `[propext, Classical.choice, Quot.sound]`, zero `sorry`, zero `admit`, zero `axiom`,
   zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.FrontendMultiHopE2E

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
   compiled_frontend_elab_ixon_lite_certified_bits_124_withCap)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.FrontendOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E

universe u

/-! ## Section 1: 4-Stage Shared-Oracle `(m + 1)`-Hop Joint Experiment, Marginal Reductions & Generic Union Bound -/

section FourStageMultiHopJoint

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

private theorem fin_insertNth_vkBytes {m : ℕ} {AttO : Fin (m + 1) → Type}
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (j : Fin (m + 1)) (kj : Digest) (ksRest : Fin m → Digest) :
    (fun r => (specs r).vkBytesO (Fin.insertNth (α := fun _ => Digest) j kj ksRest r)) =
      Fin.insertNth (α := fun _ => ByteArray) j ((specs j).vkBytesO kj)
        (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)) := by
  funext r
  refine Fin.succAboveCases j ?_ ?_ r
  · simp [Fin.insertNth_apply_same]
  · intro i; simp [Fin.insertNth_apply_succAbove]

/-- Reduction adversary passed into the 124-bit compiled frontend (`verifyElabIxonLitePure`)
keyed experiment in a `k`-hop 4-stage joint run. -/
def frontendMultiHopFrontAdv {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A) :
    ByteArray → OracleComp ByteAns (KAV × ((Fin k → Digest) × A)) := fun vkF =>
  setupAV.bind fun kAV =>
    (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
      (adv ((kAV, vkF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
        .pure (kAV, (ks, a))

theorem frontendMultiHopFrontAdv_queryBound {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q) (vkF : ByteArray) :
    (frontendMultiHopFrontAdv setupAV specs adv vkF).QueryBound
      (NSAV + (∑ i : Fin k, (specs i).queryBoundSetupO) + Q) := by
  unfold frontendMultiHopFrontAdv
  have hS : (runFinComp (fun i => (specs i).setupO)).QueryBound
      (∑ i : Fin k, (specs i).queryBoundSetupO) :=
    runFinComp_queryBound (fun i => (specs i).setupO_queryBound)
  refine (hSAV.bind fun kAV =>
    hS.bind fun ks =>
      (hQ ((kAV, vkF), fun i => (specs i).vkBytesO (ks i))).bind fun _ =>
        queryBound_pure _ 0).mono (by omega)

theorem frontendMultiHopFrontAdv_queryCost_v6Batch {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i)) (B : ℕ)
    {adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A} {WF : ℕ}
    (hWF : ∀ p, (adv p).QueryCost (transcriptLoad .v6Batch B) WF) (vkF : ByteArray) :
    (frontendMultiHopFrontAdv setupAV specs adv vkF).QueryCost (transcriptLoad .v6Batch B)
      ((NSAV + ∑ i : Fin k, (specs i).queryBoundSetupO) * B + WF) := by
  unfold frontendMultiHopFrontAdv
  have h1 := hSAV.queryCost (fun x => transcriptLoad_le .v6Batch B x)
  have h2 := (runFinComp_queryBound (fun i => (specs i).setupO_queryBound)).queryCost
    (fun x => transcriptLoad_le .v6Batch B x)
  refine (h1.bind fun kAV =>
    h2.bind fun ks =>
      (hWF ((kAV, vkF), fun i => (specs i).vkBytesO (ks i))).bind fun _ =>
        queryCost_pure _ 0).mono ?_
  have hmul :
      (NSAV + ∑ i : Fin k, (specs i).queryBoundSetupO) * B =
        NSAV * B + (∑ i : Fin k, (specs i).queryBoundSetupO) * B :=
    Nat.add_mul _ _ _
  omega

/-- Per-hop reduction adversary (`frontendMultiHopOuterAdv j`) passed into outer hop `j`'s
keyed experiment in an `(m + 1)`-hop 4-stage joint run. -/
def frontendMultiHopOuterAdv {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) :
    ByteArray → OracleComp ByteAns ((KAV × Digest) × (A × Bool)) := fun vkj =>
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
        (adv ((kAV, vkBytesF rF),
          Fin.insertNth (α := fun _ => ByteArray) j vkj
            (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)))).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            .pure ((kAV, rF), (a, okF))

theorem frontendMultiHopOuterAdv_queryBound {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkj : ByteArray) :
    (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF vkj).QueryBound
      (NSAV + NTF + (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) + Q + NDF) := by
  unfold frontendMultiHopOuterAdv
  have hRest : (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).QueryBound
      (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) :=
    runFinComp_queryBound (fun i => (specs (j.succAbove i)).setupO_queryBound)
  refine (hSAV.bind fun kAV =>
    hSF.bind fun rF =>
      hRest.bind fun ksRest =>
        (hQ ((kAV, vkBytesF rF),
          Fin.insertNth (α := fun _ => ByteArray) j vkj
            (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)))).bind fun a =>
          (hVF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
            queryBound_pure _ 0).mono (by omega)

theorem frontendMultiHopOuterAdv_queryCost_v6Single {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkj : ByteArray) :
    (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF vkj).QueryCost
      (transcriptLoad .v6Single 2)
      ((NSAV + NTF + (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) + NDF) * 2 + WO) := by
  unfold frontendMultiHopOuterAdv
  have h1 := hSAV.queryCost (fun x => transcriptLoad_le .v6Single 2 x)
  have h2 := hSF.queryCost (fun x => transcriptLoad_le .v6Single 2 x)
  have h3 := (runFinComp_queryBound (fun i : Fin m => (specs (j.succAbove i)).setupO_queryBound)).queryCost
    (fun x => transcriptLoad_le .v6Single 2 x)
  have h4 := fun x => (hVF x).queryCost (fun y => transcriptLoad_le .v6Single 2 y)
  refine (h1.bind fun kAV =>
    h2.bind fun rF =>
      h3.bind fun ksRest =>
        (hWO ((kAV, vkBytesF rF),
          Fin.insertNth (α := fun _ => ByteArray) j vkj
            (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)))).bind fun a =>
          (h4 (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
            queryCost_pure _ 0).mono (by omega)

theorem frontendMultiHopOuterAdv_queryCost_narrowOuterHopLoad {m : ℕ} {KAV A : Type}
    {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    {setupAV : OracleComp ByteAns KAV} {NSAV : ℕ} (hSAV : setupAV.QueryBound NSAV)
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A} {WO : ℕ}
    (hWO : ∀ p, (adv p).QueryCost narrowOuterHopLoad WO)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray) (vkj : ByteArray) :
    (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF vkj).QueryCost
      narrowOuterHopLoad
      ((NSAV + NTF + (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) + NDF) * 2 + WO) := by
  unfold frontendMultiHopOuterAdv
  have h1 := hSAV.queryCost narrowOuterHopLoad_le
  have h2 := hSF.queryCost narrowOuterHopLoad_le
  have h3 := (runFinComp_queryBound (fun i : Fin m => (specs (j.succAbove i)).setupO_queryBound)).queryCost
    narrowOuterHopLoad_le
  have h4 := fun x => (hVF x).queryCost narrowOuterHopLoad_le
  refine (h1.bind fun kAV =>
    h2.bind fun rF =>
      h3.bind fun ksRest =>
        (hWO ((kAV, vkBytesF rF),
          Fin.insertNth (α := fun _ => ByteArray) j vkj
            (fun i => (specs (j.succAbove i)).vkBytesO (ksRest i)))).bind fun a =>
          (h4 (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
            queryCost_pure _ 0).mono (by omega)

/-- Reduction adversary passed into the inner two-key PCD experiment in a `k`-hop 4-stage run. -/
def frontendMultiHopInnerAdv {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) :
    KAV → OracleComp ByteAns (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) :=
  fun kAV =>
    setupF.bind fun rF =>
      (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
        (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            (runFinComp (fun i =>
                (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind
              fun oks => .pure (((rF, ks), a), (okF, oks))

theorem frontendMultiHopInnerAdv_queryBound {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    {adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A} {Q : ℕ}
    (hQ : ∀ p, (adv p).QueryBound Q)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) (kAV : KAV) :
    (frontendMultiHopInnerAdv setupF vkBytesF verifyMF specs adv outF hopOut kAV).QueryBound
      (NTF + (∑ i : Fin k, (specs i).queryBoundSetupO) + Q + NDF +
        (∑ i : Fin k, (specs i).queryBoundVerifyO)) := by
  unfold frontendMultiHopInnerAdv
  have hS : (runFinComp (fun i => (specs i).setupO)).QueryBound
      (∑ i : Fin k, (specs i).queryBoundSetupO) :=
    runFinComp_queryBound (fun i => (specs i).setupO_queryBound)
  have hV : ∀ (ks : Fin k → Digest) (a : A),
      (runFinComp (fun i =>
        (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).QueryBound
        (∑ i : Fin k, (specs i).queryBoundVerifyO) :=
    fun ks a => runFinComp_queryBound (fun i => (specs i).verifyO_queryBound _)
  refine (hSF.bind fun rF =>
    hS.bind fun ks =>
      (hQ ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
        (hVF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          (hV ks a).bind fun _ =>
            queryBound_pure _ 0).mono (by omega)

theorem frontendMultiHopInnerAdv_loadBounded {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    {setupF : OracleComp ByteAns Digest} {NTF : ℕ} (hSF : setupF.QueryBound NTF)
    (vkBytesF : Digest → ByteArray)
    {verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool} {NDF : ℕ}
    (hVF : ∀ x, (verifyMF x).QueryBound NDF)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (PA PV : Profile)
    {adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A} {WI : Bool → ℕ}
    (hWI : ∀ b p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b))
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (rootI : KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) → ByteNode) :
    LoadBounded (twoKeyLoad PA PV)
      (fun b =>
        (NTF + (∑ i : Fin k, (specs i).queryBoundSetupO) + NDF +
          (∑ i : Fin k, (specs i).queryBoundVerifyO)) *
          ((bif b then PA else PV).bounds.shards + 1) + WI b)
      (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool)))
      (frontendMultiHopInnerAdv setupF vkBytesF verifyMF specs adv outF hopOut) rootI := by
  intro b kAV
  unfold frontendMultiHopInnerAdv
  let B := (bif b then PA else PV).bounds.shards + 1
  have hwt : ∀ x, twoKeyLoad PA PV b x ≤ B := fun x => transcriptLoad_le .v6Batch _ x
  have h1 := hSF.queryCost hwt
  have h2 := (runFinComp_queryBound (fun i => (specs i).setupO_queryBound)).queryCost hwt
  have h3 := fun x => (hVF x).queryCost hwt
  have h4 : ∀ (ks : Fin k → Digest) (a : A),
      (runFinComp (fun i =>
        (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).QueryCost
        (twoKeyLoad PA PV b) ((∑ i : Fin k, (specs i).queryBoundVerifyO) * B) :=
    fun ks a => (runFinComp_queryBound (fun i => (specs i).verifyO_queryBound _)).queryCost hwt
  refine (h1.bind fun rF =>
    h2.bind fun ks =>
      (hWI b ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
        (h3 (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun _ =>
          (h4 ks a).bind fun _ =>
            queryCost_pure _ 0).mono ?_
  have hmul :
      (NTF + (∑ i : Fin k, (specs i).queryBoundSetupO) + NDF +
        (∑ i : Fin k, (specs i).queryBoundVerifyO)) * B =
      NTF * B + (∑ i : Fin k, (specs i).queryBoundSetupO) * B +
        NDF * B + (∑ i : Fin k, (specs i).queryBoundVerifyO) * B := by
    simp only [Nat.add_mul]
  dsimp only
  dsimp only [B] at hmul ⊢
  omega

/-- **Shared-oracle 4-stage `k`-hop joint experiment:** samples inner `(kA, kV)` setup `setupAV`,
frontend `verifyElabIxonLitePure` setup `setupF`, and all `k` outer hop setups `specs i`; runs ONE
stateful byte-ROM adversary `adv` against all `k + 3` pinned verifying keys; and executes the
frontend verifier `verifyMF`, all `k` outer hop verifiers `(specs i).verifyO`, and the inner two-key
PCD verifier `V_I.verifyM` against ONE common lazily sampled `ByteAns` random oracle. -/
def frontendMultiHopJointExp {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) → Node) :
    OracleComp ByteAns
      ((KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool)))) × Bool) :=
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
        (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            (runFinComp (fun i =>
                (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind
              fun oks =>
                (V_I.verifyM (rootI (kAV, (((rF, ks), a), (okF, oks))))).bind fun okI =>
                  .pure ((kAV, (((rF, ks), a), (okF, oks))), okI)

theorem frontendMultiHopJointExp_eq_innerExperiment {k : ℕ} {KAV A Node : Type}
    {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) → Node) :
    frontendMultiHopJointExp setupAV setupF vkBytesF verifyMF specs adv outF hopOut V_I rootI =
      Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV
          (frontendMultiHopInnerAdv setupF vkBytesF verifyMF specs adv outF hopOut))
        rootI := by
  unfold frontendMultiHopJointExp Ix.Cert.Aggr.Recursion.experiment afterSetup
    frontendMultiHopInnerAdv
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind]

/-- **Frontend marginal reduction (`prob_frontendMultiHopJoint_frontend_le`):** drops `V_I.verifyM`
and all `k` outer hop verifiers via `acceptedBatchInWithCap_prefix_anti`, commutes `keygenRoot`
past `setupAV` via `prob_bind_comm`, yielding the exact 124-bit frontend `byteExperiment` against
`frontendMultiHopFrontAdv`. -/
theorem prob_frontendMultiHopJoint_frontend_le {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) → Node)
    (BadF : ByteArray × ByteArray × ByteArray → Prop) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        BadF (outF (out.1.1, out.1.2.1.2)))
      (frontendMultiHopJointExp setupAV (keygenRoot sysF TF)
        (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        BadF (outF (r.1.2.1, r.1.2.2.2)))
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendMultiHopFrontAdv setupAV specs adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] := by
  let preF : OracleComp ByteAns ((Digest × (KAV × ((Fin k → Digest) × A))) × Bool) :=
    setupAV.bind fun kAV =>
      (keygenRoot sysF TF).bind fun rF =>
        (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
          (adv ((kAV, encodeKey (keyWith keyF rF)), fun i => (specs i).vkBytesO (ks i))).bind
            fun a =>
              (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                .pure ((rF, (kAV, (ks, a))), okF)
  have hSplit :
      frontendMultiHopJointExp setupAV (keygenRoot sysF TF)
        (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI =
      preF.bind fun q =>
        (runFinComp (fun i =>
            (specs i).verifyO
              ((specs i).attemptO (q.1.2.2.1 i) (hopOut i (q.1.2.1, q.1.2.2.2))))).bind fun oks =>
          (V_I.verifyM
              (rootI (q.1.2.1, (((q.1.1, q.1.2.2.1), q.1.2.2.2), (q.2, oks))))).bind fun okI =>
            .pure ((q.1.2.1, (((q.1.1, q.1.2.2.1), q.1.2.2.2), (q.2, oks))), okI) := by
    unfold frontendMultiHopJointExp
    simp only [preF, OracleComp.bind_assoc, OracleComp.pure_bind]
  rw [hSplit]
  let EF : ((Digest × (KAV × ((Fin k → Digest) × A))) × Bool) → Log ByteAns → Prop := fun r l =>
    AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
    BadF (outF (r.1.2.1, r.1.2.2.2))
  have hDrop :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          BadF (outF (out.1.1, out.1.2.1.2)))
        (preF.bind fun q =>
          (runFinComp (fun i =>
              (specs i).verifyO
                ((specs i).attemptO (q.1.2.2.1 i) (hopOut i (q.1.2.1, q.1.2.2.2))))).bind fun oks =>
            (V_I.verifyM
                (rootI (q.1.2.1, (((q.1.1, q.1.2.2.1), q.1.2.2.2), (q.2, oks))))).bind fun okI =>
              .pure ((q.1.2.1, (((q.1.1, q.1.2.2.1), q.1.2.2.2), (q.2, oks))), okI)) [] ≤
      prob EF preF [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hTail ⟨hAcc, hBad⟩ => ?_
    obtain ⟨oks, l₁, hV1, hTail2⟩ := outcome_bind.mp hTail
    obtain ⟨okI, l₂, hV2, hP⟩ := outcome_bind.mp hTail2
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨acceptedBatchInWithCap_prefix_anti (hV1.prefix.trans hV2.prefix) hAcc, hBad⟩
  refine hDrop.trans_eq ?_
  have hInv : DLookupInvariant EF := fun r l₁ l₂ hl =>
    and_congr (acceptedBatchInWithCap_dlookup rowCapF keyF r.1.1 (outF (r.1.2.1, r.1.2.2.2)) () l₁ l₂ hl)
      Iff.rfl
  dsimp only [preF]
  rw [prob_bind_comm hInv setupAV (keygenRoot sysF TF)]
  congr 1
  unfold byteExperiment keyedAdversary frontendMultiHopFrontAdv
  simp only [OracleComp.bind_assoc, OracleComp.pure_bind]

private def frontendMultiHopMidStage {k : ℕ} {KAV A : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray) :
    OracleComp ByteAns (KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool)))) :=
  setupAV.bind fun kAV =>
    setupF.bind fun rF =>
      (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
        (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            (runFinComp (fun i =>
                (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))).bind
              fun oks => .pure (kAV, (((rF, ks), a), (okF, oks)))

/-- **Per-hop outer marginal reduction (`prob_frontendMultiHopJoint_hop_le`):**
for any hop `j : Fin (m + 1)`, drops `V_I.verifyM`, commutes verifier `j` to the front of the
`m + 1` outer verifiers via `expect_runFinComp_extract` and drops the other `m` verifiers, commutes
setup `j` past the other `m` outer setups, past `setupF`, and past `setupAV`, yielding the exact
single-hop `byteExperiment` of `specs j` against `frontendMultiHopOuterAdv j`! -/
theorem prob_frontendMultiHopJoint_hop_le {m : ℕ} {KAV A Node : Type}
    {AttO : Fin (m + 1) → Type}
    (j : Fin (m + 1))
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → Node) :
    prob (fun out l =>
        (specs j).OuterAccepts (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
        ¬ (specs j).OuterStmt (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)))
      (frontendMultiHopJointExp setupAV setupF vkBytesF verifyMF specs adv outF hopOut V_I rootI) [] ≤
    prob (fun out l =>
        (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
        ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
      (byteExperiment (specs j).verifyO
        ((specs j).setupO.bind fun kj =>
          (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF
              ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
        (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] := by
  -- 1. Drop `V_I.verifyM`
  have hSplit :
      frontendMultiHopJointExp setupAV setupF vkBytesF verifyMF specs adv outF hopOut V_I rootI =
        (frontendMultiHopMidStage setupAV setupF vkBytesF verifyMF specs adv outF hopOut).bind
          fun q => (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI) := by
    unfold frontendMultiHopJointExp frontendMultiHopMidStage
    simp only [OracleComp.bind_assoc, OracleComp.pure_bind]
  rw [hSplit]
  let E_mid : (KAV × (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))) →
      Log ByteAns → Prop := fun q l =>
    (specs j).OuterAccepts (q.2.1.1.2 j) (hopOut j (q.1, q.2.1.2)) l ∧
    ¬ (specs j).OuterStmt (q.2.1.1.2 j) (hopOut j (q.1, q.2.1.2))
  have hDropI :
      prob (fun out l =>
          (specs j).OuterAccepts (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
          ¬ (specs j).OuterStmt (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)))
        ((frontendMultiHopMidStage setupAV setupF vkBytesF verifyMF specs adv outF hopOut).bind
          fun q => (V_I.verifyM (rootI q)).bind fun okI => .pure (q, okI)) [] ≤
      prob E_mid
        (frontendMultiHopMidStage setupAV setupF vkBytesF verifyMF specs adv outF hopOut) [] := by
    refine prob_bind_le_prob fun q l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨okI, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨(specs j).outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDropI.trans ?_
  -- 2. Commute verifier `j` to front of `runFinComp verifyO`, then drop the other `m` verifiers
  have hInvMid : DLookupInvariant E_mid := fun q l₁ l₂ hl =>
    and_congr ((specs j).outerAccepts_dlookup (q.2.1.1.2 j) (hopOut j (q.1, q.2.1.2)) () l₁ l₂ hl)
      Iff.rfl
  let midJ : OracleComp ByteAns (((KAV × Digest) × ((Fin (m + 1) → Digest) × (A × Bool))) × Bool) :=
    setupAV.bind fun kAV =>
      setupF.bind fun rF =>
        (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
          (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
            (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
              ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                .pure (((kAV, rF), (ks, (a, okF))), okj)
  have hCommV :
      prob E_mid
        (frontendMultiHopMidStage setupAV setupF vkBytesF verifyMF specs adv outF hopOut) [] =
      prob E_mid
        (setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
              (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
                (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                  ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                    (runFinComp (fun i : Fin m =>
                      (specs (j.succAbove i)).verifyO
                        ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                          (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                      .pure (kAV, (((rF, ks), a),
                        (okF, Fin.insertNth (α := fun _ => Bool) j okj oksRest)))) [] := by
    unfold frontendMultiHopMidStage
    rw [prob, expect_bind, prob, expect_bind]
    refine expect_congr_of_outcome fun kAV l₁ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun rF l₂ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun ks l₃ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun a l₄ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun okF l₅ _ => ?_
    exact expect_runFinComp_extract
      (fun i => (specs i).verifyO ((specs i).attemptO (ks i) (hopOut i (kAV, a))))
      j (fun oks => .pure (kAV, (((rF, ks), a), (okF, oks))))
      (expectLookupInvariant_of_dlookupInvariant hInvMid) l₅
  rw [hCommV]
  let E_j : (((KAV × Digest) × ((Fin (m + 1) → Digest) × (A × Bool))) × Bool) → Log ByteAns → Prop :=
    fun r l =>
      (specs j).OuterAccepts (r.1.2.1 j) (hopOut j (r.1.1.1, r.1.2.2.1)) l ∧
      ¬ (specs j).OuterStmt (r.1.2.1 j) (hopOut j (r.1.1.1, r.1.2.2.1))
  have hDropOtherV :
      prob E_mid
        (setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
              (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
                (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                  ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                    (runFinComp (fun i : Fin m =>
                      (specs (j.succAbove i)).verifyO
                        ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                          (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                      .pure (kAV, (((rF, ks), a),
                        (okF, Fin.insertNth (α := fun _ => Bool) j okj oksRest)))) [] ≤
      prob E_j midJ [] := by
    have hFac :
        (setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (runFinComp (fun i => (specs i).setupO)).bind fun ks =>
              (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
                (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                  ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
                    (runFinComp (fun i : Fin m =>
                      (specs (j.succAbove i)).verifyO
                        ((specs (j.succAbove i)).attemptO (ks (j.succAbove i))
                          (hopOut (j.succAbove i) (kAV, a))))).bind fun oksRest =>
                      .pure (kAV, (((rF, ks), a),
                        (okF, Fin.insertNth (α := fun _ => Bool) j okj oksRest)))) =
        midJ.bind fun r =>
          (runFinComp (fun i : Fin m =>
            (specs (j.succAbove i)).verifyO
              ((specs (j.succAbove i)).attemptO (r.1.2.1 (j.succAbove i))
                (hopOut (j.succAbove i) (r.1.1.1, r.1.2.2.1))))).bind fun oksRest =>
            .pure (r.1.1.1, (((r.1.1.2, r.1.2.1), r.1.2.2.1),
              (r.1.2.2.2, Fin.insertNth (α := fun _ => Bool) j r.2 oksRest))) := by
      simp only [midJ, OracleComp.bind_assoc, OracleComp.pure_bind]
    rw [hFac]
    refine prob_bind_le_prob fun r l' out l'' _ hV ⟨hAcc, hNot⟩ => ?_
    obtain ⟨oksRest, l₁, hV', hP⟩ := outcome_bind.mp hV
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hP
    exact ⟨(specs j).outerAccepts_prefix_anti hV'.prefix hAcc, hNot⟩
  refine hDropOtherV.trans_eq ?_
  -- 3. Commute setup `j` past other `m` outer setups, past `setupF`, and past `setupAV`, then repack!
  have hInvJ : DLookupInvariant E_j := fun r l₁ l₂ hl =>
    and_congr ((specs j).outerAccepts_dlookup (r.1.2.1 j) (hopOut j (r.1.1.1, r.1.2.2.1)) () l₁ l₂ hl)
      Iff.rfl
  have hCommS :
      prob E_j midJ [] =
      prob E_j
        (setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (specs j).setupO.bind fun kj =>
              (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
                (adv ((kAV, vkBytesF rF),
                  fun r => (specs r).vkBytesO
                    (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                  (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                    ((specs j).verifyO
                      ((specs j).attemptO
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest j)
                        (hopOut j (kAV, a)))).bind fun okj =>
                      .pure (((kAV, rF),
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest, (a, okF))), okj)) [] := by
    dsimp only [midJ]
    rw [prob, expect_bind, prob, expect_bind]
    refine expect_congr_of_outcome fun kAV l₁ _ => ?_
    rw [expect_bind, expect_bind]
    refine expect_congr_of_outcome fun rF l₂ _ => ?_
    exact expect_runFinComp_extract (fun i => (specs i).setupO) j
      (fun ks =>
        (adv ((kAV, vkBytesF rF), fun i => (specs i).vkBytesO (ks i))).bind fun a =>
          (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
            ((specs j).verifyO ((specs j).attemptO (ks j) (hopOut j (kAV, a)))).bind fun okj =>
              .pure (((kAV, rF), (ks, (a, okF))), okj))
      (expectLookupInvariant_of_dlookupInvariant hInvJ) l₂
  rw [hCommS]
  have hCommF :
      prob E_j
        (setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (specs j).setupO.bind fun kj =>
              (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
                (adv ((kAV, vkBytesF rF),
                  fun r => (specs r).vkBytesO
                    (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                  (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                    ((specs j).verifyO
                      ((specs j).attemptO
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest j)
                        (hopOut j (kAV, a)))).bind fun okj =>
                      .pure (((kAV, rF),
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest, (a, okF))), okj)) [] =
      prob E_j
        (setupAV.bind fun kAV =>
          (specs j).setupO.bind fun kj =>
            setupF.bind fun rF =>
              (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
                (adv ((kAV, vkBytesF rF),
                  fun r => (specs r).vkBytesO
                    (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                  (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                    ((specs j).verifyO
                      ((specs j).attemptO
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest j)
                        (hopOut j (kAV, a)))).bind fun okj =>
                      .pure (((kAV, rF),
                        (Fin.insertNth (α := fun _ => Digest) j kj ksRest, (a, okF))), okj)) [] := by
    rw [prob, expect_bind, prob, expect_bind]
    refine expect_congr_of_outcome fun kAV l₁ _ => ?_
    exact expect_bind_comm (expectLookupInvariant_of_dlookupInvariant hInvJ) setupF (specs j).setupO
      (fun rF kj =>
        (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
          (adv ((kAV, vkBytesF rF),
            fun r => (specs r).vkBytesO
              (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
            (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
              ((specs j).verifyO
                ((specs j).attemptO
                  (Fin.insertNth (α := fun _ => Digest) j kj ksRest j)
                  (hopOut j (kAV, a)))).bind fun okj =>
                .pure (((kAV, rF),
                  (Fin.insertNth (α := fun _ => Digest) j kj ksRest, (a, okF))), okj)) l₁
  rw [hCommF, prob_bind_comm hInvJ setupAV (specs j).setupO]
  have hExp :
      byteExperiment (specs j).verifyO
        ((specs j).setupO.bind fun kj =>
          (frontendMultiHopOuterAdv j setupAV setupF vkBytesF verifyMF specs adv outF
              ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
        (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1))) =
      ((specs j).setupO.bind fun kj =>
        setupAV.bind fun kAV =>
          setupF.bind fun rF =>
            (runFinComp (fun i : Fin m => (specs (j.succAbove i)).setupO)).bind fun ksRest =>
              (adv ((kAV, vkBytesF rF),
                fun r => (specs r).vkBytesO
                  (Fin.insertNth (α := fun _ => Digest) j kj ksRest r))).bind fun a =>
                (verifyMF (rF, pinnedBatchOf (outF (kAV, a)).2.2)).bind fun okF =>
                  ((specs j).verifyO
                    ((specs j).attemptO
                      (Fin.insertNth (α := fun _ => Digest) j kj ksRest j)
                      (hopOut j (kAV, a)))).bind fun okj =>
                    .pure (((kAV, rF),
                      (Fin.insertNth (α := fun _ => Digest) j kj ksRest, (a, okF))), okj)).bind
        fun q => .pure ((q.1.2.1 j, (q.1.1, q.1.2.2)), q.2) := by
    unfold byteExperiment frontendMultiHopOuterAdv
    simp only [OracleComp.bind_assoc, OracleComp.pure_bind, Fin.insertNth_apply_same,
      fin_insertNth_vkBytes]
  rw [hExp, prob_bind_pure]

/-- **Inner PCD marginal reduction (`prob_frontendMultiHopJoint_inner_le`).** -/
theorem prob_frontendMultiHopJoint_inner_le {k : ℕ} {KAV A Node : Type} {AttO : Fin k → Type}
    (setupAV : OracleComp ByteAns KAV)
    (setupF : OracleComp ByteAns Digest)
    (vkBytesF : Digest → ByteArray)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin k) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin k → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin k) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns Node)
    (rootI : KAV × (((Digest × (Fin k → Digest)) × A) × (Bool × (Fin k → Bool))) → Node)
    (InnerBad : Node → Log ByteAns → Prop) :
    prob (fun out l => out.2 = true ∧ InnerBad (rootI out.1) l)
      (frontendMultiHopJointExp setupAV setupF vkBytesF verifyMF specs adv outF hopOut V_I rootI) [] ≤
    prob (fun r l => r.2 = true ∧ InnerBad (rootI r.1) l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV
          (frontendMultiHopInnerAdv setupF vkBytesF verifyMF specs adv outF hopOut))
        rootI) [] := by
  rw [frontendMultiHopJointExp_eq_innerExperiment]

/-- **Unified 4-Stage `(m + 1)`-Hop Shared-Oracle ROM Union Bound (`prob_frontendMultiHopJoint_compose_union_le`):**
splits joint 4-stage multi-hop bad acceptance (any of the `m + 1` outer hops failing, OR frontend
failing, OR `FrontendComposeFails` failing while frontend, all `m + 1` outer hops, AND inner PCD all
accept) into the exact sum of the frontend error, ALL `m + 1` per-hop outer errors, and the inner
PCD error over ONE shared lazily sampled `ByteAns` random oracle, for ANY `InnerFails` containing
`CompiledIxVMVSetFullConsumerFails`. -/
theorem prob_frontendMultiHopJoint_compose_union_le
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} {KAV A : Type} {AttO : Fin (m + 1) → Type}
    (rowCapF : ℕ) (keyF : Key) (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    (setupAV : OracleComp ByteAns KAV)
    (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (AttO i))
    (adv : (KAV × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (outF : KAV × A → ByteArray × ByteArray × ByteArray)
    (hopOut : (i : Fin (m + 1)) → KAV × A → ByteArray × ByteArray)
    (V_I : RomVerifier ByteAns ByteNode)
    (rootI : KAV × (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (entryIdxF : ℕ) (kA kV : Key) (idxV : ℕ)
    (ch : Log ByteAns → ByteNode → List ByteNode) (d : ℕ)
    (hFullImp : ∀ n₀ l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    prob (fun out l =>
        AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
        (∀ i : Fin (m + 1),
          (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        ((∃ i : Fin (m + 1),
            ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
          (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
            ¬ CompiledElabIxonLiteConclusion dF) ∨
          FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
            kA kV idxV ch (rootI out.1) d l))
      (frontendMultiHopJointExp setupAV (keygenRoot sysF TF)
        (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI) [] ≤
    prob (fun r l =>
        AcceptedBatchInWithCap rowCapF keyF l r.1.1 (outF (r.1.2.1, r.1.2.2.2)) ∧
        ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (r.1.2.1, r.1.2.2.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF)
      (byteExperiment verifyMF
        (keyedAdversary keyF sysF TF (frontendMultiHopFrontAdv setupAV specs adv))
        (fun p => (p.1, pinnedBatchOf (outF (p.2.1, p.2.2.2)).2.2))) [] +
    (∑ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (frontendMultiHopOuterAdv j setupAV (keygenRoot sysF TF)
                (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) []) +
    prob (fun r l => r.2 = true ∧ InnerFails ch (rootI r.1) d l)
      (Ix.Cert.Aggr.Recursion.experiment V_I
        (afterSetup setupAV
          (frontendMultiHopInnerAdv (keygenRoot sysF TF)
            (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut))
        rootI) [] := by
  let exp := frontendMultiHopJointExp setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI
  let E_F := fun (out : (KAV × (((Digest × (Fin (m + 1) → Digest)) × A) ×
      (Bool × (Fin (m + 1) → Bool)))) × Bool) (l : Log ByteAns) =>
    AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
    ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
      ¬ CompiledElabIxonLiteConclusion dF
  let E_O_hop : Fin (m + 1) → ((KAV × (((Digest × (Fin (m + 1) → Digest)) × A) ×
      (Bool × (Fin (m + 1) → Bool)))) × Bool) → Log ByteAns → Prop := fun j out l =>
    (specs j).OuterAccepts (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)) l ∧
    ¬ (specs j).OuterStmt (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2))
  let E_O := fun out l => ∃ j : Fin (m + 1), E_O_hop j out l
  let E_I := fun (out : (KAV × (((Digest × (Fin (m + 1) → Digest)) × A) ×
      (Bool × (Fin (m + 1) → Bool)))) × Bool) (l : Log ByteAns) =>
    out.2 = true ∧ InnerFails ch (rootI out.1) d l
  have hSplit1 := prob_le_add_of_outcome
    (E := fun out l =>
      AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
      (∀ i : Fin (m + 1),
        (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
      out.2 = true ∧
      ((∃ i : Fin (m + 1),
          ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
        (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF) ∨
        FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
          kA kV idxV ch (rootI out.1) d l))
    (E₁ := fun out l => E_F out l ∨ E_O out l) (E₂ := E_I) (c := exp) (l := [])
    fun out l _ ⟨hAccF, hAccO, hAccI, hDisj⟩ => by
      by_cases hFBad : ∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
          ¬ CompiledElabIxonLiteConclusion dF
      · exact Or.inl (Or.inl ⟨hAccF, hFBad⟩)
      · rcases hDisj with ⟨j, hNotO⟩ | hFBad' | hTreeBad
        · exact Or.inl (Or.inr ⟨j, hAccO j, hNotO⟩)
        · exact False.elim (hFBad hFBad')
        · refine Or.inr ⟨hAccI, Classical.byContradiction fun hInnerOk => ?_⟩
          have hFrontOk : ∀ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 →
              CompiledElabIxonLiteConclusion dF :=
            fun dF hcl => Classical.byContradiction fun hnot => hFBad ⟨dF, hcl, hnot⟩
          exact not_frontendComposeFails_of_not_front_and_inner hΩ
            (hFullImp (rootI out.1) l) hFrontOk hInnerOk hTreeBad
  have hSplit2 := prob_le_add_of_outcome
    (E := fun out l => E_F out l ∨ E_O out l) (E₁ := E_F) (E₂ := E_O) (c := exp) (l := [])
    fun _ _ _ h => h
  have hSumO : prob E_O exp [] ≤ ∑ j : Fin (m + 1), prob (E_O_hop j) exp [] :=
    prob_exists_fin_le_sum E_O_hop exp []
  have hF := prob_frontendMultiHopJoint_frontend_le rowCapF keyF sysF TF setupAV verifyMF specs adv
    outF hopOut V_I rootI
    (fun o => ∃ dF : Digest16, ClaimsFor entryIdxF dF o.1 ∧ ¬ CompiledElabIxonLiteConclusion dF)
  have hO :
      (∑ j : Fin (m + 1), prob (E_O_hop j) exp []) ≤
      ∑ j : Fin (m + 1),
        prob (fun out l =>
            (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
            ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
          (byteExperiment (specs j).verifyO
            ((specs j).setupO.bind fun kj =>
              (frontendMultiHopOuterAdv j setupAV (keygenRoot sysF TF)
                  (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                  ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] :=
    Finset.sum_le_sum fun j _ =>
      prob_frontendMultiHopJoint_hop_le j setupAV (keygenRoot sysF TF)
        (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI
  have hI := prob_frontendMultiHopJoint_inner_le setupAV (keygenRoot sysF TF)
    (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF hopOut V_I rootI
    (InnerFails ch · d ·)
  exact hSplit1.trans (add_le_add (hSplit2.trans (add_le_add hF (hSumO.trans hO))) hI)

end FourStageMultiHopJoint

/-! ## Section 2: Inner-Agnostic 4-Stage Multi-Hop Conclusions & Master Combinators -/

section FourStageMultiHopCombinators

/-- **4-Stage Shared-Oracle Transparent `(m + 1)`-Hop `LeanTiling2V1` × Production Aggregator ×
Compiled IxVM Conclusion (`FourStageMultiHopTransparentPcdConclusion`):**
enforces `ValidMultiHopSchedule hops` and explicit hop claim-chaining
(`MultiHopChainedNarrowMirrorHolds`), delivering
`workF / 2^124 + workO / 2^124 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 122`-bit max
(**zero bit loss** relative to 3-stage `ConstructiveMultiHopE2E`!), with ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
def FourStageMultiHopTransparentPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  ValidMultiHopSchedule hops ∧
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2NarrowMirrorLenientHolds (hops i).base ((hops i).preambleOf cp)) ∧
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
      ∀ (A : Type)
        (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WF WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
          (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
        Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
          (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specs adv outF hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NDF := NTF + NF
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTF + NTO + Q + NDF + NVO
        let W_in : Bool → ℕ := fun b =>
          (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b
        let workF : ℝ :=
          (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + NTF + Q + NDF) + (hops j).verifyQueries +
            ((NS + NTF + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendMultiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Heterogeneous (Pinned Multi-Arity Intermediate + Terminal Transparent or
Pinned-VK `--stark-zk`, Options B & C) `(m + 1)`-Hop `LeanTiling2V1` × Production Aggregator ×
Compiled IxVM Conclusion:**
enforces `ValidMultiHopSchedule hops` and explicit hop claim-chaining
(`MultiHopChainedNarrowMirrorHolds`), delivering
`workF / 2^124 + workO / 2^123.7 + workI / 2^123 + ∑ κ`, `≤ 123`-bit sum, `≤ 121`-bit max, with
ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
def FourStageMultiHopHeterogeneousPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  ValidMultiHopSchedule hops ∧
  let profF := aiurProfile keyF
  let NF := ByteQueries.pinnedBatchQueries sysF.fri.numQueries profF.bounds.shards
  let NTF := fixedRootQueries GoldilocksExt3.starkModel sysF TF
  ∃ (verifyMF : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (_hvF : ComputesByteVerifier (fixedCheckOf profF keyF sysF TF) (NTF + NF) verifyMF)
    (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
    (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvA : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
    (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
    (hvV : ComputesByteVerifier
      (fixedCheckOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
    (∀ i : Fin (m + 1), (specs i).queryBoundSetupO = (hops i).setupQueries ∧
      (specs i).queryBoundVerifyO = (hops i).verifyQueries ∧
      (specs i).OuterStmt = fun _ cp =>
        OuterTiling2NarrowMirrorLenientHolds (hops i).base ((hops i).preambleOf cp)) ∧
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
      ∀ (A : Type)
        (adv : ((Digest × Digest) × ByteArray) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WF WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (profF.bounds.shards + 1)) WF) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (outF : (Digest × Digest) × A → ByteArray × ByteArray × ByteArray)
          (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool))) → ByteNode),
        Class (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
          (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
            verifyMF specs adv outF hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NDF := NTF + NF
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTF + NTO + Q + NDF + NVO
        let W_in : Bool → ℕ := fun b =>
          (NTF + NTO + NDF + NVO) * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b
        let workF : ℝ :=
          (((NTF + (NS + NTO + Q)) + NDF + ((NS + NTO) * (profF.bounds.shards + 1) + WF) : ℕ) : ℝ)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + NTF + Q + NDF) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + NTF + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
            else 0) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
                  ¬ CompiledElabIxonLiteConclusion dF) ∨
                JointFails (outF (out.1.1, out.1.2.1.2)).1 ch (rootI out.1) d l))
            (frontendMultiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
              verifyMF specs adv outF hopOut R.verifier rootI) []
          p ≤ workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workF + workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max (max workF workO) workI / 2 ^ 121 + ∑ k : Fin d, κ k Q_in

/-- **4-Stage Shared-Oracle Terminal Pinned-VK `--stark-zk` `(m + 1)`-Hop `LeanTiling2V1` ×
Production Aggregator × Compiled IxVM Conclusion (`FourStageMultiHopZkPcdConclusion`):**
enforces `ValidMultiHopSchedule hops` (all `m` intermediate hops `i < m` are 1-shard pinned
multi-arity transparent hops) AND `(hops (Fin.last m)).isTransparent = false` (the terminal hop
`Fin.last m` is pinned-VK hiding `--stark-zk`, closing ZK-inner-hop impossibility!), together with
`FourStageMultiHopHeterogeneousPcdConclusion` (explicit hop claim-chaining, `123 / 121` bits). -/
def FourStageMultiHopZkPcdConclusion
    (rowCapF entryIdxF : Nat) (keyF : Key)
    (sysF : System Goldilocks Digest) (TF : FixedTrace Goldilocks)
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (JointFails : ByteArray → (Log ByteAns → ByteNode → List ByteNode) →
      ByteNode → ℕ → Log ByteAns → Prop) : Prop :=
  (hops (Fin.last m)).isTransparent = false ∧
  FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
    kA TA sysA kV TV sysV idxV rowCap AggrRel JointFails

/-- **Master Inner-Agnostic 4-Stage Transparent `(m + 1)`-Hop Combinator:**
composes ANY 124-bit `Frontend124Bound`, ANY `(m + 1)` transparent constructive narrow hops
satisfying `ValidMultiHopSchedule hops`, and ANY 123-bit `InnerPcd123Bound` over ONE shared
`ByteAns` random oracle with explicit hop claim-chaining (`MultiHopChainedNarrowMirrorHolds`) and
zero bit loss (`124 + 124 + 123 → 123 / 122` bits). -/
theorem fourStage_multihop_transparent_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFrontProb⟩ := hFront
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, verifyMF, hvF, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WF WO hQ hWF hWO
    outF hopOut rootI hCl WI hWI d NS NDF NTO NVO Q_in W_in workF workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hSF : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hVF : ∀ x, (verifyMF x).QueryBound NDF := hvF.2
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerQB :
      ∀ k, (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut k).QueryBound Q_in := by
    intro k
    have hB := frontendMultiHopInnerAdv_queryBound hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs hQ outF hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
        (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut) rootI := by
    have hL := frontendMultiHopInnerAdv_loadBounded hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs (aiurProfile kA) (aiurProfile kV) hWI outF hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
      (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontQ : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryBound (NS + NTO + Q) := by
    intro vkF
    simpa only [hNTO_eq] using frontendMultiHopFrontAdv_queryBound hNS_QB specs hQ vkF
  have hFrontW : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryCost (transcriptLoad .v6Batch ((aiurProfile keyF).bounds.shards + 1))
        ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF) := by
    intro vkF
    simpa only [hNTO_eq] using
      frontendMultiHopFrontAdv_queryCost_v6Batch hNS_QB specs
        ((aiurProfile keyF).bounds.shards + 1) hWF vkF
  have hFProb :=
    (hFrontProb ((Digest × Digest) × ((Fin (m + 1) → Digest) × A))
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv)
      (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
      hFrontQ hFrontW (fun p => outF (p.1, p.2.2))).1
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (frontendMultiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] ≤
      workHop j / 2 ^ 124 := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hAdvQ : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryBound
          (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryBound j hNS_QB hSF (fun r => encodeKey (keyWith keyF r))
          hVF specs hQ outF vkj
    have hAdvW : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryCost
          narrowOuterHopLoad
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB hSF
          (fun r => encodeKey (keyWith keyF r)) hVF specs hWO outF vkj
    have hBnd := (bounds j).sound_124_of_transparent (hTrans j)
      (((Digest × Digest) × Digest) × (A × Bool))
      (frontendMultiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF)
      _ _ hAdvQ hAdvW (fun p => hopOut j (p.1.1, p.2.1))
    have hSum : (hops j).setupQueries + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hNum :
        ((hops j).setupQueries +
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF)) +
          (hops j).verifyQueries +
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) =
        (NTO + NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q + NDF) +
          (hops j).verifyQueries +
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      omega
    refine le_trans hBnd ?_
    dsimp only [workHop]
    rw [hNum]
  have hMapEvent :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ i : Fin (m + 1),
              ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] := by
    refine prob_mono (fun out l ⟨hFacc, hOacc, hIacc, hDisj⟩ =>
      ⟨hFacc, hOacc, hIacc, ?_⟩) _ _
    rcases hDisj with hNotM | hFBad | hTreeBad
    · left
      by_contra hAll
      apply hNotM
      refine multiHopChainedNarrowMirrorHolds_of_mirror fun j => ?_
      have hj : (specs j).OuterStmt (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)) := by
        by_contra hnj
        exact hAll ⟨j, hnj⟩
      dsimp only [specs] at hj
      rw [(bounds j).stmt_eq] at hj
      exact hj
    · exact Or.inr (Or.inl hFBad)
    · exact Or.inr (Or.inr hTreeBad)
  have hUnion := prob_frontendMultiHopJoint_compose_union_le hΩ rowCapF keyF sysF TF
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    verifyMF specs adv outF hopOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
    (fun n₀ l => hFullImp ch n₀ d l)
  have hSumO :
      (∑ j : Fin (m + 1), workHop j / (2 : ℝ) ^ 124) = workO / (2 : ℝ) ^ 124 :=
    (Finset.sum_div Finset.univ workHop ((2 : ℝ) ^ 124)).symm
  have hMain :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have h1 := (hMapEvent.trans hUnion).trans
      (add_le_add (add_le_add hFProb ((Finset.sum_le_sum fun j _ => hPerHop j).trans_eq hSumO))
        hInnerProb)
    linarith
  have hwF : 0 ≤ workF := Nat.cast_nonneg _
  have hwO : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwI : 0 ≤ workI := Nat.cast_nonneg _
  have ⟨hSum123, hMax122⟩ := front124_outer124_aggr123_le hwF hwO hwI
  refine ⟨hMain, ?_, ?_⟩
  · linarith
  · linarith

/-- **Master Inner-Agnostic 4-Stage Heterogeneous (Pinned Multi-Arity Intermediate + Terminal
Transparent or Pinned-VK `--stark-zk`, Options B & C) `(m + 1)`-Hop Combinator:**
composes ANY 124-bit `Frontend124Bound`, ANY `(m + 1)` constructive narrow hops satisfying
`ValidMultiHopSchedule hops`, and ANY 123-bit `InnerPcd123Bound` over ONE shared `ByteAns` random
oracle (`124 + 123.7 + 123 → 123 / 121` bits) with explicit hop claim-chaining. -/
theorem fourStage_multihop_heterogeneous_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) := by
  obtain ⟨verifyMF, hvF, hFrontProb⟩ := hFront
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, verifyMF, hvF, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WF WO hQ hWF hWO
    outF hopOut rootI hCl WI hWI d NS NDF NTO NVO Q_in W_in workF workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hSF : (keygenRoot sysF TF).QueryBound (fixedRootQueries GoldilocksExt3.starkModel sysF TF) :=
    queryBound_keygenRootComp .v6Batch sysF TF
  have hVF : ∀ x, (verifyMF x).QueryBound NDF := hvF.2
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hInnerQB :
      ∀ k, (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut k).QueryBound Q_in := by
    intro k
    have hB := frontendMultiHopInnerAdv_queryBound hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs hQ outF hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
        (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut) rootI := by
    have hL := frontendMultiHopInnerAdv_loadBounded hSF (fun r => encodeKey (keyWith keyF r)) hVF
      specs (aiurProfile kA) (aiurProfile kV) hWI outF hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Digest × (Fin (m + 1) → Digest)) × A) × (Bool × (Fin (m + 1) → Bool)))
      (frontendMultiHopInnerAdv (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
        verifyMF specs adv outF hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hFrontQ : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryBound (NS + NTO + Q) := by
    intro vkF
    simpa only [hNTO_eq] using frontendMultiHopFrontAdv_queryBound hNS_QB specs hQ vkF
  have hFrontW : ∀ vkF,
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv vkF).QueryCost (transcriptLoad .v6Batch ((aiurProfile keyF).bounds.shards + 1))
        ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF) := by
    intro vkF
    simpa only [hNTO_eq] using
      frontendMultiHopFrontAdv_queryCost_v6Batch hNS_QB specs
        ((aiurProfile keyF).bounds.shards + 1) hWF vkF
  have hFProb :=
    (hFrontProb ((Digest × Digest) × ((Fin (m + 1) → Digest) × A))
      (frontendMultiHopFrontAdv
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        specs adv)
      (NS + NTO + Q) ((NS + NTO) * ((aiurProfile keyF).bounds.shards + 1) + WF)
      hFrontQ hFrontW (fun p => outF (p.1, p.2.2))).1
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (specs j).OuterAccepts out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)) l ∧
          ¬ (specs j).OuterStmt out.1.1 (hopOut j (out.1.2.1.1, out.1.2.2.1)))
        (byteExperiment (specs j).verifyO
          ((specs j).setupO.bind fun kj =>
            (frontendMultiHopOuterAdv j
                (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
                (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF
                ((specs j).vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (specs j).attemptO p.1 (hopOut j (p.2.1.1, p.2.2.1)))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hAdvQ : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryBound
          (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryBound j hNS_QB hSF (fun r => encodeKey (keyWith keyF r))
          hVF specs hQ outF vkj
    have hAdvW : ∀ vkj,
        (frontendMultiHopOuterAdv j
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF vkj).QueryCost
          narrowOuterHopLoad
          ((NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
            (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO) := by
      intro vkj
      simpa only [hRestEq] using
        frontendMultiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB hSF
          (fun r => encodeKey (keyWith keyF r)) hVF specs hWO outF vkj
    have hBnd := (bounds j).sound_123_7
      (((Digest × Digest) × Digest) × (A × Bool))
      (frontendMultiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
        (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r)) verifyMF specs adv outF)
      _ _ hAdvQ hAdvW (fun p => hopOut j (p.1.1, p.2.1))
    have hSum : (hops j).setupQueries + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hNum :
        ((hops j).setupQueries +
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q + NDF)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
          else 0) =
        (NTO + NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF + Q + NDF) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + fixedRootQueries GoldilocksExt3.starkModel sysF TF +
              (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + NDF) * 2 + WO
          else 0) := by
      omega
    refine le_trans hBnd ?_
    dsimp only [workHop]
    rw [hNum]
  have hMapEvent :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ i : Fin (m + 1),
              ¬ (specs i).OuterStmt (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2))) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] := by
    refine prob_mono (fun out l ⟨hFacc, hOacc, hIacc, hDisj⟩ =>
      ⟨hFacc, hOacc, hIacc, ?_⟩) _ _
    rcases hDisj with hNotM | hFBad | hTreeBad
    · left
      by_contra hAll
      apply hNotM
      refine multiHopChainedNarrowMirrorHolds_of_mirror fun j => ?_
      have hj : (specs j).OuterStmt (out.1.2.1.1.2 j) (hopOut j (out.1.1, out.1.2.1.2)) := by
        by_contra hnj
        exact hAll ⟨j, hnj⟩
      dsimp only [specs] at hj
      rw [(bounds j).stmt_eq] at hj
      exact hj
    · exact Or.inr (Or.inl hFBad)
    · exact Or.inr (Or.inr hTreeBad)
  have hUnion := prob_frontendMultiHopJoint_compose_union_le hΩ rowCapF keyF sysF TF
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    verifyMF specs adv outF hopOut R.verifier rootI InnerFails entryIdxF kA kV idxV ch d
    (fun n₀ l => hFullImp ch n₀ d l)
  have hSumO :
      (∑ j : Fin (m + 1), workHop j / (2 : ℝ) ^ (123.7 : ℝ)) = workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    (Finset.sum_div Finset.univ workHop ((2 : ℝ) ^ (123.7 : ℝ))).symm
  have hMain :
      prob (fun out l =>
          AcceptedBatchInWithCap rowCapF keyF l out.1.2.1.1.1 (outF (out.1.1, out.1.2.1.2)) ∧
          (∀ i : Fin (m + 1),
            (specs i).OuterAccepts (out.1.2.1.1.2 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1.2
              (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            (∃ dF : Digest16, ClaimsFor entryIdxF dF (outF (out.1.1, out.1.2.1.2)).1 ∧
              ¬ CompiledElabIxonLiteConclusion dF) ∨
            FrontendComposeFails hΩ InnerFails entryIdxF (outF (out.1.1, out.1.2.1.2)).1
              kA kV idxV ch (rootI out.1) d l))
        (frontendMultiHopJointExp
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
          (keygenRoot sysF TF) (fun r => encodeKey (keyWith keyF r))
          verifyMF specs adv outF hopOut R.verifier rootI) [] ≤
      workF / 2 ^ 124 + workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in := by
    have h1 := (hMapEvent.trans hUnion).trans
      (add_le_add (add_le_add hFProb ((Finset.sum_le_sum fun j _ => hPerHop j).trans_eq hSumO))
        hInnerProb)
    linarith
  have hwF : 0 ≤ workF := Nat.cast_nonneg _
  have hwO : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hwI : 0 ≤ workI := Nat.cast_nonneg _
  have ⟨hSum123, hMax121⟩ := front124_outer123_7_aggr123_le hwF hwO hwI
  refine ⟨hMain, ?_, ?_⟩
  · linarith
  · linarith

/-- **Master Inner-Agnostic 4-Stage Terminal Pinned-VK `--stark-zk` `(m + 1)`-Hop Combinator:**
specializes `fourStage_multihop_heterogeneous_pcd_compose` to chains with `m` 1-shard pinned
multi-arity transparent intermediate hops (`ValidMultiHopSchedule hops`) and a terminal pinned-VK
`--stark-zk` hop (`(hops (Fin.last m)).isTransparent = false`), closing ZK-inner-hop impossibility! -/
theorem fourStage_multihop_zk_pcd_compose
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {rowCapF entryIdxF : Nat} {keyF : Key}
    {sysF : System Goldilocks Digest} {TF : FixedTrace Goldilocks}
    {m : ℕ}
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hFront : Frontend124Bound rowCapF entryIdxF keyF sysF TF)
    (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails)
    (hFullImp : ∀ ch n₀ d l,
      CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV ch n₀ d l → InnerFails ch n₀ d l) :
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap AggrRel
      (fun claimsF => FrontendComposeFails hΩ InnerFails entryIdxF claimsF kA kV idxV) :=
  ⟨hZkFinal, fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner hFullImp⟩

end FourStageMultiHopCombinators

/-! ## Sections 3–6: Complete 4D Matrix of 72 Constructive Bridge-Free 4-Stage Multi-Hop Capstones -/

section FourStageMultiHopMatrix

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
variable {progA : Aiur.Modules.Program Fp}
variable (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
  cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
  hDepthCapF hHfuelF hblF hqnF hqpowF

/-! ## Section 3: `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) 4-Stage Multi-Hop Capstones -/
section ShardedTopoOrdered
variable (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
variable (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
variable (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
variable (Dep : _root_.Address → _root_.Address → Prop)
include cfg view hashedBlobs refs b₀ entries Dep

/-! ### `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF cfg view hashedBlobs refs b₀ entries Dep hops hSched s₀

/-! ### `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/
section ShardedTopoOrdered_fixed_ixvm_aggr
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → `TopoShardOrdered` Sharded `PartitionGlue`/`CompiledLeaf` (`FrontendPcdShardedTopoFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog cfg view hashedBlobs refs b₀ entries Dep hops hSched s₀
end ShardedTopoOrdered_fixed_ixvm_aggr
end ShardedTopoOrdered

/-! ## Section 4: Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) 4-Stage Multi-Hop Capstones -/
section CatalogVSet
variable {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
  _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
  Ix.DynamicLink.LinkedCircuitEntry}
variable {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
  (_root_.Address → Prop) → (_root_.Address → Prop) →
  (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
variable {ValidElem : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
variable (hWf : WellFounded (fun y x => sem.Dep x y))
variable (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
  (∀ y, sem.Dep x y → ValidElem b Ax y) → ValidElem b Ax x)
include hWf hStep

/-! ### Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched s₀

/-! ### Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/
section CatalogVSet_fixed_ixvm_aggr
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-16 `Catalog` (`.ixc`, `FrontendPcdCatalogVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdCatalogVSetFails hΩ sem batchClaim ValidElem entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched s₀
end CatalogVSet_fixed_ixvm_aggr
end CatalogVSet

/-! ## Section 5: Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) 4-Stage Multi-Hop Capstones -/
section DynamicLinkVSet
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
include hDLTrace

/-! ### Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hDLTrace hops hSched s₀

/-! ### Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/
section DynamicLinkVSet_fixed_ixvm_aggr
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`, `FrontendPcdDynamicLinkVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdDynamicLinkVSetFails hΩ accepts sem batchClaim entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hDLTrace hops hSched s₀
end DynamicLinkVSet_fixed_ixvm_aggr
end DynamicLinkVSet

/-! ## Section 6: Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) 4-Stage Multi-Hop Capstones -/
section LinkedCheckEnvVSet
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
include hWf hStep

/-! ### Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Handwritten Aggregator (`MultiStark.aggregateProgram`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren => Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hWf hStep hops hSched s₀

/-! ### Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/
section LinkedCheckEnvVSet_fixed_ixvm_aggr
include hprog

/-- **4-Stage Arbitrary `(m + 1)`-Hop Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i : Fin (m + 1), (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_transparent_pcd_compose hΩ hFront hops hSched hTrans hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hTrans : ∀ i : Fin compactFourHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hTrans s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Transparent `LeanTiling2V1` (Options B & C, 122–123 bits, zero bit loss) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hTrans : ∀ i : Fin maxAiurHops, (hops i).isTransparent = true)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopTransparentPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hTrans s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hZkFinal : (hops (Fin.last m)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_zk_pcd_compose hΩ hFront hops hSched hZkFinal hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (hZkFinal : (hops (Fin.last 3)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Pinned-VK `--stark-zk` `LeanTiling2V1` (Options B & C, 123 / 121 bits, zero `WO`) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (hZkFinal : (hops (Fin.last 7)).isTransparent = false)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopZkPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched hZkFinal s₀

/-- **4-Stage Arbitrary `(m + 1)`-Hop Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  obtain ⟨hpinF_facts, -, -, hFront⟩ :=
    compiled_frontend_elab_ixon_lite_certified_bits_124_withCap cF hbudF hbF hexF hkF hsysF hdecF
      hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF hDepthCapF hHfuelF hblF hqnF hqpowF s₀
  obtain ⟨hMod, hAstA, hAstRec, hpinV_facts, -, -, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF_facts, hpinV_facts,
    fourStage_multihop_heterogeneous_pcd_compose hΩ hFront hops hSched hInner (fun _ _ _ _ => Or.inl)⟩

/-- **4-Stage Concrete 4-Hop (`compactFourHops = 4`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 3) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched s₀

/-- **4-Stage Concrete 8-Hop (`maxAiurHops = 8`) Heterogeneous Mixed (Transparent + Pinned-VK `--stark-zk`, Options B & C, 123 / 121 bits) → Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) → Shape-18 Mode 1 / Mode 3a Linked `CheckEnv` (`FrontendPcdLinkedCheckEnvVSetFails`) (ZERO `MirrorBridge`).** -/
theorem compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops)
    (s₀ : Digest) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TF := FixedTables.fixedTrace sysF (fixedSourceOf ZMod.val (certBytecodeOf certF exF)).fixedTables
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certF exF pkgBytesF vkBytesF srcBytesF pinnedPkgF pinnedVkF ∧
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    FourStageMultiHopHeterogeneousPcdConclusion rowCapF entryIdxF keyF sysF TF (m := 7) hops
      kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren => Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (fun claimsF => FrontendPcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked entryIdxF claimsF kA kV idxV) := by
  exact compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap hΩ
    hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel
    cF hbudF hbF hexF hkF hsysF hdecF hkeyF hbaseF hplainF hfixedF hrootF hpinF hTF
    hDepthCapF hHfuelF hblF hqnF hqpowF hprog hWf hStep hops hSched s₀
end LinkedCheckEnvVSet_fixed_ixvm_aggr
end LinkedCheckEnvVSet

end FourStageMultiHopMatrix

/-! ## Section 7: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.prob_frontendMultiHopJoint_frontend_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendMultiHopJoint_frontend_le

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.prob_frontendMultiHopJoint_hop_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendMultiHopJoint_hop_le

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.prob_frontendMultiHopJoint_compose_union_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms prob_frontendMultiHopJoint_compose_union_le

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.fourStage_multihop_transparent_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_multihop_transparent_pcd_compose

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.fourStage_multihop_heterogeneous_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_multihop_heterogeneous_pcd_compose

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.fourStage_multihop_zk_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourStage_multihop_zk_pcd_compose

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_handwritten_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_fixed_ixvm_aggr_catalog_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_handwritten_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_transparent_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_122_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_zk_pinnedVk_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_multihop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_4hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.FrontendMultiHopE2E.compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_frontend_8hop_heterogeneous_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

end AxiomFences

end Refine.EndToEnd.FrontendMultiHopE2E
