import IxCCAiur.Compression.Refine.EndToEnd.ConstructiveMultiHopE2E
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMDlcOuterE2E

/-!
# Constructive, Bridge-Free Multi-Hop `LeanTiling2V1` 3-Stage E2E Matrix Across All Production Aggregators & Remaining 19-Shape Root Kinds (`Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E`)

Completes the constructive, bridge-free (`OuterTiling2{Single,Mixed}MirrorBridge`-free) 3-stage
multi-hop `LeanTiling2V1` outer compression -> production aggregation -> compiled IxVM E2E matrix
over **ONE shared lazily sampled `ByteAns` random oracle** across ALL four dimensions
(`4 × 2 × 3 × 5 = 120` headline capstones + `2` inner-agnostic multi-hop master combinators):

* **Remaining 19-Shape Root Kinds & Production Sharded Leaves (4):**
  1. **Shape-16 `Catalog` (`.ixc`)** via `CompiledIxVMAggrE2E.PcdCatalogVSetFails`,
  2. **Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`)** via
     `CompiledIxVMAggrE2E.PcdDynamicLinkVSetFails`,
  3. **Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv`** via
     `CompiledIxVMAggrE2E.PcdLinkedCheckEnvVSetFails`,
  4. **`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf`** via
     `CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails`.
* **Production Aggregators (2):**
  1. Dynamic-VK Production Handwritten Aggregator `MultiStark.aggregateProgram`
     (`handwritten_aggr`, pinning `AggregateProgramAstPinned = true` &
     `RecursionVerifierAstPinned = true`),
  2. Fixed-Leaf-VK Production Handwritten Aggregator
     `MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV` (`fixed_ixvm_aggr`, pinning
     `FixedIxvmAggregateProgramAstPinned progA = true` including the fail-closed `2^39` row-budget
     body & `RecursionVerifierAstPinned = true`).
* **Multi-Hop Depths (3):**
  1. Arbitrary `(m + 1)`-hop (`multihop`),
  2. Concrete `4`-hop (`compactFourHops = 4`, `4hop`),
  3. Concrete `8`-hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`, `8hop`).
* **Constructive Bridge-Free Outer Hop Modes (5):**
  1. Transparent Option C (`SingleCircuit`, unguarded — `NarrowSingleTransparentHop`),
  2. Transparent Option B strict (`MixedCompact`, strict unguarded —
     `NarrowMixedStrictTransparentHop`),
  3. Pinned-VK hiding `--stark-zk` Option C (`SingleCircuit`, unguarded —
     `NarrowSingleZkPinnedVkHop`),
  4. Pinned-VK hiding `--stark-zk` Option B strict (`MixedCompact`, strict unguarded —
     `NarrowMixedStrictZkPinnedVkHop`),
  5. Heterogeneous mixed chains (`ConstructiveNarrowHop` — e.g. `(k - 1)` transparent narrow hops
     followed by `1` pinned-VK `--stark-zk` final hop via `Fin.lastCases`).

All transparent chains achieve `workO / 2^124 + workI / 2^123 + ∑ κ` (`≤ 123`-bit combined work /
`≤ 122`-bit max work + `∑ κ`); all pinned-VK `--stark-zk` and heterogeneous chains achieve
`workO / 2^123.7 + workI / 2^123 + ∑ κ` (`≤ 123`-bit combined work / `≤ 122`-bit max work + `∑ κ`)
with ZERO `OuterTiling2SingleMirrorBridge` or `OuterTiling2MixedMirrorBridge` hypotheses.

## Module Structure
1. **Section 1:** Inner-agnostic multi-hop conclusion predicates
   (`MultiHopTransparentOuterPcdConclusion`, `MultiHopHeterogeneousOuterPcdConclusion`) and master
   composition combinators (`multiHop_transparent_outer_pcd_compose`,
   `multiHop_heterogeneous_outer_pcd_compose`) reusing `ConstructiveMultiHopE2E` and
   `CompiledIxVMDlcOuterE2E.InnerPcd123Bound`.
2. **Section 2:** Shape-16 `Catalog` (`.ixc`) × `{handwritten_aggr, fixed_ixvm_aggr}` (30 headlines).
3. **Section 3:** Shape-17 `DynamicLink` (DLCs) × `{handwritten_aggr, fixed_ixvm_aggr}` (30 headlines).
4. **Section 4:** Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × `{handwritten_aggr, fixed_ixvm_aggr}`
   (30 headlines).
5. **Section 5:** `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` ×
   `{handwritten_aggr, fixed_ixvm_aggr}` (30 headlines).
6. **Section 6:** Mechanical `#guard_msgs (whitespace := lax) in #print axioms` audit fences locking
   every public combinator and all 120 headline capstones (`122/122`) strictly to
   `[propext, Classical.choice, Quot.sound]`.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`, zero warnings.
-/

set_option autoImplicit false

namespace Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E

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
open Ix.Cert.IxVMBridge (Digest8 callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open IxCC.AiurBackend.StructuredEntry (functionsOnly)
open IxCC.AiurBackend.CertifiedBindings23 (CertifiedBindings23Cert)
open IxCC.AiurBackend.CertifiedBuild
  (evaluateCertifiedCutoverChecks activePtrEqSlope activePtrEqSlack checkStaticHfuelParametric)
open IxCC.AiurBackend.BoundHookBelow (groupedCallDepth)
open IxCC.AiurBackend.Driver
  (Front FrontOptions TypedLinked CompressionOptions frontCertified linkTypedWithEnv)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.Translate (PureVerifyCIds checkTranslatorBinding encVerifyParams)
open IxCCAiur.IxVM.CompiledVerifyBridge (effectiveRomDepthBound)
open IxCCAiur.IxVM.CompiledChain (rootChecksFields16B)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.CompiledIxVMDlcOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E

universe u

/-! ## Section 1: Inner-Agnostic Multi-Hop Master Predicates & Composition Combinators -/

/-- **Inner-Agnostic Shared-Oracle `(m + 1)`-Hop Transparent `LeanTiling2V1` × Production
Aggregator × Compiled IxVM Conclusion:**
polymorphic in the production aggregator program `progA`, witness relation `AggrRel`, and depth-`d`
inner PCD failure event `InnerFails`, enforcing `ValidMultiHopSchedule hops` and explicit hop
claim-chaining (`MultiHopChainedNarrowMirrorHolds`), delivering `workO / 2^124 + workI / 2^123 + ∑ κ`
(`≤ 123`-bit combined work / `≤ 122`-bit max work + `∑ κ`) over ONE shared `ByteAns` random oracle
with ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
def MultiHopTransparentOuterPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ValidMultiHopSchedule hops ∧
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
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
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) : ℕ) : ℝ)
        let workO : ℝ := ∑ j : Fin (m + 1), workHop j
        let workI : ℝ := (((NS + Q_in) + R.verifier.queries + max (W_in true) (W_in false) : ℕ) : ℝ)
        ∃ (Valid : Log ByteAns → ByteNode → Prop)
          (ch : Log ByteAns → ByteNode → List ByteNode),
          (∀ l n, Valid l n → ¬ IsVmNode kA kV n →
            AggrRel preparedA argsOf execChildren n (ch l n)) ∧
          (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ IsVmNode kA kV n → ch l n = R.children l n) ∧
          (∀ l n, IsVmNode kA kV n → ch l n = []) ∧
          let p := prob (fun out l =>
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / 2 ^ 124 + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

/-- **Inner-Agnostic Shared-Oracle `(m + 1)`-Hop Heterogeneous (Pinned Multi-Arity Intermediate +
Terminal Transparent or Pinned-VK `--stark-zk`, Options B & C) `LeanTiling2V1` × Production
Aggregator × Compiled IxVM Conclusion:**
enforces `ValidMultiHopSchedule hops` and explicit hop claim-chaining
(`MultiHopChainedNarrowMirrorHolds`), delivering `workO / 2^123.7 + workI / 2^123 + ∑ κ`
(`≤ 123`-bit combined work / `≤ 122`-bit max work + `∑ κ`) over ONE shared `ByteAns` random oracle
with ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
def MultiHopHeterogeneousOuterPcdConclusion
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    {progA : Aiur.Modules.Program Fp}
    (kA : Key) (TA : FixedTrace Goldilocks) (sysA : System Goldilocks Digest)
    (kV : Key) (TV : FixedTrace Goldilocks) (sysV : System Goldilocks Digest)
    (idxV rowCap : Nat)
    (AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop) :
    Prop :=
  ValidMultiHopSchedule hops ∧
  ∃ (specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO)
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
      ∀ (A : Type) (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
        (Q WO : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost narrowOuterHopLoad WO) →
        ∀ (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
          (rootI : (Digest × Digest) ×
            (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode),
        Class (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
          (multiHopInnerAdv specs adv hopOut) rootI →
        ∀ WI : Bool → ℕ,
        (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
        ∀ d : ℕ,
        let NS := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
          fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
        let NTO := ∑ i : Fin (m + 1), (hops i).setupQueries
        let NVO := ∑ i : Fin (m + 1), (hops i).verifyQueries
        let Q_in := NTO + Q + NVO
        let W_in : Bool → ℕ := fun b =>
          NTO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI b +
          NVO * ((bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
        let workHop : Fin (m + 1) → ℝ := fun j =>
          (((NTO + NS + Q) + (hops j).verifyQueries +
            (if (hops j).isTransparent then
              (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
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
              (∀ i : Fin (m + 1),
                (specs i).OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
              out.2 = true ∧
              (¬ MultiHopChainedNarrowMirrorHolds hops specs kA out.1.1 out.1.2.1.1
                  (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
                InnerFails ch (rootI out.1) d l))
            (multiHopJointExp
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv hopOut R.verifier rootI) []
          p ≤ workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ (workO + workI) / 2 ^ 123 + ∑ k : Fin d, κ k Q_in ∧
          p ≤ max workO workI / 2 ^ 122 + ∑ k : Fin d, κ k Q_in

private theorem multiHop_prob_union_of_perHop
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i))
    (kA : Key) {A : Type}
    (setupAV : OracleComp ByteAns (Digest × Digest))
    (adv : (Digest × Digest) × (Fin (m + 1) → ByteArray) → OracleComp ByteAns A)
    (hopOut : (i : Fin (m + 1)) → (Digest × Digest) × A → ByteArray × ByteArray)
    (verI : RomVerifier ByteAns ByteNode)
    (rootI : (Digest × Digest) × (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool)) → ByteNode)
    (BadI : ByteNode → Log ByteAns → Prop)
    {denom innerBound : ℝ} {workHop : Fin (m + 1) → ℝ}
    (hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
              ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / denom)
    (hInnerProb :
      prob (fun r l => r.2 = true ∧ BadI (rootI r.1) l)
        (experiment verI
          (afterSetup setupAV (multiHopInnerAdv (fun i => (bounds i).spec) adv hopOut))
          rootI) [] ≤ innerBound) :
    prob (fun out l =>
        (∀ i : Fin (m + 1),
          (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
        out.2 = true ∧
        (¬ MultiHopChainedNarrowMirrorHolds hops (fun i => (bounds i).spec) kA
            out.1.1 out.1.2.1.1 (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
          BadI (rootI out.1) l))
      (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
    (∑ j : Fin (m + 1), workHop j) / denom + innerBound := by
  have hOuterSum :
      (∑ j : Fin (m + 1),
        prob (fun out l =>
            (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
            ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
          (byteExperiment (bounds j).spec.verifyO
            ((bounds j).spec.setupO.bind fun kj =>
              (multiHopOuterAdv j setupAV (fun i => (bounds i).spec) adv
                ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
            (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) []) ≤
      (∑ j : Fin (m + 1), workHop j) / denom := by
    calc _ ≤ ∑ j : Fin (m + 1), workHop j / denom := Finset.sum_le_sum fun j _ => hPerHop j
      _ = (∑ j : Fin (m + 1), workHop j) / denom := (Finset.sum_div _ _ _).symm
  have hNotChain : ∀ (ks : Fin (m + 1) → Digest) (kAV : Digest × Digest) (a : A) (nI : ByteNode),
      ¬ MultiHopChainedNarrowMirrorHolds hops (fun i => (bounds i).spec) kA kAV ks
          (fun i => hopOut i (kAV, a)) nI →
      ∃ j : Fin (m + 1), ¬ (bounds j).spec.OuterStmt (ks j) (hopOut j (kAV, a)) := by
    intro ks kAV a nI hNot
    by_contra hAll
    apply hNot
    refine multiHopChainedNarrowMirrorHolds_of_mirror fun j => ?_
    have hj : (bounds j).spec.OuterStmt (ks j) (hopOut j (kAV, a)) := by
      by_contra hnj
      exact hAll ⟨j, hnj⟩
    rw [(bounds j).stmt_eq] at hj
    exact hj
  have hMono :
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          (¬ MultiHopChainedNarrowMirrorHolds hops (fun i => (bounds i).spec) kA
              out.1.1 out.1.2.1.1 (fun i => hopOut i (out.1.1, out.1.2.1.2)) (rootI out.1) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] ≤
      prob (fun out l =>
          (∀ i : Fin (m + 1),
            (bounds i).spec.OuterAccepts (out.1.2.1.1 i) (hopOut i (out.1.1, out.1.2.1.2)) l) ∧
          out.2 = true ∧
          ((∃ j : Fin (m + 1),
              ¬ (bounds j).spec.OuterStmt (out.1.2.1.1 j) (hopOut j (out.1.1, out.1.2.1.2))) ∨
            BadI (rootI out.1) l))
        (multiHopJointExp setupAV (fun i => (bounds i).spec) adv hopOut verI rootI) [] :=
    prob_mono (fun out l ⟨hAcc, hOkI, hOr⟩ =>
      ⟨hAcc, hOkI, hOr.imp (hNotChain _ _ _ _) id⟩) _ _
  have hU := prob_multiHopJoint_union_le
    setupAV (fun i => (bounds i).spec) adv hopOut verI rootI BadI
  exact (hMono.trans hU).trans (add_le_add hOuterSum hInnerProb)

/-- **Master Inner-Agnostic Arbitrary `(m + 1)`-Hop Transparent Composition Combinator:**
composes any `m + 1` transparent constructive narrow hops satisfying `ValidMultiHopSchedule hops`
with any 123-bit inner two-key PCD bound (`InnerPcd123Bound`) over ONE shared `ByteAns` random
oracle, enforcing explicit hop claim-chaining (`MultiHopChainedNarrowMirrorHolds`) and delivering
`workO / 2^124 + workI / 2^123 + ∑ κ` (`≤ 123`-bit sum / `≤ 122`-bit max + `∑ κ`) with ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem multiHop_transparent_outer_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / 2 ^ 124 := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_124_of_transparent (hTrans j) ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (multiHop_prob_union_of_perHop hops bounds kA
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have ⟨h123, h122⟩ := outer124_add_aggr123_le (wA := workI) hWorkO_nn (Nat.cast_nonneg _)
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

/-- **Master Inner-Agnostic Arbitrary `(m + 1)`-Hop Heterogeneous Composition Combinator:**
composes ANY `m + 1` constructive narrow hops satisfying `ValidMultiHopSchedule hops` (pinned
multi-arity intermediate hops + terminal transparent or pinned-VK `--stark-zk` hop) with any
123-bit inner two-key PCD bound (`InnerPcd123Bound`) over ONE shared `ByteAns` random oracle,
enforcing explicit hop claim-chaining (`MultiHopChainedNarrowMirrorHolds`) and delivering
`workO / 2^123.7 + workI / 2^123 + ∑ κ` (`≤ 123`-bit sum / `≤ 122`-bit max + `∑ κ`) with ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem multiHop_heterogeneous_outer_pcd_compose
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    {progA : Aiur.Modules.Program Fp}
    {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
    {kV : Key} {TV : FixedTrace Goldilocks} {sysV : System Goldilocks Digest}
    {idxV rowCap : Nat}
    {AggrRel : Aiur.Modules.Prepared progA → (ByteArray → List (Aiur.SourceValue Fp)) →
      (List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop) →
      ByteNode → List ByteNode → Prop}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hInner : InnerPcd123Bound kA TA sysA kV TV sysV idxV rowCap AggrRel InnerFails) :
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap AggrRel
      InnerFails := by
  obtain ⟨vA, hvA, vV, hvV, hpcd⟩ := hInner
  let bounds : (i : Fin (m + 1)) → ConstructiveNarrowHop.Bound (hops i) :=
    fun i => Classical.choice (ConstructiveNarrowHop.toBound (hops i))
  let specs : (i : Fin (m + 1)) → ThreeStageOuterSpec Digest (hops i).AttO :=
    fun i => (bounds i).spec
  refine ⟨hSched, specs, vA, hvA, vV, hvV,
    fun i => ⟨(bounds i).setupQ_eq, (bounds i).verifyQ_eq, (bounds i).stmt_eq⟩, ?_⟩
  intro preparedA argsOf execChildren children calls R Class κ hK A adv Q WO hQ hWO hopOut rootI
    hCl WI hWI d NS NTO NVO Q_in W_in workHop workO workI
  have hNTO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundSetupO) = NTO :=
    Finset.sum_congr rfl fun i _ => (bounds i).setupQ_eq
  have hNVO_eq : (∑ i : Fin (m + 1), (specs i).queryBoundVerifyO) = NVO :=
    Finset.sum_congr rfl fun i _ => (bounds i).verifyQ_eq
  have hInnerLB :
      LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W_in
        (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
        (multiHopInnerAdv specs adv hopOut) rootI := by
    have hL := multiHopInnerAdv_loadBounded specs (aiurProfile kA) (aiurProfile kV) hWI hopOut rootI
    simpa only [W_in, hNTO_eq, hNVO_eq] using hL
  have hInnerQB : ∀ k, (multiHopInnerAdv specs adv hopOut k).QueryBound Q_in := by
    intro k
    have hB := multiHopInnerAdv_queryBound specs hQ hopOut k
    simpa only [Q_in, hNTO_eq, hNVO_eq] using hB
  obtain ⟨Valid, ch, hV, hG, hVm, hInnerProb⟩ :=
    hpcd preparedA argsOf execChildren children calls Class κ hK
      (((Fin (m + 1) → Digest) × A) × (Fin (m + 1) → Bool))
      (multiHopInnerAdv specs adv hopOut) Q_in hInnerQB rootI hCl W_in hInnerLB d
  refine ⟨Valid, ch, hV, hG, hVm, ?_⟩
  have hNS_QB :
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV).QueryBound NS :=
    queryBound_pairSetup
      (queryBound_keygenRootComp .v6Batch (sysA.withFixedCommit default) TA)
      (queryBound_keygenRootComp .v6Batch (sysV.withFixedCommit default) TV)
  have hPerHop : ∀ j : Fin (m + 1),
      prob (fun out l =>
          (bounds j).spec.OuterAccepts out.1.1 (hopOut j out.1.2) l ∧
          ¬ (bounds j).spec.OuterStmt out.1.1 (hopOut j out.1.2))
        (byteExperiment (bounds j).spec.verifyO
          ((bounds j).spec.setupO.bind fun kj =>
            (multiHopOuterAdv j
              (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
              specs adv ((bounds j).spec.vkBytesO kj)).bind fun ka => .pure (kj, ka))
          (fun p => (bounds j).spec.attemptO p.1 (hopOut j p.2))) [] ≤
      workHop j / (2 : ℝ) ^ (123.7 : ℝ) := by
    intro j
    have hRestEq :
        (∑ i : Fin m, (specs (j.succAbove i)).queryBoundSetupO) =
          ∑ i : Fin m, (hops (j.succAbove i)).setupQueries :=
      Finset.sum_congr rfl fun i _ => (bounds (j.succAbove i)).setupQ_eq
    have hQ_j := multiHopOuterAdv_queryBound j hNS_QB specs hQ
    have hW_j := multiHopOuterAdv_queryCost_narrowOuterHopLoad j hNS_QB specs hWO
    rw [hRestEq] at hQ_j hW_j
    have hB := (bounds j).sound_123_7 ((Digest × Digest) × A)
      (multiHopOuterAdv j
        (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) specs adv)
      (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)
      ((NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO)
      hQ_j hW_j (hopOut j)
    have hSumJ : (hops j).setupQueries + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries = NTO :=
      (Fin.sum_univ_succAbove (fun i => (hops i).setupQueries) j).symm
    have hWorkEq :
        ((hops j).setupQueries +
            (NS + (∑ i : Fin m, (hops (j.succAbove i)).setupQueries) + Q)) +
          (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) =
        (NTO + NS + Q) + (hops j).verifyQueries +
          (if (hops j).isTransparent then
            (NS + ∑ i : Fin m, (hops (j.succAbove i)).setupQueries) * 2 + WO
          else 0) := by
      omega
    simpa only [workHop, hWorkEq] using hB
  have hUnion := (multiHop_prob_union_of_perHop hops bounds kA
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    adv hopOut R.verifier rootI (InnerFails ch · d ·) hPerHop hInnerProb).trans_eq
    (add_assoc _ _ _).symm
  have hWorkO_nn : 0 ≤ workO := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have h123 : workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 ≤ (workO + workI) / 2 ^ 123 :=
    outer123_7_add_aggr123_le hWorkO_nn
  have h122 : (workO + workI) / (2 : ℝ) ^ 123 ≤ max workO workI / 2 ^ 122 :=
    outer123_add_aggr123_le.2
  have hSum123 := hUnion.trans (add_le_add h123 le_rfl)
  exact ⟨hUnion, hSum123, hSum123.trans (add_le_add h122 le_rfl)⟩

private theorem finalHop_singleZkPinnedVk_accepts
    (finalHop : NarrowSingleZkPinnedVkHop) :
    ∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true :=
  let ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_singleZkPinnedVk finalHop
  ⟨Pf, hP, hv⟩

private theorem finalHop_mixedStrictZkPinnedVk_accepts
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    ∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true :=
  let ⟨Pf, hP, hv, _⟩ := ConstructiveNarrowHop.toBound_mixedStrictZkPinnedVk finalHop
  ⟨Pf, hP, hv⟩

section MultiHopAllShapes

variable (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
  {vkA : ByteArray} {kA : Key} {TA : FixedTrace Goldilocks} {sysA : System Goldilocks Digest}
  (hdecA : decodeKey vkA = some kA)
  (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
  (hsA : kA.toPinnedSystem = some sysA)
  {rowCap : Nat}
  {bytes : ByteArray} {equations : Lean.Json} {roots : List String}
  {noInlineAddrs : List IxCC.Ixon.Address} {limits : Ix.Kernel.Admission.Limits}
  {frontOpts : FrontOptions} {fr : Front}
  (hFrontDrv : frontCertified bytes equations roots noInlineAddrs limits frontOpts = .ok fr)
  {env? : Option IxCC.Ixon.V3.Env} {rootIdx : Nat} {sched : CircuitSchedule}
  {compression : CompressionOptions} {fuelErase : Bool} {fuelEraseMin : Nat}
  {deadFieldErase constFold partialEvalTargeted : Bool} {l : TypedLinked}
  (hLinkDrv : linkTypedWithEnv env? fr.levels.src fr.levels.fir rootIdx sched
    false false false compression fuelErase fuelEraseMin deadFieldErase
    constFold partialEvalTargeted true true false profileRows = .ok l)
  (hStrict : (evaluateCertifiedCutoverChecks l fuelEraseMin false rootIdx (some fr)
      none IxCC.AiurBackend.CertifiedBuild.expectedCertifiedRootName constFold true).strictOk = true)
  {manifestRoot : IxCC.Src.CId} {transCIds : PureVerifyCIds}
  (hBind : checkTranslatorBinding fr.levels fr.input.env rootIdx manifestRoot transCIds = true)
  (hRunTrans : ∀ (p : IxCCAiur.IxVM.VerifyParams) (d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15 : Nat),
    ∃ k, IxCC.Src.run fr.levels.src k manifestRoot
      [encVerifyParams transCIds p,
       .lit d0, .lit d1, .lit d2, .lit d3, .lit d4, .lit d5, .lit d6, .lit d7, .lit d8, .lit d9, .lit d10, .lit d11, .lit d12, .lit d13, .lit d14, .lit d15] =
      .ok (.lit (IxCCAiur.IxVM.verify p d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 d14 d15)))
  {bindSlope bindSlack maxDepth : Nat}
  (c23 : CertifiedBindings23Cert (functionsOnly l.firWork) l.lowered.cert l.bigNatPlan
    l.prepared.environment.source bindSlope bindSlack maxDepth)
  (hBindFids : ∀ fid ∈ l.boundFunIds, fid ∈ c23.bindings23.map Prod.fst)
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
  (hrootV : rootChecksFields16B certV (callableIndexFast (certBytecodeOf certV exV)) idxV = true)
  (hpinV : checkCompiledIxVMKeyPin certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV = true)
  (hDepthCap :
    groupedCallDepth rowCap
      certV.compiled.inlined.program.functions.length
      certV.compiled.inlined.maxExpandDepth ≤ maxDepth)
  (hHfuel :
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
  (s₀ : Digest)

include hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
  hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀


/-! ## Section 2: Shape-16 `Catalog` (`.ixc`) × Production Aggregators (30 Multi-Hop Headlines) -/

section Catalog

variable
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

include hWf hStep

/-! ### Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

private theorem multihop_transparent_core_handwritten_aggr_catalog
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-16 `Catalog` (`.ixc`) ×
Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_catalog
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_catalog
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hops hSched

/-! ### Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

private theorem multihop_transparent_core_fixed_ixvm_aggr_catalog
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-16 `Catalog` (`.ixc`) ×
Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_catalog_VSet_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_catalog
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_catalog
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-16 `Catalog` (`.ixc`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCatalogVSetFails hΩ sem batchClaim ValidElem kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidElem := ValidElem) hWf hStep hprog hops hSched

end FixedIxvm

end Catalog


/-! ## Section 3: Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Aggregators (30 Multi-Hop Headlines) -/

section DynamicLink

variable
  {accepts : Ix.DynamicLink.TraceRelation}
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  (hDLTrace : ∀ s : Ix.DynamicLink.DynamicLinkStatement,
    sem.DynamicLinkValid s →
    accepts s.circuit.vkDigest s.circuit.entryIdx s.expectedMultiStarkClaim)

include hDLTrace

/-! ### Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

private theorem multihop_transparent_core_handwritten_aggr_dynamicLink
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) ×
Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_dynamicLink
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_dynamicLink
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hops hSched

/-! ### Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

private theorem multihop_transparent_core_fixed_ixvm_aggr_dynamicLink
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) ×
Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_dynamicLink_bits_123_strict_withCap hΩ
      (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_dynamicLink
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_dynamicLink
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-17 `DynamicLink` (DLCs: `EvalSound → R x y` & `PropSound → P x`) × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdDynamicLinkVSetFails hΩ accepts sem batchClaim kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (accepts := accepts) (sem := sem) (batchClaim := batchClaim) hDLTrace hprog hops hSched

end FixedIxvm

end DynamicLink


/-! ## Section 4: Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Aggregators (30 Multi-Hop Headlines) -/

section LinkedCheckEnv

variable
  {sem : _root_.Aggr.AggrSemantics _root_.Address _root_.Address Ix.DynamicLink.EvalAssumption
    _root_.Address Ix.Cert.MultiStark.K Ix.DynamicLink.DynamicLinkStatement
    Ix.DynamicLink.LinkedCircuitEntry}
  {batchClaim : Nat → _root_.Aggr.ValidatorMode _root_.Address → (_root_.Address → Prop) →
    (_root_.Address → Prop) → (_root_.Address → Prop) →
    (Ix.DynamicLink.EvalAssumption → Prop) → Prop}
  {ValidLinked : _root_.Address → (_root_.Address → Prop) →
    (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
  (hWf : WellFounded (fun y x => sem.Dep x y))
  (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
    (∀ y, sem.Dep x y → ValidLinked b Ax Linked y) → ValidLinked b Ax Linked x)

include hWf hStep

/-! ### Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

private theorem multihop_transparent_core_handwritten_aggr_linkedCheckEnv
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` ×
Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_linkedCheckEnv
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_linkedCheckEnv
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hops hSched

/-! ### Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

private theorem multihop_transparent_core_fixed_ixvm_aggr_linkedCheckEnv
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` ×
Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_linkedCheckEnv_bits_123_strict_withCap hΩ
      (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_linkedCheckEnv
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_linkedCheckEnv
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (Shape-18 Mode 1 / Mode 3a `LinkedCheckEnv` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdLinkedCheckEnvVSetFails hΩ sem batchClaim ValidLinked kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    (sem := sem) (batchClaim := batchClaim) (ValidLinked := ValidLinked) hWf hStep hprog hops hSched

end FixedIxvm

end LinkedCheckEnv


/-! ## Section 5: `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Aggregators (30 Multi-Hop Headlines) -/

section ShardedTopo

variable
  (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
  (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
  (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
  (Dep : _root_.Address → _root_.Address → Prop)

/-! ### `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`) -/

private theorem multihop_transparent_core_handwritten_aggr_sharded_topoOrdered
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` ×
Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_handwritten_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_sharded_topoOrdered
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  multihop_transparent_core_handwritten_aggr_sharded_topoOrdered
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Handwritten Aggregator (`MultiStark.aggregateProgram`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.AggregateProgramAstPinned _root_.MultiStark.aggregateProgram = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun preparedA argsOf execChildren =>
        Ix.Cert.Aggr.RecursionPcdKinds.AggrWitnessedRel preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hops hSched

/-! ### `TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`) -/

section FixedIxvm

variable {progA : Aiur.Modules.Program Fp}
  (hprog : _root_.MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV = .ok progA)
include hprog

private theorem multihop_transparent_core_fixed_ixvm_aggr_sharded_topoOrdered
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops)
    (hTrans : ∀ i, (hops i).isTransparent = true) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_transparent_outer_pcd_compose hops hSched hTrans hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Heterogeneous (Transparent + Pinned-VK `--stark-zk`,
Options B & C) Constructive Bridge-Free `LeanTiling2V1` 3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` ×
Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO `OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (hops : Fin (m + 1) → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) := by
  obtain ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV, -, -, hInner⟩ :=
    compiled_ixvm_driver_fixed_ixvm_aggr_sharded_topoOrdered_VSet_bits_123_strict_withCap hΩ
      cfg view hashedBlobs refs b₀ entries Dep
      hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
      hprog hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
  exact ⟨hMod, hAstA, hAstRec, hpinF, hclV, hchkV,
    multiHop_heterogeneous_outer_pcd_compose hops hSched hInner⟩

/-- **Arbitrary `(m + 1)`-Hop Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_sharded_topoOrdered
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  multihop_transparent_core_fixed_ixvm_aggr_sharded_topoOrdered
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
    (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _)
      (fun i => Fin.lastCases (by simp [Fin.snoc_last]; rfl) (fun j => by simp [Fin.snoc_castSucc]; rfl) i)

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  And.intro (finalHop_singleZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
      (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **Arbitrary `(m + 1)`-Hop Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits):** ZERO
`OuterTiling2*MirrorBridge` hypothesis. -/
theorem compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    {m : ℕ} (interHops : Fin m → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  And.intro (finalHop_mixedStrictZkPinnedVk_accepts finalHop)
    (compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
      hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog
      (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop))
      (validMultiHopSchedule_snoc _ (fun _ => rfl) _))

/-- **4-Hop (`compactFourHops = 4`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 3 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **4-Hop (`compactFourHops = 4`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin compactFourHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 3) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 3) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hSched

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Transparent Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictTransparentHop) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopTransparentOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictTransparent finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option C (`SingleCircuit`, unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowSinglePinnedHop)
    (finalHop : NarrowSingleZkPinnedVkHop) :
    (∃ Pf, outerProfile true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .singlePinnedMultiArity (interHops i)) (.singleZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Pinned-VK Hiding `--stark-zk` Option B (`MixedCompact`, strict unguarded) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (interHops : Fin 7 → NarrowMixedStrictPinnedHop)
    (finalHop : NarrowMixedStrictZkPinnedVkHop) :
    (∃ Pf, outerProfileStrict true finalHop.profile = some Pf ∧
      Pf.verifyCompactZkBytes finalHop.vkBytes finalHop.claims finalHop.proof = true) ∧
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) (Fin.snoc (fun i => .mixedStrictPinnedMultiArity (interHops i)) (.mixedStrictZkPinnedVk finalHop)) kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog interHops finalHop

/-- **8-Hop (`maxAiurHops = 8`, `MAX_AIUR_HOPS`) Heterogeneous (Transparent + Pinned-VK `--stark-zk`, Options B & C) Constructive Bridge-Free `LeanTiling2V1`
3-Stage E2E (`TopoShardOrdered` Sharded `CheckEnv` / `CompiledLeaf` × Production Fixed-Leaf-VK Handwritten Aggregator (`MultiStark.FixedIxvmKey.aggregateProgramWithIxvmKeyPure vkV`), `122` to `123` bits).** -/
theorem compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    (hops : Fin maxAiurHops → ConstructiveNarrowHop)
    (hSched : ValidMultiHopSchedule (m := 7) hops) :
    Nonempty (Aiur.Optimized.ModulesArtifact l.prepared) ∧
    Ix.Cert.Aggr.FixedIxvmAggregateProgramAstPinned progA = true ∧
    Ix.Cert.MultiStarkRefinement.RecursionVerifierAstPinned _root_.MultiStark.recursionProgram = true ∧
    let TV := FixedTables.fixedTrace sysV (fixedSourceOf ZMod.val (certBytecodeOf certV exV)).fixedTables
    IxVMKeyPinFacts certV exV pkgBytesV vkV srcBytesV pinnedPkgV pinnedVkV ∧
    ConsumerKeyCheck.ixvmClaimLengthV7 ≤ max 3 (Pinned.maxLookupLen kV) ∧
    (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true ∧
    MultiHopHeterogeneousOuterPcdConclusion (m := 7) hops kA TA sysA kV TV sysV idxV rowCap
      (fun (preparedA : Aiur.Modules.Prepared progA) argsOf execChildren =>
        Ix.Cert.Aggr.MultiStarkAggrPcd.AggrWitnessedRelFor preparedA argsOf execChildren kA kV)
      (PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries Dep kA kV idxV) :=
  compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap
    hΩ hdecA hchkA hsA hFrontDrv hLinkDrv hStrict hBind hRunTrans c23 hBindFids
    hbV hexV hkV hsV hdecV hfixedV hrootV hpinV hDepthCap hHfuel s₀
    cfg view hashedBlobs refs b₀ entries Dep hprog hops hSched

end FixedIxvm

end ShardedTopo

end MultiHopAllShapes


/-! ## Section 6: Mechanical Axiom Audit Fences -/

section AxiomFences

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.multiHop_transparent_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHop_transparent_outer_pcd_compose

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.multiHop_heterogeneous_outer_pcd_compose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHop_heterogeneous_outer_pcd_compose

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_catalog_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_dynamicLink_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_linkedCheckEnv_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_handwritten_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_multihop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_4hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_single_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_tiling2_mixed_strict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_single_pinnedVk_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_zk_tiling2_mixed_pinnedVkStrict_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

/-- info: 'Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E.compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compiled_ixvm_8hop_heterogeneous_narrow_constructive_fixed_ixvm_aggr_sharded_topoOrdered_vset_e2e_bits_123_strict_withCap

end AxiomFences


end Refine.EndToEnd.ConstructiveMultiHopAllShapesE2E
