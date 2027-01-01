import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterE2E
import IxCCAiur.Compression.Refine.EndToEnd.ShippedCompressWrapMultiHopE2E

/-!
# Outer-to-Inner Knowledge Extraction Core, Step Witness Relations, & Multi-Hop Unchaining
(`Refine.EndToEnd.CompiledIxVMOuterExtract.CoreAndSteps`)

Core node types (`OuterExtractNode`, `MultiHopExtractNode`), outer-only `RomVerifier`s,
unconditional acceptance bridges, the `ChildKnowledgeAfter` depth-induction extraction engine,
cryptographically tight step witness relations, key/hop binding (`InnerAggrKeyBound`,
`ShippedHopsBindPins`), inner-tree projections, and inductive `(m + 1)`-hop unchaining.

Split from `CompiledIxVMOuterExtract.lean` (Sections 1–2 plus shared key-root helpers).
-/

set_option autoImplicit false

namespace Refine.EndToEnd.CompiledIxVMOuterExtract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleSound
open Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed Cryptix.CertiFRI.P3.CompactZkTransfer
open Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch
   compactSingleOf decodeKey_encodeKey)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStarkRefinement
  (packDigest8V05 addressV05_blake3Pure_size packDigest8V05_inj certifri_blake3_eq_address_blake3Pure)
open WireBridge (digest8OfWords)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor claimFp batchClaimsFp callableIndexFast)
open Ix.Cert.Aggr.Recursion Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd (AggrWitnessedRelFor)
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
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer
  (RecursionEntryMirrorLenient OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.EndToEnd.CompiledIxVMAggrE2E
open Refine.EndToEnd.CompiledIxVMOuterE2E
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops maxAiurHops)
open Refine.EndToEnd.CompressWrapMultiHopE2E
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E


universe u

/-! ## Section 1: Unified Outer-to-Inner Nodes, Outer-Only `RomVerifier`, Acceptance Bridges, & Extraction Core -/

section CoreNodes

/-- Unified node type for single-hop outer-to-inner recursive extraction:
- `.outer ko cp`: the **single outer STARK proof** `(claims, compactProof)` verified in the ROM
  against outer fixed-trace root `ko` (the ONLY proof output by the adversary);
- `.inner bn`: an **extracted inner aggregation or compiled-IxVM proof** `bn : ByteNode`
  (NEVER output by the adversary; extracted by `ChildKnowledgeAfter`). -/
inductive OuterExtractNode where
  | outer (ko : Digest) (cp : ByteArray × ByteArray)
  | inner (bn : ByteNode)

/-- Unified node type for `(m + 1)`-hop (`1..=8` or arbitrary `m + 1`) outer-to-inner recursive
extraction:
- `.finalHop ko cp`: the **single final outer STARK proof** at hop `Fin.last m` (verified in the
  ROM — the ONLY proof output by the adversary);
- `.midHop idx bn`: an **extracted intermediate hop proof** `bn : ByteNode = (kb, cb, pb)` at hop
  `idx : Fin m` (counting `m - 1` down to `0` — NEVER output by the adversary);
- `.inner bn`: an **extracted inner aggregation or compiled-IxVM proof** `bn : ByteNode`
  (starting at the extracted inner aggregation root at depth `m + 1`, down to compiled-IxVM leaves
  at depth `≤ (m + 1) + d` — NEVER output by the adversary). -/
inductive MultiHopExtractNode (m : ℕ) where
  | finalHop (ko : Digest) (cp : ByteArray × ByteArray)
  | midHop (idx : Fin m) (bn : ByteNode)
  | inner (bn : ByteNode)

/-- Outer-only `RomVerifier` on `OuterExtractNode`: runs **ONLY** the outer STARK verifier
`specO.verifyO` on `.outer ko cp` (zero inner verifier queries). -/
def outerOnlyRomVerifier {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO) :
    RomVerifier ByteAns OuterExtractNode where
  verdict G
    | .outer ko cp => V G (specO.attemptO ko cp)
    | .inner _ => false
  verifyM
    | .outer ko cp => specO.verifyO (specO.attemptO ko cp)
    | .inner _ => .pure false
  queries := specO.queryBoundVerifyO
  run_eq n G := by
    cases n with
    | outer ko cp => exact hvO.run_eq (specO.attemptO ko cp) G
    | inner _ => rfl
  queryBound n := by
    cases n with
    | outer ko cp => exact hvO.queryBound (specO.attemptO ko cp)
    | inner _ => exact queryBound_pure false _

/-- Final-hop-only `RomVerifier` on `MultiHopExtractNode m`: runs **ONLY** the final outer STARK
verifier `specFinal.verifyO` on `.finalHop ko cp` (zero intermediate hop or inner verifier runs). -/
def multiHopFinalOnlyRomVerifier (m : ℕ) {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO) :
    RomVerifier ByteAns (MultiHopExtractNode m) where
  verdict G
    | .finalHop ko cp => V G (specFinal.attemptO ko cp)
    | .midHop _ _ => false
    | .inner _ => false
  verifyM
    | .finalHop ko cp => specFinal.verifyO (specFinal.attemptO ko cp)
    | .midHop _ _ => .pure false
    | .inner _ => .pure false
  queries := specFinal.queryBoundVerifyO
  run_eq n G := by
    cases n with
    | finalHop ko cp => exact hvFinal.run_eq (specFinal.attemptO ko cp) G
    | midHop _ _ => rfl
    | inner _ => rfl
  queryBound n := by
    cases n with
    | finalHop ko cp => exact hvFinal.queryBound (specFinal.attemptO ko cp)
    | midHop _ _ => exact queryBound_pure false _
    | inner _ => exact queryBound_pure false _

/-- Single-hop outer-only `RecSystem` whose verifier is `outerOnlyRomVerifier` and whose root
validity `Good` on `.outer ko cp` is `specO.OuterStmt ko cp`. -/
def outerExtractRecSystem {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (children : Log ByteAns → OuterExtractNode → List OuterExtractNode)
    (calls : Log ByteAns → OuterExtractNode → OuterExtractNode → Log ByteAns) :
    RecSystem ByteAns OuterExtractNode where
  verifier := outerOnlyRomVerifier specO hvO
  Good _ n := match n with
    | .outer ko cp => specO.OuterStmt ko cp
    | .inner _ => False
  children := children
  calls := calls

/-- Multi-hop final-only `RecSystem` whose verifier is `multiHopFinalOnlyRomVerifier` and whose
root validity `Good` on `.finalHop ko cp` is `specFinal.OuterStmt ko cp`. -/
def multiHopExtractRecSystem (m : ℕ) {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO)
    (children : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (calls : Log ByteAns → MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns) :
    RecSystem ByteAns (MultiHopExtractNode m) where
  verifier := multiHopFinalOnlyRomVerifier m specFinal hvFinal
  Good _ n := match n with
    | .finalHop ko cp => specFinal.OuterStmt ko cp
    | .midHop _ _ => False
    | .inner _ => False
  children := children
  calls := calls

/-- Exact definitional identity: running `experiment` on `outerOnlyRomVerifier` with root
`fun p => .outer p.1 (output p.2)` is identical to `byteExperiment` of the outer STARK alone. -/
theorem experiment_outerOnly_eq_byteExperiment {AttO A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray) :
    experiment (outerOnlyRomVerifier specO hvO)
      (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
      (fun p => .outer p.1 (output p.2)) =
    byteExperiment specO.verifyO
      (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
      (fun p => specO.attemptO p.1 (output p.2)) := by
  rfl

/-- Exact definitional identity: running `experiment` on `multiHopFinalOnlyRomVerifier` with root
`fun p => .finalHop p.1 (output p.2)` is identical to `byteExperiment` of the final outer hop
STARK alone. -/
theorem experiment_multiHopFinalOnly_eq_byteExperiment (m : ℕ) {AttO A : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier V specFinal.queryBoundVerifyO specFinal.verifyO)
    (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray) :
    experiment (multiHopFinalOnlyRomVerifier m specFinal hvFinal)
      (afterSetup specFinal.setupO (fun ko => adv (specFinal.vkBytesO ko)))
      (fun p => .finalHop p.1 (output p.2)) =
    byteExperiment specFinal.verifyO
      (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
      (fun p => specFinal.attemptO p.1 (output p.2)) := by
  rfl

end CoreNodes

section AcceptanceBridges

/-- **Unconditional transparent outer acceptance bridge (`OuterAccepts → out.2 = true`):**
on every outcome of the transparent imported outer `byteExperiment`, if `verifyCompactSingleBytesOf`
accepts against some oracle `G` agreeing with the final log `l`, then the executable verifier
returned `out.2 = true`. -/
theorem outerTransparent_outcome_accepts_implies_true
    {Pf : Profile} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith kO d)) = some (keyWith kO d))
    (hsys : ∀ d, (keyWith kO d).toSystem = some (sysO.withFixedCommit d))
    {verifyM : Digest × Cryptix.CertiFRI.Exec.Stark.SAttemptPruned Goldilocks GoldilocksExt3 Digest →
      OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) verifyM)
    {A : Type} (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray)
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      (byteExperiment verifyM
        ((keygenRoot sysO TO).bind fun ko =>
          (adv (encodeKey (keyWith kO ko))).bind fun a => .pure (ko, a))
        (fun p => (p.1, compactSingleOf (keyWith kO default).compactShape (output p.2).1
          (output p.2).2)))
      [] out l)
    (hAcc : ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith kO out.1.1))
        (output out.1.2).1 (output out.1.2).2 = true) :
    out.2 = true := by
  obtain ⟨G, hG, hVer⟩ := hAcc
  unfold byteExperiment at hout
  obtain ⟨⟨ko, a⟩, l₁, hAdv, hRest⟩ := outcome_bind.mp hout
  obtain ⟨ok, l₂, hRun, hPure⟩ := outcome_bind.mp hRest
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hPure
  obtain ⟨ko', l₀, hKey, hAdv2⟩ := outcome_bind.mp hAdv
  obtain ⟨a', lₐ, hAdvRun, hPureA⟩ := outcome_bind.mp hAdv2
  obtain ⟨hPair, rfl⟩ := outcome_pure.mp hPureA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hG₀ : ∀ x y, l₀.dlookup x = some y → G x = y :=
    fun x y hxy => hG x y (dlookup_of_prefix hxy (hAdvRun.prefix.trans hRun.prefix))
  have hRoot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF GoldilocksExt3.starkModel sysO TO) = ko := by
    have hrun := hKey.run_eq hG₀
    rw [keygenRoot, run_merkleRootComp, funHasher_byteIface] at hrun
    exact hrun
  have hCheck := (fixedSingleCheckOf_of_verifyCompactSingleBytesOf Pf kO sysO TO hdec hsys hRoot hVer).1
  have hRunEq := hRun.run_eq hG
  rw [hvO.run_eq] at hRunEq
  exact hRunEq.symm.trans hCheck

/-- **Unconditional hiding (`--stark-zk`) outer acceptance bridge (`OuterAccepts → out.2 = true`):**
on every outcome of the hiding imported outer `byteExperiment`, if `verifyCompactZkBytesOf`
accepts against some oracle `G` agreeing with the final log `l`, then the executable verifier
returned `out.2 = true`. -/
theorem outerZk_outcome_accepts_implies_true
    {Pf : Profile} {kO : ZkKey} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hw : kO.key.wireOk = true) (hrw : kO.randomizerWidth < 65536)
    (hml : kO.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith kO default).check = true)
    (hsys : ∀ d, (KeygenZk.zkKeyWith kO d).toSystem = some (sysO.withFixedCommit d))
    {verifyM : Digest × ZkSingleAttempt → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf kO sysO TO)
      (fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries 1) verifyM)
    {A : Type} (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray)
    {out : (Digest × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      (byteExperiment verifyM
        ((keygenRootZk sysO TO).bind fun ko =>
          (adv (encodeZkKey (KeygenZk.zkKeyWith kO ko))).bind fun a => .pure (ko, a))
        (fun p => (p.1, compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape
          (output p.2).1 (output p.2).2)))
      [] out l)
    (hAcc : ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      Pf.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith kO out.1.1))
        (output out.1.2).1 (output out.1.2).2 = true) :
    out.2 = true := by
  obtain ⟨G, hG, hVer⟩ := hAcc
  unfold byteExperiment at hout
  obtain ⟨⟨ko, a⟩, l₁, hAdv, hRest⟩ := outcome_bind.mp hout
  obtain ⟨ok, l₂, hRun, hPure⟩ := outcome_bind.mp hRest
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hPure
  obtain ⟨ko', l₀, hKey, hAdv2⟩ := outcome_bind.mp hAdv
  obtain ⟨a', lₐ, hAdvRun, hPureA⟩ := outcome_bind.mp hAdv2
  obtain ⟨hPair, rfl⟩ := outcome_pure.mp hPureA
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hPair
  have hG₀ : ∀ x y, l₀.dlookup x = some y → G x = y :=
    fun x y hxy => hG x y (dlookup_of_prefix hxy (hAdvRun.prefix.trans hRun.prefix))
  have hRoot : Merkle.root (zkBaseHasherOf .v6ZkBatch G) (fixedTreeZkB sysO TO) = ko := by
    have hrun := hKey.run_eq hG₀
    rw [keygenRootZk, run_merkleRootComp, funHasher_byteIfaceZ] at hrun
    exact hrun
  have hdec : ∀ d, decodeZkKey (encodeZkKey (KeygenZk.zkKeyWith kO d)) =
      some (KeygenZk.zkKeyWith kO d) :=
    decodeZkKey_zkKeyWith hw hrw hml hck
  have hSingle := verifyBytesZkSingleOf_zkOutput
    (key' := KeygenZk.zkKeyWith kO default) (hdec ko)
    (compactZkToSingleBytes_zkKeyWith kO ko) (fun _ : Unit => output a) () hVer
  have hzo : zkSingleOf
      (zkOutput (KeygenZk.zkKeyWith kO default) (fun _ : Unit => output a) ()).1
      (zkOutput (KeygenZk.zkKeyWith kO default) (fun _ : Unit => output a) ()).2 =
      compactZkSingleOf (KeygenZk.zkKeyWith kO default).compactShape (output a).1 (output a).2 :=
    zkSingleOf_zkOutput _ _ ()
  have hCheck := (fixedSingleCheckZkOf_of_verifyBytesZkSingleOf Pf kO sysO TO hdec hsys hRoot hSingle).1
  rw [hzo] at hCheck
  have hRunEq := hRun.run_eq hG
  rw [hvO.run_eq] at hRunEq
  exact hRunEq.symm.trans hCheck

end AcceptanceBridges

section CoreExtractionEngine

/-- **Generic Single-Final-Proof Outer-to-Inner `ChildKnowledgeAfter` Extraction Engine:**
Given ANY outer-only `RecSystem ByteAns Node` whose adversary outputs ONLY the single final outer
STARK proof `rootO`, outer ROM soundness error `errO`, the acceptance bridge `OuterAcc → r.2 = true`,
and standard `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter`, produces a leaf-pruned tree extractor
`(Valid, ch)` such that:
```
Pr[OuterAcc ∧ TreeFails Valid ch (rootO r.1) totalDepth l] ≤ errO + ∑ k : Fin totalDepth, κ k Q
```
with ZERO explicit `rootI` and ZERO intermediate hop proof outputs from the adversary, exposing
`Valid` directly to `TreeFails` so inner root validity (`Valid l (.inner rootInner)`) is preserved! -/
theorem outer_extract_depth_core {K Node A : Type}
    {setup : OracleComp ByteAns K}
    {R : RecSystem ByteAns Node}
    {Class : AdversaryClass ByteAns K Node}
    {Leaf Holds LeafValid : Node → Prop}
    {Witnessed : Node → List Node → Prop}
    {κ : ℕ → ℕ → ℝ}
    (hCK : ChildKnowledgeAfter setup R Class Leaf Holds Witnessed κ)
    (hLeaf : ∀ n, Leaf n → Holds n → LeafValid n)
    (TreeFails : (Log ByteAns → Node → Prop) → (Log ByteAns → Node → List Node) →
      Node → ℕ → Log ByteAns → Prop)
    (totalDepth : ℕ)
    (hNotFails : ∀ (Valid : Log ByteAns → Node → Prop)
        (ch : Log ByteAns → Node → List Node) (l : Log ByteAns) (n₀ : Node),
      (∀ p n, p.length ≤ totalDepth → nodeAt ch l n₀ p = some n → Valid l n) →
      (∀ l' n, Valid l' n → Leaf n → LeafValid n) →
      (∀ l' n, Valid l' n → ¬ Leaf n → Witnessed n (ch l' n)) →
      (∀ l' n, Leaf n → ch l' n = []) →
      ¬ TreeFails Valid ch n₀ totalDepth l)
    (adv : K → OracleComp ByteAns A) {Q : ℕ} (hQ : ∀ k, (adv k).QueryBound Q)
    (rootO : K × A → Node) (hcl : Class A adv rootO)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop) {errO : ℝ}
    (hOuter : prob (fun r l => OuterAcc r l ∧ ¬ R.Good l (rootO r.1))
      (experiment R.verifier (afterSetup setup adv) rootO) [] ≤ errO)
    (hAccTrue : ∀ r l,
      Outcome (experiment R.verifier (afterSetup setup adv) rootO) [] r l →
      OuterAcc r l → r.2 = true) :
    ∃ (Valid : Log ByteAns → Node → Prop) (ch : Log ByteAns → Node → List Node),
      (∀ l n, Valid l n → ¬ Leaf n → Witnessed n (ch l n)) ∧
      (∀ l n, Accepts R.verifier l n → R.Good l n → ¬ Leaf n → ch l n = R.children l n) ∧
      (∀ l n, Leaf n → ch l n = []) ∧
      prob (fun r l => OuterAcc r l ∧ TreeFails Valid ch (rootO r.1) totalDepth l)
        (experiment R.verifier (afterSetup setup adv) rootO) [] ≤
        errO + ∑ k : Fin totalDepth, κ k Q := by
  obtain ⟨Valid, ch, hleaf, hwit, hgood, hlev⟩ := hCK A adv Q hQ rootO hcl
  refine ⟨Valid, pruneLeaves Leaf ch,
    fun l n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l n hv hL,
    fun l n hAcc hG hL => by rw [pruneLeaves_of_not_leaf hL]; exact (hgood l n hAcc hG).2,
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => OuterAcc r l ∧ ¬ R.Good l (rootO r.1))
    (E₂ := fun r l => ∃ k : Fin totalDepth, r.2 = true ∧ R.Good l (rootO r.1) ∧
      (∀ p : List ℕ, p.length ≤ k.1 → ∀ m, nodeAt ch l (rootO r.1) p = some m → Valid l m) ∧
      ∃ p : List ℕ, p.length = k.1 + 1 ∧ ∃ m, nodeAt ch l (rootO r.1) p = some m ∧
        ¬ Valid l m)
    fun r l hout ⟨hAcc, hF⟩ => ?_).trans
      (add_le_add hOuter (prob_exists_key_le _ _ _ fun k => hlev k.1))
  by_cases hG : R.Good l (rootO r.1)
  · refine Or.inr ?_
    have hTrue : r.2 = true := hAccTrue r l hout hAcc
    have hAccV : Accepts R.verifier l (rootO r.1) :=
      accepts_of_outcome (root_stays_after hout hTrue)
    by_contra hno
    have hall := valid_of_levels (children := ch) (Valid := Valid) (hgood l _ hAccV hG).1
      (d := totalDepth) fun k hk hk' => hno ⟨⟨k, hk⟩, hTrue, hG, hk'⟩
    exact hNotFails Valid (pruneLeaves Leaf ch) l (rootO r.1)
      (fun p n hp hm => hall p hp n (nodeAt_pruneLeaves hm))
      (fun l' n hv hV => hLeaf n hV (hleaf l' n hv hV))
      (fun l' n hv hL => by rw [pruneLeaves_of_not_leaf hL]; exact hwit l' n hv hL)
      (fun l' n hL => pruneLeaves_of_leaf hL)
      hF
  · exact Or.inl ⟨hAcc, hG⟩

/-- Monotonicity helper: `x / 2^124 ≤ x / 2^123.7 ≤ x / 2^123 ≤ x / 2^122` for `0 ≤ x`. -/
theorem outer_div_bits_chain {x : ℝ} (hx : 0 ≤ x) :
    x / (2 : ℝ) ^ (124 : ℕ) ≤ x / (2 : ℝ) ^ (123.7 : ℝ) ∧
    x / (2 : ℝ) ^ (123.7 : ℝ) ≤ x / (2 : ℝ) ^ (123 : ℕ) ∧
    x / (2 : ℝ) ^ (123 : ℕ) ≤ x / (2 : ℝ) ^ (122 : ℕ) := by
  have h1 : (2 : ℝ) ^ (123.7 : ℝ) ≤ (2 : ℝ) ^ (124 : ℕ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 124]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (2 : ℝ) ^ (123 : ℕ) ≤ (2 : ℝ) ^ (123.7 : ℝ) := by
    rw [← Real.rpow_natCast (2 : ℝ) 123]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h3 : (2 : ℝ) ^ (122 : ℕ) ≤ (2 : ℝ) ^ (123 : ℕ) := by norm_num
  exact ⟨div_le_div_of_nonneg_left hx (Real.rpow_pos_of_pos (by norm_num) _) h1,
    div_le_div_of_nonneg_left hx (by positivity) h2,
    div_le_div_of_nonneg_left hx (by positivity) h3⟩

/-- **Concrete-`κ` + Fixed-Budget (`2^60` / `2^80`) Arithmetic Corollary** for single-final-proof
outer-to-inner extraction at total depth `D` (`1 + d` for single-hop, `(m + 1) + d` for multi-hop):
under `∀ k : Fin D, κ k Q ≤ workO / 2^124`, the total failure probability is at most
`(1 + D) * (workO / 2^123)` (`≤ (1 + D) / 2^63` at `workO ≤ 2^60`, `≤ (1 + D) / 2^43` at
`workO ≤ 2^80`). -/
theorem outer_extract_concrete_kappa_123 {p workO : ℝ} {D : ℕ} {κ : ℕ → ℕ → ℝ} {Q : ℕ}
    (hp : p ≤ workO / 2 ^ 123 + ∑ k : Fin D, κ k Q)
    (hκ : ∀ k : Fin D, κ k Q ≤ workO / 2 ^ 124)
    (hwork : 0 ≤ workO) :
    p ≤ (1 + (D : ℝ)) * (workO / 2 ^ 123) ∧
    (workO ≤ 2 ^ 60 → p ≤ (1 + (D : ℝ)) / (2 : ℝ) ^ 63) ∧
    (workO ≤ 2 ^ 80 → p ≤ (1 + (D : ℝ)) / (2 : ℝ) ^ 43) :=
  compiled_ixvm_aggr_pcd_depth_concrete_kappa_123 hp hκ hwork

end CoreExtractionEngine

/-! ## Section 2: Cryptographically Tight Step Witness Relations, Projections, & Multi-Hop Unchaining -/

section StepWitnessRelations

/-- Uniqueness of `(a, b)` encoded in `batchClaimsFp pre` for `recursionEntryIndex`. -/
private theorem digestPair_eq_of_batchClaimsFp
    {a₁ b₁ a₂ b₂ : Digest8}
    (h : [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a₁ ++ List.ofFn b₁)] =
         [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a₂ ++ List.ofFn b₂)]) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  simp only [List.cons.injEq, true_and, and_true] at h
  have hlen : (List.ofFn a₁).length = (List.ofFn a₂).length := by simp
  obtain ⟨ha, hb⟩ := List.append_inj h hlen
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have hget := congrArg (fun l => l[i.val]?) ha
    fin_cases i <;> simpa using hget
  · have hget := congrArg (fun l => l[i.val]?) hb
    fin_cases i <;> simpa using hget

/-- **Cryptographically tight single-hop `OuterCompact` outer-to-inner witness relation:**
the outer preamble satisfies `OuterMirrorLenientHolds`, AND for every target `(a, b)` claimed by
the outer preamble (`batchClaimsFp pre = [1 :: recursionEntryIndex :: (a ++ b)]`), the extracted
inner `ByteNode` `innerRoot = (kb, cb, pb)` satisfies:
- `kb.size < 2^64`, `cb.size < 2^64`,
- `packDigest8V05 (AddressV05.blake3Pure kb) = a`, `packDigest8V05 (AddressV05.blake3Pure cb) = b`,
- whenever `cb.size < 2^35`, `verifyMultiStarkProofPureF fuel sd cd kb cb pb = 1` with `(sd, cd)`
  matching `(a, b)`. -/
def OuterCompactStepWitnessed
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (cp : ByteArray × ByteArray) (innerRoot : ByteNode) : Prop :=
  OuterMirrorLenientHolds (preambleOf cp) ∧
  ∀ a b : Digest8,
    batchClaimsFp (preambleOf cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)] →
    innerRoot.1.size < 2 ^ 64 ∧ innerRoot.2.1.size < 2 ^ 64 ∧
    packDigest8V05 (_root_.AddressV05.blake3Pure innerRoot.1) = a ∧
    packDigest8V05 (_root_.AddressV05.blake3Pure innerRoot.2.1) = b ∧
    (innerRoot.2.1.size < 2 ^ 35 →
      ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        digest8OfWords sd = a ∧ digest8OfWords cd = b ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes innerRoot.1.data.toList)
          (WireBridge.ofBytes innerRoot.2.1.data.toList)
          (WireBridge.ofBytes innerRoot.2.2.data.toList) = 1)

/-- **Constructive realizability (anti-vacuity):** EVERY outer preamble satisfying
`OuterMirrorLenientHolds` admits a concrete extracted inner `ByteNode` satisfying
`OuterCompactStepWitnessed` (no collision branch required!). -/
theorem exists_outerCompactStepWitnessed_of_mirrorLenient
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    {cp : ByteArray × ByteArray}
    (hMir : OuterMirrorLenientHolds (preambleOf cp)) :
    ∃ innerRoot : ByteNode, OuterCompactStepWitnessed preambleOf cp innerRoot := by
  by_cases hEx : ∃ a b : Digest8,
      batchClaimsFp (preambleOf cp) =
        [(1 : Fp) :: (recursionEntryIndex : Fp) :: (List.ofFn a ++ List.ofFn b)]
  · obtain ⟨a, b, hcl⟩ := hEx
    obtain ⟨kb, cb, sd, cd, hkb, hcb, _, hka, hsda, _, hcbB, hcdb, _, _, _, hacc⟩ := hMir a b hcl
    by_cases h35 : cb.size < 2 ^ 35
    · obtain ⟨fuel, pb, hp⟩ := hacc h35
      refine ⟨(kb, cb, pb), hMir, fun a' b' hcl' => ?_⟩
      obtain ⟨rfl, rfl⟩ := digestPair_eq_of_batchClaimsFp (hcl.symm.trans hcl')
      exact ⟨hkb, hcb, hka, hcbB, fun _ => ⟨fuel, sd, cd, hsda, hcdb, hp⟩⟩
    · refine ⟨(kb, cb, ByteArray.empty), hMir, fun a' b' hcl' => ?_⟩
      obtain ⟨rfl, rfl⟩ := digestPair_eq_of_batchClaimsFp (hcl.symm.trans hcl')
      exact ⟨hkb, hcb, hka, hcbB, fun h => False.elim (h35 h)⟩
  · refine ⟨(ByteArray.empty, ByteArray.empty, ByteArray.empty), hMir, fun a b hcl => ?_⟩
    exact False.elim (hEx ⟨a, b, hcl⟩)

/-- **Known-target unchaining for `OuterCompactStepWitnessed`:** when the outer proof claims
known inner VK `vk₀` and known inner claims `cb₀` (`cb₀.size < 2^35`), the extracted `innerRoot`
matches `(vk₀, cb₀)` verbatim and passes `verifyMultiStarkProofPureF = 1`, OR a concrete
target-scoped 256-bit BLAKE3 second-preimage collision against `vk₀` or `cb₀` exists. -/
theorem outerCompactStepWitnessed_knownTarget
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {cp : ByteArray × ByteArray} {innerRoot : ByteNode}
    (hw : OuterCompactStepWitnessed preambleOf cp innerRoot)
    {vk₀ cb₀ : ByteArray} (hcb₀ : cb₀.size < 2 ^ 35)
    (hcl : batchClaimsFp (preambleOf cp) =
      [(1 : Fp) :: (recursionEntryIndex : Fp) ::
        (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure vk₀)) ++
         List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure cb₀)))]) :
    (innerRoot.1 = vk₀ ∧ innerRoot.2.1 = cb₀ ∧
      ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        digest8OfWords sd = packDigest8V05 (_root_.AddressV05.blake3Pure vk₀) ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes vk₀.data.toList)
          (WireBridge.ofBytes cb₀.data.toList)
          (WireBridge.ofBytes innerRoot.2.2.data.toList) = 1) ∨
    (∃ x : ByteArray, x ≠ vk₀ ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure vk₀) ∨
    (∃ x : ByteArray, x ≠ cb₀ ∧ _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure cb₀) := by
  obtain ⟨hkb, hcb, hka, hcbB, hacc⟩ := hw.2 _ _ hcl
  by_cases hvkEq : innerRoot.1 = vk₀
  · by_cases hcbEq : innerRoot.2.1 = cb₀
    · rw [hvkEq, hcbEq] at hacc
      exact Or.inl ⟨hvkEq, hcbEq, hacc hcb₀⟩
    · exact Or.inr (Or.inr ⟨innerRoot.2.1, hcbEq,
        packDigest8V05_inj (addressV05_blake3Pure_size _) (addressV05_blake3Pure_size _) hcbB⟩)
  · exact Or.inr (Or.inl ⟨innerRoot.1, hvkEq,
      packDigest8V05_inj (addressV05_blake3Pure_size _) (addressV05_blake3Pure_size _) hka⟩)

/-- **Concrete extracted child witness for a `CompressWrap`/`FixedHop` statement-root hop:**
`bn = (kb, cb, pb)` hashes under `"ix/compress-wrap/v1\0"` to `stmtDig`, passes `readSystem` and
`readClaimsLax`, and whenever `cb.size < 2^35` passes `verifyMultiStarkProofPureF = 1`. -/
def CompressWrapNodeWitnesses (stmtDig : Digest8) (bn : ByteNode) : Prop :=
  bn.1.size < 2 ^ 64 ∧ bn.2.1.size < 2 ^ 64 ∧
  digest8OfWords
    (StarkWire.computeStatementDigest
      (WireBridge.ofBytes bn.1.data.toList) (WireBridge.ofBytes bn.2.1.data.toList)) = stmtDig ∧
  (StarkWire.readSystem (WireBridge.ofBytes bn.1.data.toList)).ok = 1 ∧
  (Refine.SysDes.readClaimsLax (WireBridge.ofBytes bn.2.1.data.toList)).ok = 1 ∧
  (Refine.SysDes.readClaimsLax (WireBridge.ofBytes bn.2.1.data.toList)).rest = .nil ∧
  (bn.2.1.size < 2 ^ 35 →
    ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes bn.1.data.toList)) = sd ∧
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes bn.2.1.data.toList)) = cd ∧
      verifyMultiStarkProofPureF fuel sd cd
        (WireBridge.ofBytes bn.1.data.toList)
        (WireBridge.ofBytes bn.2.1.data.toList)
        (WireBridge.ofBytes bn.2.2.data.toList) = 1)

/-- **Exact equivalence between `CompressWrapMirrorLenient zeroDigest8 stmtDig` and existence of an
extracted `ByteNode` satisfying `CompressWrapNodeWitnesses stmtDig`.** -/
theorem compressWrapNodeWitnesses_iff_lenient {stmtDig : Digest8} :
    CompressWrapMirrorLenient zeroDigest8 stmtDig ↔
      ∃ bn : ByteNode, CompressWrapNodeWitnesses stmtDig bn := by
  constructor
  · rintro ⟨-, kb, cb, sd, cd, hkb, hcb, hsd, hcd, hstmt, hsys, hcl, hcr, hacc⟩
    by_cases h35 : cb.size < 2 ^ 35
    · obtain ⟨fuel, pb, hp⟩ := hacc h35
      exact ⟨(kb, cb, pb), hkb, hcb, hstmt, hsys, hcl, hcr, fun _ => ⟨fuel, sd, cd, hsd, hcd, hp⟩⟩
    · exact ⟨(kb, cb, ByteArray.empty), hkb, hcb, hstmt, hsys, hcl, hcr, fun h => False.elim (h35 h)⟩
  · rintro ⟨⟨kb, cb, pb⟩, hkb, hcb, hstmt, hsys, hcl, hcr, hacc⟩
    refine ⟨fun _ => rfl, kb, cb,
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)),
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)),
      hkb, hcb, rfl, rfl, hstmt, hsys, hcl, hcr, fun h35 => ?_⟩
    obtain ⟨fuel, sd, cd, hsd, hcd, hp⟩ := hacc h35
    rw [← hsd, ← hcd] at hp
    exact ⟨fuel, pb, hp⟩

theorem Internal.addr_eq_of_hash_eq {a b : _root_.AddressV05} (h : a.hash = b.hash) : a = b := by
  cases a; cases b; exact congrArg _root_.AddressV05.mk h

/-- **Known-target unchaining directly on an extracted `ByteNode` (`CompressWrapNodeWitnesses`):**
when `bn` witnesses `compressWrapStmtDigest vkDig₀ cb₀` (`vkDig₀.size = 32`, `cb₀.size < 2^35`),
EITHER `bn` has exact VK digest `(AddressV05.blake3Pure bn.1).hash = vkDig₀`, exact claims bytes
`bn.2.1 = cb₀`, and passes `verifyMultiStarkProofPureF = 1`, OR a concrete target-scoped 256-bit
BLAKE3 second-preimage collision `CompressWrapStatementSecondPreimage vkDig₀ cb₀` exists! -/
theorem compressWrapNodeWitnesses_knownTarget {vkDig₀ cb₀ : ByteArray} {bn : ByteNode}
    (hvk32 : vkDig₀.size = 32) (hcb₀ : cb₀.size < 2 ^ 35)
    (hw : CompressWrapNodeWitnesses (compressWrapStmtDigest vkDig₀ cb₀) bn) :
    (bn.1.size < 2 ^ 64 ∧
      (_root_.AddressV05.blake3Pure bn.1).hash = vkDig₀ ∧
      bn.2.1 = cb₀ ∧
      ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
        digest8OfWords sd = packDigest8V05 ⟨vkDig₀⟩ ∧
        digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) ∧
        verifyMultiStarkProofPureF fuel sd cd
          (WireBridge.ofBytes bn.1.data.toList)
          (WireBridge.ofBytes cb₀.data.toList)
          (WireBridge.ofBytes bn.2.2.data.toList) = 1) ∨
    CompressWrapStatementSecondPreimage vkDig₀ cb₀ := by
  obtain ⟨hkb, hcb, hstmt, _, _, _, hacc⟩ := hw
  let kd := (_root_.AddressV05.blake3Pure bn.1).hash
  let cdB := (_root_.AddressV05.blake3Pure bn.2.1).hash
  let p' := compressWrapStatementDomain ++ kd ++ cdB
  let p₀ := compressWrapStatementDomain ++ vkDig₀ ++ (_root_.AddressV05.blake3Pure cb₀).hash
  have hstmt' : packDigest8V05 (_root_.AddressV05.blake3Pure p') =
      packDigest8V05 (_root_.AddressV05.blake3Pure p₀) := by
    rw [← digest8OfWords_computeStatementDigest_eq bn.1 bn.2.1 hkb hcb]
    exact hstmt
  have hpHash : _root_.AddressV05.blake3Pure p' = _root_.AddressV05.blake3Pure p₀ :=
    packDigest8V05_inj (addressV05_blake3Pure_size p') (addressV05_blake3Pure_size p₀) hstmt'
  by_cases hpEq : p' = p₀
  · have hlist :
        Ix.Cert.AiurCompression.compressWrapPreimage kd.data.toList cdB.data.toList =
        Ix.Cert.AiurCompression.compressWrapPreimage vkDig₀.data.toList
          (_root_.AddressV05.blake3Pure cb₀).hash.data.toList := by
      have h := congrArg (fun b : ByteArray => b.data.toList) hpEq
      simpa only [p', p₀, ByteArray.data_append, Array.toList_append,
        compressWrapStatementDomain_toList, Ix.Cert.AiurCompression.compressWrapPreimage] using h
    have hkdLen : kd.data.toList.length = 32 := by
      rw [Array.length_toList]; exact addressV05_blake3Pure_size bn.1
    have hvkLen : vkDig₀.data.toList.length = 32 := by
      rw [Array.length_toList]; exact hvk32
    obtain ⟨hkList, hcList⟩ :=
      Ix.Cert.AiurCompression.compressWrapPreimage_injective hkdLen hvkLen hlist
    have hkdEq : (_root_.AddressV05.blake3Pure bn.1).hash = vkDig₀ :=
      ByteArray.ext (Array.toList_inj.mp hkList)
    have hcdEq : (_root_.AddressV05.blake3Pure bn.2.1).hash = (_root_.AddressV05.blake3Pure cb₀).hash :=
      ByteArray.ext (Array.toList_inj.mp hcList)
    by_cases hcbEq : bn.2.1 = cb₀
    · obtain ⟨fuel, sd, cd, hsd, hcd, hp⟩ := hacc (hcbEq ▸ hcb₀)
      have hsda : digest8OfWords sd = packDigest8V05 ⟨vkDig₀⟩ := by
        rw [← hsd, ← WireBridge.packDigest8_blake3Pure_eq bn.1 hkb]
        exact congrArg packDigest8V05 (Internal.addr_eq_of_hash_eq hkdEq)
      have hcdb : digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure cb₀) := by
        rw [← hcd, ← WireBridge.packDigest8_blake3Pure_eq bn.2.1 hcb, hcbEq]
      rw [hcbEq] at hp
      exact Or.inl ⟨hkb, hkdEq, hcbEq, fuel, sd, cd, hsda, hcdb, hp⟩
    · exact Or.inr (Or.inr ⟨bn.2.1, hcbEq, Internal.addr_eq_of_hash_eq hcdEq⟩)
  · exact Or.inr (Or.inl ⟨p', hpEq, hpHash⟩)

/-- **Final-hop (`Fin.last m`) step witness relation:** the final outer `ShippedNarrowHop`
satisfies `OuterTiling2CompressWrapMirrorLenientHolds` on `cp`, AND for every `stmtDig` claimed by
`cp` via a `Tiling2RootSpec` `R` of `hLast`, the extracted child `childBn` witnesses
`CompressWrapNodeWitnesses stmtDig childBn`. -/
def FinalHopStepWitnessed (hLast : ShippedNarrowHop)
    (cp : ByteArray × ByteArray) (childBn : ByteNode) : Prop :=
  OuterTiling2CompressWrapMirrorLenientHolds
    hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
    (hLast.toCompressWrapNarrowHop.preambleOf cp) ∧
  ∀ (stmtDig : Digest8) (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
    R.name = hLast.toCompressWrapNarrowHop.extName →
    R.args = [IxVM.Refinement.digest8Value zeroDigest8,
              IxVM.Refinement.digest8Value stmtDig] →
    batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R.root →
    CompressWrapNodeWitnesses stmtDig childBn

/-- **Constructive realizability of `FinalHopStepWitnessed`** whenever `batchClaimsFp` uniquely
determines `stmtDig` across `Tiling2RootSpec`s. -/
theorem exists_finalHopStepWitnessed_of_unique (hLast : ShippedNarrowHop)
    {cp : ByteArray × ByteArray}
    (hMir : OuterTiling2CompressWrapMirrorLenientHolds
      hLast.toCompressWrapNarrowHop.extName hLast.toCompressWrapNarrowHop.base
      (hLast.toCompressWrapNarrowHop.preambleOf cp))
    (hUniq : ∀ (s₁ s₂ : Digest8) (R₁ R₂ : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
      R₁.name = hLast.toCompressWrapNarrowHop.extName →
      R₁.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₁] →
      batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
        requestClaimRows hLast.toCompressWrapNarrowHop.base.S
          hLast.toCompressWrapNarrowHop.base.idOf R₁.root →
      R₂.name = hLast.toCompressWrapNarrowHop.extName →
      R₂.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value s₂] →
      batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
        requestClaimRows hLast.toCompressWrapNarrowHop.base.S
          hLast.toCompressWrapNarrowHop.base.idOf R₂.root →
      s₁ = s₂) :
    ∃ childBn : ByteNode, FinalHopStepWitnessed hLast cp childBn := by
  by_cases hEx : ∃ (stmtDig : Digest8) (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base),
      R.name = hLast.toCompressWrapNarrowHop.extName ∧
      R.args = [IxVM.Refinement.digest8Value zeroDigest8, IxVM.Refinement.digest8Value stmtDig] ∧
      batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf cp) =
        requestClaimRows hLast.toCompressWrapNarrowHop.base.S
          hLast.toCompressWrapNarrowHop.base.idOf R.root
  · obtain ⟨s₀, R₀, hN₀, hA₀, hC₀⟩ := hEx
    obtain ⟨bn, hbn⟩ := compressWrapNodeWitnesses_iff_lenient.mp (hMir zeroDigest8 s₀ R₀ hN₀ hA₀ hC₀)
    refine ⟨bn, hMir, fun s₁ R₁ hN₁ hA₁ hC₁ => ?_⟩
    rw [hUniq s₁ s₀ R₁ R₀ hN₁ hA₁ hC₁ hN₀ hA₀ hC₀]
    exact hbn
  · refine ⟨(ByteArray.empty, ByteArray.empty, ByteArray.empty), hMir,
      fun s R hN hA hC => False.elim (hEx ⟨s, R, hN, hA, hC⟩)⟩

/-- **Intermediate-hop (`i : Fin m`) step witness relation:** for a hop pinned by `pin`, whenever
`(prevVk, prevCb)` (`prevVk.size = 32`, `prevCb.size < 2^35`) produces `bn.2.1` via
`outerHopPinClaimsBytes pin prevVk (blake3 prevCb) = some bn.2.1`, the extracted child `childBn`
witnesses `CompressWrapNodeWitnesses (compressWrapStmtDigest prevVk prevCb) childBn` (up to a
concrete target-scoped 256-bit BLAKE3 second-preimage collision
`CompressWrapStatementSecondPreimage prevVk prevCb`). -/
def MidHopStepWitnessed (pin : OuterHopPin) (bn childBn : ByteNode) : Prop :=
  ∀ (prevVk prevCb : ByteArray),
    prevVk.size = 32 → prevCb.size < 2 ^ 35 →
    outerHopPinClaimsBytes pin prevVk (Cryptix.CertiFRI.P3.blake3 prevCb) = some bn.2.1 →
    CompressWrapNodeWitnesses (compressWrapStmtDigest prevVk prevCb) childBn ∨
      CompressWrapStatementSecondPreimage prevVk prevCb

/-- **Constructive realizability of `MidHopStepWitnessed`** whenever `outerHopPinClaimsBytes pin`
uniquely determines `compressWrapStmtDigest` and the lenient mirror holds on `bn.2.1`. -/
theorem exists_midHopStepWitnessed_of_lenient (pin : OuterHopPin) {bn : ByteNode}
    (hMir : ∀ prevVk prevCb : ByteArray,
      prevVk.size = 32 → prevCb.size < 2 ^ 35 →
      outerHopPinClaimsBytes pin prevVk (Cryptix.CertiFRI.P3.blake3 prevCb) = some bn.2.1 →
      CompressWrapMirrorLenient zeroDigest8 (compressWrapStmtDigest prevVk prevCb))
    (hUniq : ∀ prevVk₁ prevCb₁ prevVk₂ prevCb₂ : ByteArray,
      prevVk₁.size = 32 → prevCb₁.size < 2 ^ 35 →
      prevVk₂.size = 32 → prevCb₂.size < 2 ^ 35 →
      outerHopPinClaimsBytes pin prevVk₁ (Cryptix.CertiFRI.P3.blake3 prevCb₁) = some bn.2.1 →
      outerHopPinClaimsBytes pin prevVk₂ (Cryptix.CertiFRI.P3.blake3 prevCb₂) = some bn.2.1 →
      compressWrapStmtDigest prevVk₁ prevCb₁ = compressWrapStmtDigest prevVk₂ prevCb₂) :
    ∃ childBn : ByteNode, MidHopStepWitnessed pin bn childBn := by
  by_cases hEx : ∃ prevVk prevCb : ByteArray,
      prevVk.size = 32 ∧ prevCb.size < 2 ^ 35 ∧
      outerHopPinClaimsBytes pin prevVk (Cryptix.CertiFRI.P3.blake3 prevCb) = some bn.2.1
  · obtain ⟨vk₀, cb₀, hvk₀, hcb₀, hstep₀⟩ := hEx
    obtain ⟨childBn, hchild⟩ :=
      compressWrapNodeWitnesses_iff_lenient.mp (hMir vk₀ cb₀ hvk₀ hcb₀ hstep₀)
    refine ⟨childBn, fun vk₁ cb₁ hvk₁ hcb₁ hstep₁ => Or.inl ?_⟩
    rw [hUniq vk₁ cb₁ vk₀ cb₀ hvk₁ hcb₁ hvk₀ hcb₀ hstep₁ hstep₀]
    exact hchild
  · refine ⟨(ByteArray.empty, ByteArray.empty, ByteArray.empty),
      fun vk cb hvk hcb hstep => False.elim (hEx ⟨vk, cb, hvk, hcb, hstep⟩)⟩

end StepWitnessRelations

section KeyBindingAndActiveAggr

/-- If `kA` commits to a fixed-table root `rA` and `n.1 = encodeKey kA`, then `n` belongs to the
aggregation key family (`IsAggrNode kA kV n`) and is NOT an IxVM leaf (`¬ IsVmNode kA kV n`). -/
theorem isAggrNode_of_eq_encodeKey {kA kV : Key} {rA : Digest} {n : ByteNode}
    (hrootA : kA.preprocessedCommit = some #[rA]) (hEq : n.1 = encodeKey kA) :
    IsAggrNode kA kV n ∧ ¬ IsVmNode kA kV n := by
  have hmem : ∃ d, n.1 = encodeKey (keyWith kA d) :=
    ⟨rA, by rw [VerifyBytesUnpinnedBase.keyWith_eq_self hrootA]; exact hEq⟩
  have hAggr : IsAggrNode kA kV n := by
    unfold IsAggrNode familyIdx
    split
    · rfl
    · contradiction
  refine ⟨hAggr, fun hVm => ?_⟩
  unfold IsAggrNode at hAggr
  unfold IsVmNode at hVm
  rw [hAggr] at hVm
  cases hVm

/-- Blocking `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct: whenever `IsAggrNode kA kV n`
holds, `AggrWitnessedRelFor preparedA argsOf execChildren kA kV n cs` forces an active accepting
`MultiStark::ix_aggr` execution in `preparedA` whose recorded calls relate to `cs` via
`execChildren`. -/
theorem aggrWitnessedRelFor_active_of_isAggrNode {progA : Aiur.Modules.Program Fp}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {n : ByteNode} {cs : List ByteNode}
    (hAggr : IsAggrNode kA kV n)
    (hWit : AggrWitnessedRelFor preparedA argsOf execChildren kA kV n cs) :
    ∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
      (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
      preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf n.2.1) value heap calls ∧
      execChildren calls cs := by
  rcases hWit with ⟨_, hActive⟩ | ⟨hNotAggr, _⟩
  · exact hActive
  · exact False.elim (hNotAggr hAggr)

/-- **Inner aggregator key-to-program binding (`InnerAggrKeyBound progA kA`):**
binds the inner aggregation verifying key `kA : Key` simultaneously to:
1. the exact compiled aggregator program `progA` at entry `Ix.Cert.Aggr.ixAggrEntry`
   (`"MultiStark::ix_aggr"`), via `Aiur.Modules.Prepared progA`, `buildExportedOf`,
   `exportExecution`, and `formalKeyOfCertOf certA exA idxA = .ok kA`, AND
2. CertiFRI's deployed imported-key check
   `(aiurProfile kA).keyChecksPinnedImported .binary (encodeKey kA) TA false true = true`
   for the exact compiled fixed trace `TA` of `progA`, with canonical encoding
   `decodeKey (encodeKey kA) = some kA` and pinned system `kA.toPinnedSystem = some sysA`.

Zero dead aggregator key/program parameters: `kA` is strictly pinned to `progA` and to its
fixed-table commitment `kA.preprocessedCommit = some #[FixedKeygen.fixedRoot sysA TA]`. -/
def InnerAggrKeyBound (progA : Aiur.Modules.Program Fp) (kA : Key) : Prop :=
  ∃ (prepA : Aiur.Modules.Prepared progA)
    (selA : Aiur.Modules.Selection progA prepA.environment.assembly.instances)
    (groupsA : List (String × List String))
    (idA : String → Except String Nat)
    (certA : CompiledCertOf prepA.environment.source selA.resolved.name idA)
    (exA : Aiur.Execution.Export Fp) (idxA : Nat)
    (sysA : System Goldilocks Digest),
    prepA.find? Ix.Cert.Aggr.ixAggrEntry = some selA ∧
    buildExportedOf prepA.environment.source selA.resolved.name groupsA = .ok ⟨idA, certA⟩ ∧
    prepA.environment.source.exportExecution [selA.resolved.name] = .ok exA ∧
    formalKeyOfCertOf certA exA idxA = .ok kA ∧
    kA.toPinnedSystem = some sysA ∧
    decodeKey (encodeKey kA) = some kA ∧
    (aiurProfile kA).keyChecksPinnedImported .binary (encodeKey kA)
      (FixedTables.fixedTrace sysA (fixedSourceOf ZMod.val (certBytecodeOf certA exA)).fixedTables)
      false true = true

/-- Every bound inner aggregator key commits to a concrete single fixed-table Merkle root. -/
theorem InnerAggrKeyBound.preprocessedCommit_exists {progA : Aiur.Modules.Program Fp} {kA : Key}
    (h : InnerAggrKeyBound progA kA) :
    ∃ rA : Digest, kA.preprocessedCommit = some #[rA] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hdecA, hchkA⟩ := h
  obtain ⟨sysA', _, _, hrootA, _⟩ := deployed_family hdecA hchkA
  exact ⟨FixedKeygen.fixedRoot sysA' _, hrootA⟩

/-- Any node carrying `n.1 = encodeKey kA` for a bound inner aggregator key `kA` satisfies
`IsAggrNode kA kV n ∧ ¬ IsVmNode kA kV n`. -/
theorem InnerAggrKeyBound.isAggrNode_of_eq_encodeKey {progA : Aiur.Modules.Program Fp}
    {kA kV : Key} {n : ByteNode}
    (h : InnerAggrKeyBound progA kA) (hEq : n.1 = encodeKey kA) :
    IsAggrNode kA kV n ∧ ¬ IsVmNode kA kV n := by
  obtain ⟨_, hrootA⟩ := h.preprocessedCommit_exists
  exact _root_.Refine.EndToEnd.CompiledIxVMOuterExtract.isAggrNode_of_eq_encodeKey hrootA hEq

/-- Extract the underlying concrete `ShippedOuterProgram` (`.compressWrap` or
`.fixedHop predKey hsz`) of any `ShippedNarrowHop`. -/
def shippedNarrowHopOuterProg : ShippedNarrowHop → ShippedCompressWrapMultiHopE2E.ShippedOuterProgram
  | .singleTransparent h => h.outerProg
  | .mixedStrictTransparent h => h.outerProg
  | .singleZkPinnedVk h => h.outerProg
  | .mixedStrictZkPinnedVk h => h.outerProg

/-- **Full hop-to-pin & predecessor-VK binding (`ShippedHopsBindPins kA hops pins`):**
binds EVERY intermediate hop `hops 0 .. hops (m - 1)` AND the final hop `hops (Fin.last m)` to
`pins : Fin m → OuterHopPin` and the inner aggregator key `kA : Key`:
1. For every intermediate hop `i : Fin m`, the BLAKE3 digest of `(hops i.castSucc).vkBytes`
   equals `(pins i).vkDigest` (automatically enforcing `(pins i).vkDigest.size = 32`);
2. For every intermediate hop `i : Fin m`, `pins i`'s `Tiling2ClaimSpec` / entry metadata matches
   `(hops i.castSucc)`'s exact narrow `LeanTiling2V1` layout (`Tiling2ClaimSpecMatches` on
   `base.S`, `base.idOf`, `extName`, width `16`, plus canonical header words `(entryCallChannel,
   entryFnIndex)` when `tiling2Spec? = some spec`; or wide entry channel `1` and `base.idOf extName`
   when `tiling2Spec? = none`);
3. Whenever hop `0` uses `FixedHop::verify_root` (`.fixedHop predKey _`), its baked predecessor key
   `predKey` equals `encodeKey kA`;
4. Whenever hop `i.succ` (`i : Fin m`) uses `FixedHop::verify_root` (`.fixedHop predKey _`), its
   baked predecessor key `predKey` equals `(hops i.castSucc).vkBytes`. -/
def ShippedHopsBindPins {m : ℕ} (kA : Key)
    (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin) : Prop :=
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = (pins i).vkDigest) ∧
  (∀ i : Fin m,
    match (pins i).tiling2Spec? with
    | some spec =>
      Tiling2ClaimSpecMatches
        (hops i.castSucc).toCompressWrapNarrowHop.base.S
        (hops i.castSucc).toCompressWrapNarrowHop.base.idOf
        (hops i.castSucc).toCompressWrapNarrowHop.extName 16 spec ∧
      0 < spec.requestTemplate.size ∧
      (pins i).entryCallChannel = (spec.requestTemplate.getD 0 #[]).getD 0 0 ∧
      (pins i).entryFnIndex = (spec.requestTemplate.getD 0 #[]).getD 1 0
    | none =>
      (pins i).entryCallChannel = 1 ∧
      (pins i).entryFnIndex =
        (hops i.castSucc).toCompressWrapNarrowHop.base.idOf
          (hops i.castSucc).toCompressWrapNarrowHop.extName) ∧
  (∀ predKey hsz,
    shippedNarrowHopOuterProg (hops 0) = .fixedHop predKey hsz →
    predKey = encodeKey kA) ∧
  (∀ (i : Fin m) predKey hsz,
    shippedNarrowHopOuterProg (hops i.succ) = .fixedHop predKey hsz →
    predKey = (hops i.castSucc).vkBytes)

/-- Every pin bound by `ShippedHopsBindPins` automatically carries a 32-byte BLAKE3 VK digest. -/
theorem ShippedHopsBindPins.pin_vkDigest_size {m : ℕ} {kA : Key}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    (h : ShippedHopsBindPins kA hops pins) (i : Fin m) :
    (pins i).vkDigest.size = 32 := by
  rw [← h.1 i]
  exact addressV05_blake3Pure_size _

end KeyBindingAndActiveAggr

section SingleHopProjection

/-- Leaf predicate on `OuterExtractNode`: only `.inner bn` nodes that are IxVM leaves (`IsVmNode`). -/
def OuterExtractLeaf (kA kV : Key) : OuterExtractNode → Prop
  | .outer _ _ => False
  | .inner bn => IsVmNode kA kV bn

/-- Leaf-holds predicate on `OuterExtractNode`: `VmChildStatementWithCap rowCap` on `.inner` leaves. -/
def OuterExtractHoldsWithCap (rowCap : Nat) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat) :
    OuterExtractNode → Prop
  | .outer _ _ => True
  | .inner bn => VmChildStatementWithCap rowCap kA kV sysV TV idxV bn

/-- Leaf-valid predicate on `OuterExtractNode`: `CompiledIxVMLeafValidFullVSet hΩ` on `.inner` leaves. -/
def OuterExtractLeafValidFullVSet (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : Nat) : OuterExtractNode → Prop
  | .outer _ _ => True
  | .inner bn => CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn

/-- Unified single-hop outer-to-inner witness relation:
- `.outer _ cp` carries a single extracted `.inner rootInner` child satisfying
  `OuterCompactStepWitnessed preambleOf cp rootInner`;
- `.inner bn` carries exclusively `.inner` children `cs'` satisfying `AggrWitnessedRelFor`
  (covering BOTH `fixed_ixvm_aggr` and handwritten `MultiStark.aggregateProgram`). -/
def OuterInnerWitnessedRel {progA : Aiur.Modules.Program Fp}
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) : OuterExtractNode → List OuterExtractNode → Prop
  | .outer _ cp, cs =>
      ∃ rootInner : ByteNode,
        cs = [.inner rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner
  | .inner bn, cs =>
      ∃ cs' : List ByteNode,
        cs = cs'.map OuterExtractNode.inner ∧
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV bn cs'

/-- Project an `OuterExtractNode` child map onto the inner `ByteNode` tree. -/
def projectInnerCh (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode) :
    Log ByteAns → ByteNode → List ByteNode :=
  fun l bn => (ch l (.inner bn)).filterMap fun
    | .inner c => some c
    | .outer _ _ => none

private theorem filterMap_map_inner (cs' : List ByteNode) :
    (cs'.map OuterExtractNode.inner).filterMap
      (fun x => match x with | .inner c => some c | .outer _ _ => none) = cs' := by
  induction cs' with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- Path correspondence: if every inner node at depth `≤ d` below `rootInner` in `ch` is valid
(hence only spawns `.inner` children or is a pruned leaf), then every path `p` (`p.length ≤ d`)
in `projectInnerCh ch` lifts directly to path `0 :: p` in `ch` (depth `≤ 1 + d`). -/
theorem nodeAt_projectInnerCh_lift {progA : Aiur.Modules.Program Fp}
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {l : Log ByteAns} {rootInner : ByteNode} {d : ℕ}
    (hall : ∀ p m, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some m → Valid l m)
    (hwit : ∀ n, Valid l n → ¬ OuterExtractLeaf kA kV n →
      OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV n (ch l n))
    (hleaf : ∀ n, OuterExtractLeaf kA kV n → ch l n = [])
    {p : List ℕ} {n : ByteNode} (hp : p.length ≤ d)
    (hn : nodeAt (projectInnerCh ch) l rootInner p = some n) :
    nodeAt ch l (.inner rootInner) p = some (.inner n) := by
  induction p generalizing rootInner d with
  | nil =>
    simp only [nodeAt, Option.some.injEq] at hn ⊢
    exact congrArg OuterExtractNode.inner hn
  | cons i p ih =>
    cases d with
    | zero => simp at hp
    | succ d' =>
      have hValRoot : Valid l (.inner rootInner) := hall [] (.inner rootInner) (Nat.zero_le _) rfl
      by_cases hL : IsVmNode kA kV rootInner
      · have hch : ch l (.inner rootInner) = [] := hleaf (.inner rootInner) hL
        simp [nodeAt, projectInnerCh, hch] at hn
      · obtain ⟨cs', hcs, _⟩ := hwit (.inner rootInner) hValRoot hL
        have hproj : projectInnerCh ch l rootInner = cs' := by
          unfold projectInnerCh
          rw [hcs, filterMap_map_inner]
        simp only [nodeAt, hproj] at hn
        cases hget : cs'[i]? with
        | none => simp [hget] at hn
        | some c =>
          simp only [hget] at hn
          have hget' : (ch l (.inner rootInner))[i]? = some (.inner c) := by
            rw [hcs, List.getElem?_map, hget]; rfl
          simp only [nodeAt, hget']
          have hall' : ∀ q m, q.length ≤ d' → nodeAt ch l (.inner c) q = some m → Valid l m := by
            intro q m hq hm
            refine hall (i :: q) m (by simp; omega) ?_
            simp only [nodeAt, hget']
            exact hm
          exact ih hall' (by simp at hp; omega) hn

/-- **Single-final-proof outer-to-inner extracted failure event (`OuterExtractedInnerFails`):**
from ONLY the single outer proof `.outer _ cp`, failure occurs iff there does NOT exist an
extracted inner aggregation root `rootInner` (`ch l n₀ = [.inner rootInner]`) such that:
1. `Valid l (.inner rootInner)` holds (the extracted inner root is valid in the extractor's
   invariant, NOT an unvalidated transcript!),
2. `OuterCompactStepWitnessed preambleOf cp rootInner` holds (binding `rootInner` to `cp`'s
   outer claims via BLAKE3 + `verifyMultiStarkProofPureF = 1`),
3. Whenever `cp` claims the pinned inner aggregation key `encodeKey kA` (for ANY claimed inner
   digest `b : Digest8`), EITHER:
   - `rootInner.1 = encodeKey kA`,
   - `IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner`, AND
   - an active accepting `MultiStark::ix_aggr` execution witnesses `projectInnerCh ch l rootInner`
     (**blocking `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct!**),
   OR a concrete target-scoped 256-bit BLAKE3 second-preimage collision against `encodeKey kA`
   occurred, AND
4. `¬ InnerFails (projectInnerCh ch) rootInner d l` holds! -/
def OuterExtractedInnerFails {progA : Aiur.Modules.Program Fp}
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → OuterExtractNode → Prop)
    (ch : Log ByteAns → OuterExtractNode → List OuterExtractNode)
    (n₀ : OuterExtractNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  match n₀ with
  | .outer _ cp =>
    ¬ (∃ rootInner : ByteNode,
        ch l n₀ = [.inner rootInner] ∧
        Valid l (.inner rootInner) ∧
        OuterCompactStepWitnessed preambleOf cp rootInner ∧
        (∀ b : Digest8,
          batchClaimsFp (preambleOf cp) =
            [(1 : Fp) :: (recursionEntryIndex : Fp) ::
              (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
               List.ofFn b)] →
          (rootInner.1 = encodeKey kA ∧
            IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
            (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
               (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
              preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf rootInner.2.1) value heap calls ∧
              execChildren calls (projectInnerCh ch l rootInner))) ∨
          (∃ x : ByteArray, x ≠ encodeKey kA ∧
            _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA))) ∧
        ¬ InnerFails (projectInnerCh ch) rootInner d l)
  | .inner _ => False

/-- Deterministic outer-to-inner tree soundness for `OuterExtractedInnerFails`:
if `InnerAggrKeyBound progA kA` holds, every node at depth `≤ 1 + d` below `.outer ko cp` is valid,
valid `.inner` leaves satisfy `CompiledIxVMLeafValidFullVSet hΩ`, non-leaves satisfy
`OuterInnerWitnessedRel`, and leaves are pruned, then `OuterExtractedInnerFails` does NOT occur
(preserving BOTH `Valid l (.inner rootInner)` AND active `IsAggrNode kA kV rootInner`, blocking
`AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct, for ANY `InnerFails` ruled out by
`¬ CompiledIxVMVSetFullConsumerFails`!). -/
theorem not_outerExtractedInnerFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {progA : Aiur.Modules.Program Fp}
    {preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {idxV : Nat}
    (hAggrKey : InnerAggrKeyBound progA kA)
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    {Valid : Log ByteAns → OuterExtractNode → Prop}
    {ch : Log ByteAns → OuterExtractNode → List OuterExtractNode}
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {d : ℕ}
    (hall : ∀ p n, p.length ≤ 1 + d → nodeAt ch l (.outer ko cp) p = some n → Valid l n)
    (hleafV : ∀ l' n, Valid l' n → OuterExtractLeaf kA kV n →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n)
    (hwit : ∀ l' n, Valid l' n → ¬ OuterExtractLeaf kA kV n →
      OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV n (ch l' n))
    (hprune : ∀ l' n, OuterExtractLeaf kA kV n → ch l' n = []) :
    ¬ OuterExtractedInnerFails preambleOf preparedA argsOf execChildren kA kV InnerFails
        Valid ch (.outer ko cp) d l := by
  intro hFails
  have hRootVal : Valid l (.outer ko cp) := hall [] (.outer ko cp) (Nat.zero_le _) rfl
  obtain ⟨rootInner, hchRoot, hStep⟩ := hwit l (.outer ko cp) hRootVal (by simp [OuterExtractLeaf])
  have hallInner : ∀ p m, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some m → Valid l m := by
    intro p m hp hm
    refine hall (0 :: p) m (by simp; omega) ?_
    simp only [nodeAt, hchRoot, List.getElem?_cons_zero]
    exact hm
  have hValInner : Valid l (.inner rootInner) := hallInner [] (.inner rootInner) (Nat.zero_le _) rfl
  have hActive :
      ∀ b : Digest8,
        batchClaimsFp (preambleOf cp) =
          [(1 : Fp) :: (recursionEntryIndex : Fp) ::
            (List.ofFn (packDigest8V05 (_root_.AddressV05.blake3Pure (encodeKey kA))) ++
             List.ofFn b)] →
        (rootInner.1 = encodeKey kA ∧
          IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
          (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
             (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
            preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf rootInner.2.1) value heap calls ∧
            execChildren calls (projectInnerCh ch l rootInner))) ∨
        (∃ x : ByteArray, x ≠ encodeKey kA ∧
          _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) := by
    intro b hcl
    obtain ⟨_, _, hka, _, _⟩ := hStep.2 _ b hcl
    by_cases hEq : rootInner.1 = encodeKey kA
    · obtain ⟨hAggr, hNotVm⟩ := hAggrKey.isAggrNode_of_eq_encodeKey hEq
      obtain ⟨cs', hcs, hAggrWit⟩ := hwit l (.inner rootInner) hValInner hNotVm
      have hproj : projectInnerCh ch l rootInner = cs' := by
        unfold projectInnerCh
        rw [hcs, filterMap_map_inner]
      rw [hproj]
      exact Or.inl ⟨hEq, hAggr, hNotVm,
        aggrWitnessedRelFor_active_of_isAggrNode hAggr hAggrWit⟩
    · exact Or.inr ⟨rootInner.1, hEq,
        packDigest8V05_inj (addressV05_blake3Pure_size _) (addressV05_blake3Pure_size _) hka⟩
  have hNotFull : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
      (projectInnerCh ch) rootInner d l := by
    refine not_compiledIxVMVSetFullConsumerFails_of_valid hΩ
      (Valid := fun l' bn => Valid l' (.inner bn))
      (fun p n hp hn => hallInner p (.inner n) hp
        (nodeAt_projectInnerCh_lift hallInner (hwit l) (hprune l) hp hn))
      (fun l' n hv hVm => hleafV l' (.inner n) hv hVm)
  exact hFails ⟨rootInner, hchRoot, hValInner, hStep, hActive, hImp _ _ _ _ hNotFull⟩

end SingleHopProjection

section MultiHopUnchaining

/-- Leaf predicate on `MultiHopExtractNode m`: only `.inner bn` nodes that are IxVM leaves. -/
def MultiHopExtractLeaf (m : ℕ) (kA kV : Key) : MultiHopExtractNode m → Prop
  | .finalHop _ _ => False
  | .midHop _ _ => False
  | .inner bn => IsVmNode kA kV bn

/-- Leaf-holds predicate on `MultiHopExtractNode m`: `VmChildStatementWithCap rowCap` on leaves. -/
def MultiHopExtractHoldsWithCap (m : ℕ) (rowCap : Nat) (kA kV : Key)
    (sysV : System Goldilocks Digest) (TV : FixedTrace Goldilocks) (idxV : Nat) :
    MultiHopExtractNode m → Prop
  | .finalHop _ _ => True
  | .midHop _ _ => True
  | .inner bn => VmChildStatementWithCap rowCap kA kV sysV TV idxV bn

/-- Leaf-valid predicate on `MultiHopExtractNode m`: `CompiledIxVMLeafValidFullVSet hΩ` on leaves. -/
def MultiHopExtractLeafValidFullVSet (m : ℕ) (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (kA kV : Key) (idxV : Nat) : MultiHopExtractNode m → Prop
  | .finalHop _ _ => True
  | .midHop _ _ => True
  | .inner bn => CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn

/-- Unified `(m + 1)`-hop outer-to-inner witness relation:
- `.finalHop _ cp` (hop `Fin.last m`, depth `0`) spawns a single extracted child:
  `.inner rootInner` when `m = 0`, or `.midHop (Fin.last m') bn` when `m = m' + 1`,
  satisfying `FinalHopStepWitnessed hLast cp`;
- `.midHop idx bn` (hop `idx : Fin m`, depth `m - idx.val`) spawns a single extracted child:
  `.inner rootInner` when `idx.val = 0`, or `.midHop ⟨j, _⟩ childBn` when `idx.val = j + 1`,
  satisfying `MidHopStepWitnessed (pins idx) bn`;
- `.inner bn` (depth `≥ m + 1`) spawns exclusively `.inner` children `cs'` satisfying
  `AggrWitnessedRelFor` (`fixed_ixvm_aggr` or handwritten `MultiStark.aggregateProgram`). -/
def MultiHopWitnessedRel {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) : MultiHopExtractNode m → List (MultiHopExtractNode m) → Prop
  | .finalHop _ cp, cs =>
      match m, cs with
      | 0, cs =>
        ∃ rootInner : ByteNode,
          cs = [.inner rootInner] ∧ FinalHopStepWitnessed hLast cp rootInner
      | m' + 1, cs =>
        ∃ bn : ByteNode,
          cs = [.midHop (Fin.last m') bn] ∧ FinalHopStepWitnessed hLast cp bn
  | .midHop idx bn, cs =>
      match hidx : idx.val with
      | 0 =>
        ∃ rootInner : ByteNode,
          cs = [.inner rootInner] ∧ MidHopStepWitnessed (pins idx) bn rootInner
      | j + 1 =>
        ∃ childBn : ByteNode,
          cs = [.midHop ⟨j, by omega⟩ childBn] ∧ MidHopStepWitnessed (pins idx) bn childBn
  | .inner bn, cs =>
      ∃ cs' : List ByteNode,
        cs = cs'.map MultiHopExtractNode.inner ∧
        AggrWitnessedRelFor preparedA argsOf execChildren kA kV bn cs'

/-- Project a `MultiHopExtractNode m` child map onto the inner `ByteNode` tree. -/
def projectMultiHopInnerCh {m : ℕ}
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)) :
    Log ByteAns → ByteNode → List ByteNode :=
  fun l bn => (ch l (.inner bn)).filterMap fun
    | .inner c => some c
    | .finalHop _ _ => none
    | .midHop _ _ => none

theorem Internal.filterMap_map_multiHop_inner {m : ℕ} (cs' : List ByteNode) :
    (cs'.map (MultiHopExtractNode.inner (m := m))).filterMap
      (fun x => match x with | .inner c => some c | .finalHop _ _ => none | .midHop _ _ => none) =
      cs' := by
  induction cs' with
  | nil => rfl
  | cons c cs ih => simp [ih]

/-- Path correspondence for `projectMultiHopInnerCh` inside the inner subtree below `rootInner`. -/
theorem nodeAt_projectMultiHopInnerCh_lift {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {l : Log ByteAns} {rootInner : ByteNode} {d : ℕ}
    (hall : ∀ p n, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some n → Valid l n)
    (hwit : ∀ n, Valid l n → ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n))
    (hleaf : ∀ n, MultiHopExtractLeaf m kA kV n → ch l n = [])
    {p : List ℕ} {n : ByteNode} (hp : p.length ≤ d)
    (hn : nodeAt (projectMultiHopInnerCh ch) l rootInner p = some n) :
    nodeAt ch l (.inner rootInner) p = some (.inner n) := by
  induction p generalizing rootInner d with
  | nil =>
    simp only [nodeAt, Option.some.injEq] at hn ⊢
    exact congrArg MultiHopExtractNode.inner hn
  | cons i p ih =>
    cases d with
    | zero => simp at hp
    | succ d' =>
      have hValRoot : Valid l (.inner rootInner) := hall [] (.inner rootInner) (Nat.zero_le _) rfl
      by_cases hL : IsVmNode kA kV rootInner
      · have hch : ch l (.inner rootInner) = [] := hleaf (.inner rootInner) hL
        simp [nodeAt, projectMultiHopInnerCh, hch] at hn
      · obtain ⟨cs', hcs, _⟩ := hwit (.inner rootInner) hValRoot hL
        have hproj : projectMultiHopInnerCh ch l rootInner = cs' := by
          unfold projectMultiHopInnerCh
          rw [hcs, Internal.filterMap_map_multiHop_inner]
        simp only [nodeAt, hproj] at hn
        cases hget : cs'[i]? with
        | none => simp [hget] at hn
        | some c =>
          simp only [hget] at hn
          have hget' : (ch l (.inner rootInner))[i]? = some (.inner c) := by
            rw [hcs, List.getElem?_map, hget]; rfl
          simp only [nodeAt, hget']
          have hall' : ∀ q x, q.length ≤ d' → nodeAt ch l (.inner c) q = some x → Valid l x := by
            intro q x hq hx
            refine hall (i :: q) x (by simp; omega) ?_
            simp only [nodeAt, hget']
            exact hx
          exact ih hall' (by simp at hp; omega) hn

/-- **Single-final-proof live `outerClaimOkTiling2Checked` witness** on ONLY the final hop `hLast`
(ZERO intermediate `hopOut i` and ZERO intermediate claim witnesses!). -/
inductive ShippedFinalOnlyClaimWitness {m : ℕ} (hLast : ShippedNarrowHop)
    (finalCp : ByteArray × ByteArray) (pins : Fin m → OuterHopPin)
    (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base)
    (vkDig cb : Fin (m + 1) → ByteArray) : Prop where
  | single
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : Key} {d : Digest}
      {spec : Tiling2ClaimSpec}
      (hpreEq : hLast.toCompressWrapNarrowHop.preambleOf finalCp =
        (compactSingleOf (keyWith k default).compactShape finalCp.1 finalCp.2).preamble)
      (hdecK : decodeKey (encodeKey (keyWith k d)) = some (keyWith k d))
      (hacc : P.verifyCompactSingleBytesOf G (encodeKey (keyWith k d)) finalCp.1 finalCp.2 = true)
      (hclaim : outerClaimOkTiling2Checked spec true (List.ofFn pins) finalCp.1
        (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = true)
      (hmatch : Tiling2ClaimSpecMatches hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R.root.channel 16 spec)
      (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
        (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))).map
          (Nat.cast : Nat → Fp))
  | zk
      {P : Profile} {G : DomainSep.KeyedInput → Digest} {k : ZkKey} {d : Digest}
      {spec : Tiling2ClaimSpec}
      (hpreEq : hLast.toCompressWrapNarrowHop.preambleOf finalCp =
        (compactZkSingleOf (KeygenZk.zkKeyWith k default).compactShape finalCp.1 finalCp.2).preamble)
      (hw : k.key.wireOk = true) (hrw : k.randomizerWidth < 65536)
      (hml : k.minLogDegree < 65536) (hck : (KeygenZk.zkKeyWith k default).check = true)
      (hacc : P.verifyCompactZkBytesOf G (encodeZkKey (KeygenZk.zkKeyWith k d))
        finalCp.1 finalCp.2 = true)
      (hclaim : outerClaimOkTiling2Checked spec true (List.ofFn pins) finalCp.1
        (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) = true)
      (hmatch : Tiling2ClaimSpecMatches hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R.root.channel 16 spec)
      (hpay : R.root.args.flatMap WireValue.words ++ R.root.result.words =
        (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))).map
          (Nat.cast : Nat → Fp))

/-- **Single-final-proof live claim bundle (`ShippedFinalOnlyLiveClaimHolds`):**
only the SINGLE final proof `finalCp` is checked by `outerClaimOkTiling2Checked` against the static
`m`-hop pin list `pins` and pinned inner aggregator VK digest
`vkDig 0 = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash` + inner claims `cb 0`. -/
def ShippedFinalOnlyLiveClaimHolds {m : ℕ} (kA : Key) (hLast : ShippedNarrowHop)
    (finalCp : ByteArray × ByteArray) (pins : Fin m → OuterHopPin)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) : Prop :=
  vkDig 0 = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash ∧
  (∀ i : Fin m, (pins i).vkDigest.size = 32) ∧
  (∀ i : Fin m, vkDig i.succ = (pins i).vkDigest) ∧
  (∀ i : Fin m,
    outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
      some (cb i.succ)) ∧
  (∀ i : Fin (m + 1), (cb i).size < 2 ^ 35) ∧
  R.name = hLast.toCompressWrapNarrowHop.extName ∧
  R.args =
    [IxVM.Refinement.digest8Value zeroDigest8,
     IxVM.Refinement.digest8Value (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m)))] ∧
  ShippedFinalOnlyClaimWitness hLast finalCp pins R vkDig cb

theorem ShippedFinalOnlyClaimWitness.batchClaimsFp_eq {m : ℕ} {hLast : ShippedNarrowHop}
    {finalCp : ByteArray × ByteArray} {pins : Fin m → OuterHopPin}
    {R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    {vkDig cb : Fin (m + 1) → ByteArray}
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    (w : ShippedFinalOnlyClaimWitness hLast finalCp pins R vkDig cb) :
    HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
      (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
    batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf finalCp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R.root := by
  cases w with
  | single hpreEq hdecK hacc hclaim hmatch hpay =>
    obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
      batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_single
        hdecK hacc hclaim hmatch
    have hdet := ((chainHopStatementsChecked_eq_some_iff (List.ofFn pins)
      (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) effVk effStmt).mpr hchain).symm.trans
      (chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdet)
    simp only [↓reduceIte] at hargsEq
    subst hargsEq
    rw [hpreEq]
    exact ⟨hchain, hclaims hpay⟩
  | zk hpreEq hw hrw hml hck hacc hclaim hmatch hpay =>
    obtain ⟨-, -, -, -, effVk, effStmt, expectedArgs, hchain, hargsEq, -, -, hclaims⟩ :=
      batchClaimsFp_eq_requestClaimRows_of_outerClaimOkTiling2Checked_zk
        hw hrw hml hck hacc hclaim hmatch
    have hdet := ((chainHopStatementsChecked_eq_some_iff (List.ofFn pins)
      (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) effVk effStmt).mpr hchain).symm.trans
      (chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hdet)
    simp only [↓reduceIte] at hargsEq
    subst hargsEq
    rw [hpreEq]
    exact ⟨hchain, hclaims hpay⟩

/-- **Target-scoped 256-bit BLAKE3 second-preimage event for `(m + 1)`-hop recursive extraction:**
holds iff a distinct second preimage exists for at least one fixed chain target:
1. a `"ix/compress-wrap/v1\0"` statement preimage or claims array at some hop `i : Fin (m + 1)`
   (`CompressWrapStatementSecondPreimage (vkDig i) (cb i)`),
2. the pinned inner aggregator key `encodeKey kA`, or
3. an intermediate hop verifying key `(hops j.castSucc).vkBytes` (`j : Fin m`).

Unlike a closed existential `∃ x y, x ≠ y ∧ AddressV05.blake3Pure x = AddressV05.blake3Pure y`, no
disjunct is provable by pigeonhole alone; every disjunct targets a concrete chain input. -/
def MultiHopExtractSecondPreimage {m : ℕ}
    (hops : Fin (m + 1) → ShippedNarrowHop) (kA : Key)
    (vkDig cb : Fin (m + 1) → ByteArray) : Prop :=
  (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) ∨
  (∃ x : ByteArray, x ≠ encodeKey kA ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
  (∃ (j : Fin m) (x : ByteArray), x ≠ (hops j.castSucc).vkBytes ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (hops j.castSucc).vkBytes)

/-- **Complete extracted `(m + 1)`-hop chain + inner aggregation soundness conclusion
(`MultiHopExtractedChainValid`):**
from ONLY the single final outer STARK proof at `n₀ = .finalHop ko finalCp`:
1. `ShippedHopsBindPins kA hops pins` binds ALL `m + 1` hops (`hops 0 .. hops (m - 1)` + final hop)
   to `pins 0 .. pins (m - 1)` and `kA`, with `vkDig 0 = (AddressV05.blake3Pure (encodeKey kA)).hash`
   and `∀ i : Fin m, (AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ`,
2. `HopChainValid`, `chainHopStatementsChecked`, and `tiling2ExpectedArgs` hold on `pins`,
3. There exists an extracted inner aggregation root `rootInner : ByteNode` sitting at exact path
   `List.replicate (m + 1) 0` (`nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner)`),
   with **`Valid l (.inner rootInner)`** preserved,
4. **Every single hop `i : Fin (m + 1)`** (down to `i = 0` = `rootInner`!) is backed by an extracted
   proof `bn_i` verified by `verifyMultiStarkProofPureF = 1` with exact verifying-key bytes
   (`i = 0 → kb = encodeKey kA`, `i = j.succ → kb = (hops j.castSucc).vkBytes`) and exact claims
   `cb i` (`rootInner.1 = encodeKey kA`, `rootInner.2.1 = cb 0`), TOGETHER WITH
   **`IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner`** and an active accepting
   `MultiStark::ix_aggr` execution witnessing `projectMultiHopInnerCh ch l rootInner` (**blocking
   `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode` disjunct!**), up to a concrete target-scoped
   256-bit BLAKE3 second-preimage collision `MultiHopExtractSecondPreimage hops kA vkDig cb`, AND
5. `¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l` holds on the extracted depth-`d` inner
   aggregation tree! -/
def MultiHopExtractedChainValid {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (hops : Fin (m + 1) → ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  ShippedHopsBindPins kA hops pins ∧
  vkDig 0 = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash ∧
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ) ∧
  HopChainValid (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0))
    (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  chainHopStatementsChecked (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (vkDig (Fin.last m), Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m))) ∧
  tiling2ExpectedArgs true (List.ofFn pins) (vkDig 0) (Cryptix.CertiFRI.P3.blake3 (cb 0)) =
    some (compressWrapStatementArgs (vkDig (Fin.last m)) (Cryptix.CertiFRI.P3.blake3 (cb (Fin.last m)))) ∧
  ∃ rootInner : ByteNode,
    nodeAt ch l n₀ (List.replicate (m + 1) 0) = some (.inner rootInner) ∧
    Valid l (.inner rootInner) ∧
    (((∀ i : Fin (m + 1),
        ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
          kb.size < 2 ^ 64 ∧
          (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
          (∀ j : Fin m, i = j.succ → kb = (hops j.castSucc).vkBytes) ∧
          (i = 0 → kb = encodeKey kA) ∧
          digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
          digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
          verifyMultiStarkProofPureF fuel sd cd
            (WireBridge.ofBytes kb.data.toList)
            (WireBridge.ofBytes (cb i).data.toList)
            (WireBridge.ofBytes pb.data.toList) = 1) ∧
      rootInner.1 = encodeKey kA ∧
      (_root_.AddressV05.blake3Pure rootInner.1).hash = vkDig 0 ∧
      rootInner.2.1 = cb 0 ∧
      IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner ∧
      (∃ (value : Aiur.SourceValue Fp) (heap : Aiur.Heap Fp)
         (calls : List (Aiur.Generic.SourceSemantics.Call Fp)),
        preparedA.ObsFn Ix.Cert.Aggr.ixAggrEntry (argsOf rootInner.2.1) value heap calls ∧
        execChildren calls (projectMultiHopInnerCh ch l rootInner))) ∨
    MultiHopExtractSecondPreimage hops kA vkDig cb) ∧
    ¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l

/-- Failure event for single-final-proof `(m + 1)`-hop recursive extraction:
live final-proof claim holds yet `MultiHopExtractedChainValid` fails! -/
def MultiHopExtractedFails {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (hops : Fin (m + 1) → ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (R : Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  match n₀ with
  | .finalHop _ finalCp =>
    ShippedFinalOnlyLiveClaimHolds kA (hops (Fin.last m)) finalCp pins vkDig cb R ∧
    ¬ MultiHopExtractedChainValid hops pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l
  | .midHop _ _ => False
  | .inner _ => False

theorem Internal.nodeAt_append {X : Type} {Y : X → Type} {Node : Type}
    (ch : Log Y → Node → List Node) (l : Log Y) (n₀ n₁ : Node) (p q : List ℕ)
    (h1 : nodeAt ch l n₀ p = some n₁) :
    nodeAt ch l n₀ (p ++ q) = nodeAt ch l n₁ q := by
  induction p generalizing n₀ with
  | nil =>
    simp only [nodeAt, Option.some.injEq] at h1
    subst h1
    rfl
  | cons i p ih =>
    simp only [List.cons_append, nodeAt] at h1 ⊢
    cases hget : (ch l n₀)[i]? with
    | none => simp [hget] at h1
    | some c =>
      simp only [hget] at h1
      exact ih c h1

theorem Internal.vkDig_size_32 {m : ℕ} {pins : Fin m → OuterHopPin} {vkDig : Fin (m + 1) → ByteArray}
    (hvk0 : (vkDig 0).size = 32)
    (hpinSz : ∀ i : Fin m, (pins i).vkDigest.size = 32)
    (hvkStep : ∀ i : Fin m, vkDig i.succ = (pins i).vkDigest) :
    ∀ i : Fin (m + 1), (vkDig i).size = 32 := by
  intro i
  refine Fin.cases hvk0 (fun j => ?_) i
  rw [hvkStep j]
  exact hpinSz j

/-- **Inductive `(m + 1)`-hop recursive extraction unwinding (`multiHop_mid_unwind`):**
starting from any valid `.midHop ⟨k, hk⟩ bn` at depth `m - k` whose claims equal `cb ⟨k + 1, _⟩`,
inductively unwinds all remaining `k + 1` hops down to `.inner rootInner` at relative path
`List.replicate (k + 1) 0`, extracting verified proofs for every hop `0 .. k` (with hop `0` landing
directly on `rootInner`) up to a concrete target-scoped 256-bit BLAKE3 second-preimage collision
`∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)`! -/
private theorem multiHop_mid_unwind {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {l : Log ByteAns} {vkDig cb : Fin (m + 1) → ByteArray}
    (hvkSz : ∀ i : Fin (m + 1), (vkDig i).size = 32)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    (hcbSz : ∀ i : Fin (m + 1), (cb i).size < 2 ^ 35)
    (hwit : ∀ n, Valid l n → ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l n)) :
    ∀ (k : ℕ) (hk : k < m) (bn : ByteNode),
      (∀ p n, p.length ≤ k + 1 → nodeAt ch l (.midHop ⟨k, hk⟩ bn) p = some n → Valid l n) →
      (bn.2.1 = cb ⟨k + 1, by omega⟩ ∨
        ∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) →
      ∃ rootInner : ByteNode,
        nodeAt ch l (.midHop ⟨k, hk⟩ bn) (List.replicate (k + 1) 0) = some (.inner rootInner) ∧
        (((∀ j : Fin (m + 1), j.val ≤ k →
            ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
              kb.size < 2 ^ 64 ∧
              (_root_.AddressV05.blake3Pure kb).hash = vkDig j ∧
              digest8OfWords sd = packDigest8V05 ⟨vkDig j⟩ ∧
              digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb j)) ∧
              verifyMultiStarkProofPureF fuel sd cd
                (WireBridge.ofBytes kb.data.toList)
                (WireBridge.ofBytes (cb j).data.toList)
                (WireBridge.ofBytes pb.data.toList) = 1) ∧
          (_root_.AddressV05.blake3Pure rootInner.1).hash = vkDig 0 ∧
          rootInner.2.1 = cb 0) ∨
        (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i))) := by
  intro k
  induction k with
  | zero =>
    intro hk bn hall hbn
    have hVal : Valid l (.midHop ⟨0, hk⟩ bn) := hall [] _ (Nat.zero_le _) rfl
    have hw := hwit (.midHop ⟨0, hk⟩ bn) hVal (by simp [MultiHopExtractLeaf])
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨rootInner, hch, hMid⟩ := hw
    refine ⟨rootInner, ?_, ?_⟩
    · simp [List.replicate, nodeAt, hch]
    · rcases hbn with hcbEq | hCol
      · have hstep0 : outerHopPinClaimsBytes (pins ⟨0, hk⟩) (vkDig 0)
            (Cryptix.CertiFRI.P3.blake3 (cb 0)) = some bn.2.1 := by
          rw [hcbEq]
          exact hcbStep ⟨0, hk⟩
        rcases hMid (vkDig 0) (cb 0) (hvkSz 0) (hcbSz 0) hstep0 with hCW | hCol
        · rcases compressWrapNodeWitnesses_knownTarget (hvkSz 0) (hcbSz 0) hCW with
            ⟨hkb, hdig, hcbR, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
          · refine Or.inl ⟨fun j hj => ?_, hdig, hcbR⟩
            have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
            subst hj0
            exact ⟨rootInner.1, rootInner.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
          · exact Or.inr ⟨0, hCol⟩
        · exact Or.inr ⟨0, hCol⟩
      · exact Or.inr hCol
  | succ k' ih =>
    intro hk bn hall hbn
    have hVal : Valid l (.midHop ⟨k' + 1, hk⟩ bn) := hall [] _ (Nat.zero_le _) rfl
    have hw := hwit (.midHop ⟨k' + 1, hk⟩ bn) hVal (by simp [MultiHopExtractLeaf])
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨childBn, hch, hMid⟩ := hw
    have hallChild : ∀ p n, p.length ≤ k' + 1 →
        nodeAt ch l (.midHop ⟨k', by omega⟩ childBn) p = some n → Valid l n := by
      intro p n hp hn
      refine hall (0 :: p) n (by simp; omega) ?_
      simp only [nodeAt, hch, List.getElem?_cons_zero]
      exact hn
    have hstepNext :
        (childBn.1.size < 2 ^ 64 ∧
          (_root_.AddressV05.blake3Pure childBn.1).hash = vkDig ⟨k' + 1, by omega⟩ ∧
          childBn.2.1 = cb ⟨k' + 1, by omega⟩ ∧
          ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
            digest8OfWords sd = packDigest8V05 ⟨vkDig ⟨k' + 1, by omega⟩⟩ ∧
            digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb ⟨k' + 1, by omega⟩)) ∧
            verifyMultiStarkProofPureF fuel sd cd
              (WireBridge.ofBytes childBn.1.data.toList)
              (WireBridge.ofBytes (cb ⟨k' + 1, by omega⟩).data.toList)
              (WireBridge.ofBytes childBn.2.2.data.toList) = 1) ∨
        (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
      rcases hbn with hcbEq | hCol
      · have hstep : outerHopPinClaimsBytes (pins ⟨k' + 1, hk⟩)
            (vkDig ⟨k' + 1, by omega⟩) (Cryptix.CertiFRI.P3.blake3 (cb ⟨k' + 1, by omega⟩)) =
            some bn.2.1 := by
          rw [hcbEq]
          exact hcbStep ⟨k' + 1, hk⟩
        rcases hMid (vkDig ⟨k' + 1, by omega⟩) (cb ⟨k' + 1, by omega⟩)
            (hvkSz ⟨k' + 1, by omega⟩) (hcbSz ⟨k' + 1, by omega⟩) hstep with hCW | hCol
        · exact (compressWrapNodeWitnesses_knownTarget
            (hvkSz ⟨k' + 1, by omega⟩) (hcbSz ⟨k' + 1, by omega⟩) hCW).imp
            id (fun hCol => ⟨⟨k' + 1, by omega⟩, hCol⟩)
        · exact Or.inr ⟨⟨k' + 1, by omega⟩, hCol⟩
      · exact Or.inr hCol
    have hchildCb : childBn.2.1 = cb ⟨k' + 1, by omega⟩ ∨
        ∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i) :=
      hstepNext.imp (fun h => h.2.2.1) id
    obtain ⟨rootInner, hpath, hrest⟩ := ih (by omega) childBn hallChild hchildCb
    refine ⟨rootInner, ?_, ?_⟩
    · rw [List.replicate_succ]
      simp only [nodeAt, hch, List.getElem?_cons_zero]
      exact hpath
    · rcases hstepNext with ⟨hkb, hdig, _, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
      · rcases hrest with ⟨hPrev, hrootVk, hrootCb⟩ | hCol
        · refine Or.inl ⟨fun j hj => ?_, hrootVk, hrootCb⟩
          rcases Nat.lt_or_eq_of_le hj with hlt | heq
          · exact hPrev j (by omega)
          · have hjEq : j = ⟨k' + 1, by omega⟩ := Fin.ext heq
            rw [hjEq]
            exact ⟨childBn.1, childBn.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
        · exact Or.inr hCol
      · exact Or.inr hCol

/-- Raw `(m + 1)`-hop extraction helper unwinding `.finalHop ko finalCp` down to `.inner rootInner`
at path `List.replicate (m + 1) 0` and verifying every hop's hash/claims up to a target-scoped
`CompressWrapStatementSecondPreimage` collision. -/
theorem Internal.multiHop_extract_raw {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {l : Log ByteAns} {ko : Digest} {finalCp : ByteArray × ByteArray} {d : ℕ}
    (hvkSz : ∀ i : Fin (m + 1), (vkDig i).size = 32)
    (hcbStep : ∀ i : Fin m,
      outerHopPinClaimsBytes (pins i) (vkDig i.castSucc) (Cryptix.CertiFRI.P3.blake3 (cb i.castSucc)) =
        some (cb i.succ))
    (hcbSz : ∀ i : Fin (m + 1), (cb i).size < 2 ^ 35)
    (hRname : R.name = hLast.toCompressWrapNarrowHop.extName)
    (hRargs : R.args =
      [IxVM.Refinement.digest8Value zeroDigest8,
       IxVM.Refinement.digest8Value (compressWrapStmtDigest (vkDig (Fin.last m)) (cb (Fin.last m)))])
    (hClaimsEq : batchClaimsFp (hLast.toCompressWrapNarrowHop.preambleOf finalCp) =
      requestClaimRows hLast.toCompressWrapNarrowHop.base.S
        hLast.toCompressWrapNarrowHop.base.idOf R.root)
    (hall : ∀ p n, p.length ≤ (m + 1) + d →
      nodeAt ch l (.finalHop ko finalCp) p = some n → Valid l n)
    (hwit : ∀ l' n, Valid l' n → ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l' n)) :
    ∃ rootInner : ByteNode,
      nodeAt ch l (.finalHop ko finalCp) (List.replicate (m + 1) 0) = some (.inner rootInner) ∧
      (((∀ i : Fin (m + 1),
          ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
            kb.size < 2 ^ 64 ∧
            (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
            digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
            digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
            verifyMultiStarkProofPureF fuel sd cd
              (WireBridge.ofBytes kb.data.toList)
              (WireBridge.ofBytes (cb i).data.toList)
              (WireBridge.ofBytes pb.data.toList) = 1) ∧
        (_root_.AddressV05.blake3Pure rootInner.1).hash = vkDig 0 ∧
        rootInner.2.1 = cb 0) ∨
      (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i))) := by
  have hRootVal : Valid l (.finalHop ko finalCp) := hall [] _ (Nat.zero_le _) rfl
  have hwRoot := hwit l (.finalHop ko finalCp) hRootVal (by simp [MultiHopExtractLeaf])
  cases m with
  | zero =>
    simp only [MultiHopWitnessedRel] at hwRoot
    obtain ⟨rootInner, hchRoot, hFinal⟩ := hwRoot
    have hCW := hFinal.2 (compressWrapStmtDigest (vkDig 0) (cb 0)) R hRname hRargs hClaimsEq
    have hpath : nodeAt ch l (.finalHop ko finalCp) (List.replicate 1 0) = some (.inner rootInner) := by
      simp [List.replicate, nodeAt, hchRoot]
    refine ⟨rootInner, hpath, ?_⟩
    rcases compressWrapNodeWitnesses_knownTarget (hvkSz 0) (hcbSz 0) hCW with
      ⟨hkb, hdig, hcbR, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
    · refine Or.inl ⟨fun i => ?_, hdig, hcbR⟩
      have hi0 : i = 0 := Fin.ext (by omega)
      subst hi0
      exact ⟨rootInner.1, rootInner.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
    · exact Or.inr ⟨0, hCol⟩
  | succ m' =>
    simp only [MultiHopWitnessedRel] at hwRoot
    obtain ⟨bnTop, hchRoot, hFinal⟩ := hwRoot
    have hCW := hFinal.2 (compressWrapStmtDigest (vkDig (Fin.last (m' + 1))) (cb (Fin.last (m' + 1))))
      R hRname hRargs hClaimsEq
    have hTopStep := compressWrapNodeWitnesses_knownTarget
      (hvkSz (Fin.last (m' + 1))) (hcbSz (Fin.last (m' + 1))) hCW
    have hallMid : ∀ p n, p.length ≤ m' + 1 →
        nodeAt ch l (.midHop ⟨m', by omega⟩ bnTop) p = some n → Valid l n := by
      intro p n hp hn
      refine hall (0 :: p) n (by simp; omega) ?_
      simp only [nodeAt, hchRoot, List.getElem?_cons_zero]
      exact hn
    have hbnTopCb : bnTop.2.1 = cb ⟨m' + 1, by omega⟩ ∨
        ∃ i : Fin (m' + 2), CompressWrapStatementSecondPreimage (vkDig i) (cb i) :=
      hTopStep.imp (fun h => h.2.2.1) (fun hCol => ⟨Fin.last (m' + 1), hCol⟩)
    obtain ⟨rootInner, hpathMid, hMidRes⟩ :=
      multiHop_mid_unwind hvkSz hcbStep hcbSz (hwit l) m' (Nat.lt_succ_self m') bnTop hallMid hbnTopCb
    have hpath : nodeAt ch l (.finalHop ko finalCp) (List.replicate (m' + 2) 0) =
        some (.inner rootInner) := by
      rw [List.replicate_succ]
      simp only [nodeAt, hchRoot, List.getElem?_cons_zero]
      exact hpathMid
    refine ⟨rootInner, hpath, ?_⟩
    rcases hTopStep with ⟨hkb, hdig, _, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
    · rcases hMidRes with ⟨hPrev, hrootVk, hrootCb⟩ | hCol
      · refine Or.inl ⟨fun i => ?_, hrootVk, hrootCb⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
        · exact hPrev i (by omega)
        · have hiEq : i = Fin.last (m' + 1) := Fin.ext heq
          subst hiEq
          exact ⟨bnTop.1, bnTop.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
      · exact Or.inr hCol
    · exact Or.inr ⟨Fin.last (m' + 1), hCol⟩

/-- **Master deterministic `(m + 1)`-hop recursive extraction theorem
(`not_multiHopExtractedFails_of_valid`):**
from ONLY the single final outer STARK proof at `.finalHop ko finalCp` (NO intermediate `hopOut i`
and NO `rootI`!), under `InnerAggrKeyBound progA kA` and `ShippedHopsBindPins kA hops pins`, if
every node at depth `≤ (m + 1) + d` is valid, valid `.inner` leaves satisfy
`CompiledIxVMLeafValidFullVSet hΩ`, non-leaves satisfy `MultiHopWitnessedRel`, and leaves are
pruned, then `MultiHopExtractedFails` does NOT occur — preserving `Valid l (.inner rootInner)`,
`rootInner.1 = encodeKey kA`, `IsAggrNode kA kV rootInner ∧ ¬ IsVmNode kA kV rootInner`, an active
`MultiStark::ix_aggr` execution witness (blocking `AggrWitnessedRelFor`'s vacuous `¬ IsAggrNode`
disjunct), and exact per-hop verifying-key binding across ALL `hops 0 .. hops (m - 1)` (modulo
a concrete 256-bit BLAKE3 collision) for ANY `InnerFails` ruled out by
`¬ CompiledIxVMVSetFullConsumerFails`! -/
theorem not_multiHopExtractedFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {idxV : Nat}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {l : Log ByteAns} {ko : Digest} {finalCp : ByteArray × ByteArray} {d : ℕ}
    (hall : ∀ p n, p.length ≤ (m + 1) + d →
      nodeAt ch l (.finalHop ko finalCp) p = some n → Valid l n)
    (hleafV : ∀ l' n, Valid l' n → MultiHopExtractLeaf m kA kV n →
      MultiHopExtractLeafValidFullVSet m hΩ kA kV idxV n)
    (hwit : ∀ l' n, Valid l' n → ¬ MultiHopExtractLeaf m kA kV n →
      MultiHopWitnessedRel (hops (Fin.last m)) pins preparedA argsOf execChildren kA kV n (ch l' n))
    (hprune : ∀ l' n, MultiHopExtractLeaf m kA kV n → ch l' n = []) :
    ¬ MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV vkDig cb R
        InnerFails Valid ch (.finalHop ko finalCp) d l := by
  rintro ⟨hLive, hNotValid⟩
  obtain ⟨hvk0Eq, hpinSz, hvkStep, hcbStep, hcbSz, hRname, hRargs, hWitClaim⟩ := hLive
  have hvk0 : (vkDig 0).size = 32 := by
    rw [hvk0Eq]
    exact addressV05_blake3Pure_size _
  have hvkSz := Internal.vkDig_size_32 hvk0 hpinSz hvkStep
  have hHopVkBind : ∀ i : Fin m,
      (_root_.AddressV05.blake3Pure (hops i.castSucc).vkBytes).hash = vkDig i.succ :=
    fun i => (hHopsPins.1 i).trans (hvkStep i).symm
  obtain ⟨hHopValid, hClaimsEq⟩ := hWitClaim.batchClaimsFp_eq hvkStep hcbStep
  have hChk := chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep
  have hExp := tiling2ExpectedArgs_ofFn_eq pins vkDig cb hvk0 hpinSz hvkStep hcbStep
  obtain ⟨rootInner, hpath, hRaw⟩ :=
    Internal.multiHop_extract_raw hvkSz hcbStep hcbSz hRname hRargs hClaimsEq hall hwit
  have hallInner : ∀ p n, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some n → Valid l n := by
    intro p n hp hn
    refine hall (List.replicate (m + 1) 0 ++ p) n (by simp; omega) ?_
    rw [Internal.nodeAt_append ch l _ _ _ _ hpath]
    exact hn
  have hValInner : Valid l (.inner rootInner) :=
    hallInner [] (.inner rootInner) (Nat.zero_le _) rfl
  have hNotFull : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
      (projectMultiHopInnerCh ch) rootInner d l :=
    not_compiledIxVMVSetFullConsumerFails_of_valid hΩ
      (Valid := fun l' bn => Valid l' (.inner bn))
      (fun p n hp hn => hallInner p (.inner n) hp
        (nodeAt_projectMultiHopInnerCh_lift hallInner (hwit l) (hprune l) hp hn))
      (fun l' n hv hVm => hleafV l' (.inner n) hv hVm)
  refine hNotValid ⟨hHopsPins, hvk0Eq, hHopVkBind, hHopValid, hChk, hExp,
    rootInner, hpath, hValInner, ?_, hImp _ _ _ _ hNotFull⟩
  by_cases hCol : MultiHopExtractSecondPreimage hops kA vkDig cb
  · exact Or.inr hCol
  · have hNoStmt : ∀ i : Fin (m + 1), ¬ CompressWrapStatementSecondPreimage (vkDig i) (cb i) :=
      fun i hi => hCol (Or.inl ⟨i, hi⟩)
    have hNoKa : ∀ x : ByteArray,
        (_root_.AddressV05.blake3Pure x).hash = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash →
        x = encodeKey kA := by
      intro x hx
      by_contra hne
      exact hCol (Or.inr (Or.inl ⟨x, hne, Internal.addr_eq_of_hash_eq hx⟩))
    have hNoHop : ∀ (j : Fin m) (x : ByteArray),
        (_root_.AddressV05.blake3Pure x).hash =
          (_root_.AddressV05.blake3Pure (hops j.castSucc).vkBytes).hash →
        x = (hops j.castSucc).vkBytes := by
      intro j x hx
      by_contra hne
      exact hCol (Or.inr (Or.inr ⟨j, x, hne, Internal.addr_eq_of_hash_eq hx⟩))
    rcases hRaw with ⟨hAll, hrootDig, hrootCb⟩ | ⟨i, hColI⟩
    · have hrootEq : rootInner.1 = encodeKey kA :=
        hNoKa rootInner.1 (hrootDig.trans hvk0Eq)
      obtain ⟨hAggr, hNotVm⟩ := hAggrKey.isAggrNode_of_eq_encodeKey hrootEq
      obtain ⟨cs', hcs, hAggrWit⟩ := hwit l (.inner rootInner) hValInner hNotVm
      have hproj : projectMultiHopInnerCh ch l rootInner = cs' := by
        unfold projectMultiHopInnerCh
        rw [hcs, Internal.filterMap_map_multiHop_inner]
      refine Or.inl ⟨fun i => ?_, hrootEq, hrootDig, hrootCb, hAggr, hNotVm, ?_⟩
      · obtain ⟨kb, pb, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩ := hAll i
        refine ⟨kb, pb, fuel, sd, cd, hkb, hdig, ?_, ?_, hsd, hcd, hp⟩
        · intro j hij
          subst hij
          exact hNoHop j kb (hdig.trans (hHopVkBind j).symm)
        · intro hi0
          subst hi0
          exact hNoKa kb (hdig.trans hvk0Eq)
      · rw [hproj]
        exact aggrWitnessedRelFor_active_of_isAggrNode hAggr hAggrWit
    · exact False.elim (hNoStmt i hColI)

end MultiHopUnchaining


section SharedKeyRootHelpers

theorem Internal.keyWith_check_of_root {k : Key} {r : Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (keyWith k d).check = true := by
  have h1 : (keyWith k d).check = (keyWith k r).check := by
    unfold Key.check keyWith
    rfl
  rw [h1, VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
  exact hck

theorem Internal.zkKeyWith_check_of_root {k : ZkKey} {r : Digest}
    (hroot : k.key.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (KeygenZk.zkKeyWith k d).check = true := by
  have h1 : (KeygenZk.zkKeyWith k d).check = (KeygenZk.zkKeyWith k r).check := by
    unfold ZkKey.check KeygenZk.zkKeyWith
    rfl
  rw [h1, VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
  exact hck

end SharedKeyRootHelpers

end Refine.EndToEnd.CompiledIxVMOuterExtract
