import Ix.Cert.Aggr.RelativizedRom
import Ix.Cert.Aggr.EntryGatedWeak
import Ix.Cert.Aggr.PrefixSim
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.EndToEnd.AcceptedSoundFixed

set_option autoImplicit false
attribute [local irreducible] npowRec
set_option exponentiation.threshold 300

/-! # Unified 1-Hop Relativized-ROM Outer-to-Inner Extraction (`Refine.EndToEnd.OuterRelExtract`)

Eliminates `Ix.Cert.Aggr.Recursion.ChildKnowledgeAfter` from single-hop outer-to-inner extraction
over `CompiledIxVMOuterExtract.OuterExtractNode` using the named, adversary-independent
relativized-ROM engine of `Ix.Cert.Aggr.RelativizedRom` paired with CertiFRI's simultaneous weak
pinned extractor (`Ix.Cert.Aggr.EntryGatedWeak`, `Ix.Cert.Aggr.PrefixSim`).

In `CompiledIxVMOuterExtract.outerOnlyRomVerifier`, every `.inner _` node unconditionally returns
`false`, which forced the recursive step into the abstract `ChildKnowledgeAfter` assumption. This
module replaces that stub with a unified dispatching verifier (`outerUnifiedRomVerifier`) and
recursive system (`outerUnifiedRecSystem`) sending:

- `.outer ko cp` to the terminal outer single-proof verifier (`specO.verifyO`, e.g. transparent
  `OuterCompact` `.v6Single` or hiding `OuterCompact` `.v6ZkSingle`);
- `.inner bn` to an inner `RomVerifier ByteAns ByteNode` (instantiated with the entry-gated weak
  two-key pinned verifier `EntryGatedWeak.twoKeyEntryRecSystemWeak`, using `fixedCheckWeakOf` with
  `qlog = fun _ => 0` matching the in-circuit verifier).

On the adversary's single outer proof root `.outer ko cp`, running the online `experiment` of
`outerUnifiedRomVerifier` is definitionally equal to `byteExperiment specO.verifyO`: zero inner
verifier queries execute online, and the adversary outputs only `(claimsOuter, proofOuter)` (never
an inner root). The `.inner` verifier runs strictly offline against the already-recorded oracle log
`l` inside `RelativizedValid` and `BadLog`.

## Structure

1. **Unified verifier, recursive system, and `OuterRelativized`:**
   - `outerUnifiedRomVerifier`, `outerUnifiedRecSystem`, `outerUnifiedRecSystemTwoKeyWeak`;
   - Exact acceptance and outcome equivalences (`outerUnifiedRomVerifier_accepts_outer_iff`,
     `outerUnifiedRomVerifier_accepts_inner_iff`, `outerUnifiedRomVerifier_outcome_outer_iff`,
     `outerUnifiedRomVerifier_outcome_inner_iff`) and the definitional online-experiment identity
     `experiment_outerUnified_eq_byteExperiment`;
   - `OuterRelativized` separating the outer-to-inner hop (`outerStays`) from the inner recursive
     tree (`innerRel : Relativized R_inner`), together with the exact equivalence
     `outerRelativized_iff_relativized` and deterministic lifting `outerUnifiedAcceptedSound` /
     `outerCompactChildren`.
2. **`BadLog` decomposition and generic two-phase extraction engine:**
   - `badLog_outerUnified_iff` and `outerUnified_simKnowledgeSoundLoad`;
   - `all_relativizedValid_outerUnified_of_root`: because every child of `.outer` lies in `.inner`,
     depth-independent induction needs only single-root validity (`specO.OuterStmt ko cp`) at the
     root plus `¬ BadLog R_inner.verifier R_inner.Good l` across the entire inner subtree — avoiding
     both `ChildKnowledgeAfter` and any `setupO`-rerun loss on the outer verifier;
   - `outer_relativized_sound_logged_generic` (directly in `experiment`, under
     `ValidTreeCallsLogged`) and `outer_relativized_sound_generic` (in `resolveTree`, under
     `ValidTreeOracleConsistent`, adding `1 / 2 ^ 256` with zero factor in depth `d`, branching
     factor, or node count), using the named adversary-independent extractor
     `(RelativizedValid R, pruneLeaves Leaf R.children)`.
3. **Parametric, transparent `OuterCompact`, hiding `OuterCompact` (`v6-zk`), and 3-stage bounds:**
   - `outer_relativized_extract_core` and `outer_relativized_extract_core_logged` (combining any
     single-outer bound `errO` with the 123-bit weak two-key simultaneous bound via
     `EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`);
   - `outer_compact_relativized_extract_core` and `_logged` (124-bit transparent imported
     `OuterCompact` + 123-bit inner weak bound);
   - `outer_zk_relativized_extract_core` and `_logged` (123.7-bit hiding imported `OuterCompact`
     via `outerVerify_zk_source_sound_bits_123_7_closed`, soundness-only with no privacy/hiding
     claim, + 123-bit inner weak bound);
   - `outer_relativized_extract_threeStage_core` (independent `pairSetup setupAV specO.setupO`,
     commuting `setupAV` past `specO.setupO` via `CompiledIxVMOuterE2E.prob_bind_comm`) and
     `outer_relativized_extract_dependentInner_core` (dependent 2-stage inner keygen via
     `PrefixSim.dependentTwoKey_rootAndPlainDigest_sim_tight_weak` paired with independent
     `specO.setupO`).
4. **Fixed-IxVM-key specializations (inner `AcceptedSound` discharged):**
   - `outer_relativized_extract_fixed_ixvm_aggr` and `_logged`, plus
     `outer_zk_relativized_extract_fixed_ixvm_aggr` and `outer_relativized_extract_fixed_weak`,
     discharging inner `AcceptedSound` from `AcceptedSoundFixed.acceptedSound_fixed_weak` and
     `AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak` and plugging directly into
     `OuterCompactStepWitnessed`, `InnerAggrKeyBound`, `OuterInnerWitnessedRel`, and
     `OuterExtractedInnerFails`.
5. **Non-vacuity and negative controls:**
   - Distinguishing `outerUnifiedRomVerifier` from both `outerOnlyRomVerifier` (which rejects every
     `.inner` node) and a trivial accept-all verifier (which accepts nodes rejected by `vInner`);
   - Refuting `OuterRelativized` on either a rejected outer-to-inner child or a non-relativized
     inner system;
   - `outerRelativized_honest_nonvacuous`: nontrivial oracle-querying 1-hop outer+inner system
     satisfying all hypotheses of the generic extraction theorem with acceptance probability `1`,
     oracle-consistent failure bound `1 / 2 ^ 256 < 1`, and logged failure bound `0 < 1`.

## Remaining Scope Boundaries

- **Relativized ROM heuristic:** In-circuit BLAKE3 calls inside the outer verifier circuit and the
  inner recursive verifier circuit are modeled as oracle gates querying the shared random oracle `G`
  (recorded in `outerCalls` / `R_inner.calls` and constrained by `ValidTreeOracleConsistent` or
  `ValidTreeCallsLogged`), and `OuterRelativized` remains an explicit hypothesis discharged when
  supplying the outer-to-inner and inner-to-inner oracle-gate bridges.
- **Dependent outer keygen:** `outer_relativized_extract_dependentInner_core` handles dependent
  2-stage inner keygen (`kV → (dV, hV) → (kA, sysA, TA)`) paired with an *independent* outer setup
  `specO.setupO` (matching `MultiStark.recursionProgram`, which takes inner VK and claim digests as
  public inputs rather than baking them into the outer key). Dependent-prefix tight extraction where
  the outer `.v6Single` or `.v6ZkSingle` key itself depends on earlier keygen stages is not yet
  instantiated in `Ix.Cert.Aggr.PrefixSim`.
- **Hiding (`v6-zk`) status:** `outer_zk_relativized_extract_core` and its fixed-key corollary
  compose single-verifier classical byte-ROM soundness (`123.7` bits) only; they make no
  zero-knowledge, privacy, or hiding claim for the shipped prover.

Every declaration lists all type and hypothesis binders explicitly (no section `variable`s).
-/

namespace Refine.EndToEnd.OuterRelExtract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open Cryptix.CertiFRI Cryptix.CertiFRI.P3 Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink Cryptix.CertiFRI.P3.ByteLinkPinned
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.VerifyBytesCompactSingle
open Cryptix.CertiFRI.P3.VerifyBytesZkKeyed Cryptix.CertiFRI.P3.VerifyBytesZkSingleKeyed
open Cryptix.CertiFRI.P3.CompactZkTransfer Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAcceptedWith)
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey PinnedBatch compactSingleOf)
open Cryptix.CertiFRI.P3.ByteFaithful (ZkSingleAttempt)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.OuterCompact
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes)
open Ix.Cert.ProgramBridge
open Ix.Cert.IxVMBridge (Digest8)
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion hiding Relativized
open Ix.Cert.Aggr.RecursionPinned Ix.Cert.Aggr.RecursionIx
open Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionPcdIx
open Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.RecursionPcdDepth
open Ix.Cert.Aggr.MultiStarkAggrPcd
  (AggrWitnessedRelFor logInvalidAcceptedWeak_of_fixedNodeWeak)
open Ix.Cert.Aggr.EntryGatedWeak
  (twoKeyEntryRecSystemWeak twoKeyEntryRecSystemWeak_sim_knowledge_bits_123)
open Ix.Cert.Aggr.RelativizedRom
  (BadLog SimKnowledgeSoundLoad RelativizedValid Relativized
   ValidTreeOracleConsistent ValidTreeCallsLogged treeCalls queryAll resolveWith resolveTree
   outcome_resolveWith outcome_queryAll_mem mem_treeCalls_of_nodeAt
   prob_resolveWith_fst prob_unlogged_pairs_le_inv_card prob_unlogged_digest_le
   all_relativizedValid_of_not_badLog badLog_of_gate)
open Ix.Cert.Aggr.PrefixSim
  (keygenRootAndPlainDigest prefixSimBound dependentTwoKey_rootAndPlainDigest_sim_tight_weak)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Refine.Outer
  (OuterMirrorLenientHolds outerVerify_source_sound_closed
   outerVerify_zk_source_sound_bits_123_7_closed)
open Refine.Aggr.FixedTraversal (StaticPolicy)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (CompiledIxVMLeafValidFullVSet CompiledIxVMVSetFullConsumerFails)
open Refine.EndToEnd.CompiledIxVMOuterE2E
  (ThreeStageOuterSpec outerTransparentImportedSpec outerZkImportedSpec
   jointOuterAdv jointInnerAdv jointInnerAdv_queryBound prob_bind_comm DLookupInvariant
   outerImported_tightBound_bits_124 outerLink_fixedTraceOk_of_check
   outer123_add_aggr123_le outer124_add_aggr123_le outer123_7_add_aggr123_le)
open Refine.EndToEnd.CompiledIxVMOuterExtract
  (OuterExtractNode outerOnlyRomVerifier
   outerTransparent_outcome_accepts_implies_true outerZk_outcome_accepts_implies_true
   OuterCompactStepWitnessed exists_outerCompactStepWitnessed_of_mirrorLenient
   InnerAggrKeyBound OuterExtractLeaf OuterExtractLeafValidFullVSet
   OuterInnerWitnessedRel OuterExtractedInnerFails not_outerExtractedInnerFails_of_valid)
open Refine.EndToEnd.AcceptedSoundFixed
  (claimArgsOf FixedInnerWitnessed FixedExecChildren fixedWeakSelector
   acceptedSound_fixed_weak acceptedSound_fixed_weak_compiledCap
   acceptedSound_aggrWitnessedRelFor_fixed_weak)

universe u

/-! ## Section 1: Unified 1-Hop `RomVerifier`, `RecSystem`, and `OuterRelativized` -/

/-- **Unified 1-hop ROM verifier on `OuterExtractNode`:** dispatches `.outer ko cp` to the terminal
outer single-proof verifier `specO.verifyO` and `.inner bn` to `vInner`. Unlike
`outerOnlyRomVerifier`, `.inner` nodes are verified genuinely rather than rejected with `false`. -/
def outerUnifiedRomVerifier {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode) :
    RomVerifier ByteAns OuterExtractNode where
  verdict G
    | .outer ko cp => V G (specO.attemptO ko cp)
    | .inner bn => vInner.verdict G bn
  verifyM
    | .outer ko cp => specO.verifyO (specO.attemptO ko cp)
    | .inner bn => vInner.verifyM bn
  queries := max specO.queryBoundVerifyO vInner.queries
  run_eq n G := by
    cases n with
    | outer ko cp => exact hvO.run_eq (specO.attemptO ko cp) G
    | inner bn => exact vInner.run_eq bn G
  queryBound n := by
    cases n with
    | outer ko cp => exact (hvO.queryBound (specO.attemptO ko cp)).mono (Nat.le_max_left _ _)
    | inner bn => exact (vInner.queryBound bn).mono (Nat.le_max_right _ _)

/-- The query bound of `outerUnifiedRomVerifier` is `max specO.queryBoundVerifyO vInner.queries`. -/
theorem outerUnifiedRomVerifier_queries {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode) :
    (outerUnifiedRomVerifier specO hvO vInner).queries =
      max specO.queryBoundVerifyO vInner.queries :=
  rfl

/-- Exact acceptance characterization of `outerUnifiedRomVerifier` on `.outer` nodes. -/
theorem outerUnifiedRomVerifier_accepts_outer_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (l : Log ByteAns) (ko : Digest) (cp : ByteArray × ByteArray) :
    Accepts (outerUnifiedRomVerifier specO hvO vInner) l (.outer ko cp) ↔
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) :=
  Iff.rfl

/-- Exact acceptance characterization of `outerUnifiedRomVerifier` on `.inner` nodes. -/
theorem outerUnifiedRomVerifier_accepts_inner_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (l : Log ByteAns) (bn : ByteNode) :
    Accepts (outerUnifiedRomVerifier specO hvO vInner) l (.inner bn) ↔
      Accepts vInner l bn :=
  Iff.rfl

/-- Exact `Outcome` characterization of `outerUnifiedRomVerifier` on `.outer` nodes. -/
theorem outerUnifiedRomVerifier_outcome_outer_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (l l' : Log ByteAns) (b : Bool) (ko : Digest) (cp : ByteArray × ByteArray) :
    Outcome ((outerUnifiedRomVerifier specO hvO vInner).verifyM (.outer ko cp)) l b l' ↔
      Outcome (specO.verifyO (specO.attemptO ko cp)) l b l' :=
  Iff.rfl

/-- Exact `Outcome` characterization of `outerUnifiedRomVerifier` on `.inner` nodes. -/
theorem outerUnifiedRomVerifier_outcome_inner_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (l l' : Log ByteAns) (b : Bool) (bn : ByteNode) :
    Outcome ((outerUnifiedRomVerifier specO hvO vInner).verifyM (.inner bn)) l b l' ↔
      Outcome (vInner.verifyM bn) l b l' :=
  Iff.rfl

/-- **Exact definitional identity:** running `experiment` on `outerUnifiedRomVerifier` with root
`fun p => .outer p.1 (output p.2)` executes exclusively the single outer verifier `specO.verifyO`
(zero online inner verifier queries). -/
theorem experiment_outerUnified_eq_byteExperiment {AttO A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray) :
    experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
      (fun p => .outer p.1 (output p.2)) =
    byteExperiment specO.verifyO
      (specO.setupO.bind fun ko => (adv (specO.vkBytesO ko)).bind fun a => .pure (ko, a))
      (fun p => specO.attemptO p.1 (output p.2)) :=
  rfl

/-- **Unified 1-hop `RecSystem` on `OuterExtractNode`:** dispatches `.outer` nodes to `specO`,
`outerChildren`, and `outerCalls`, and `.inner` nodes to `R_inner`. Every emitted child lies in
`.inner`, so `.outer` can appear only at depth `0`. -/
def outerUnifiedRecSystem {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    RecSystem ByteAns OuterExtractNode where
  verifier := outerUnifiedRomVerifier specO hvO R_inner.verifier
  Good l
    | .outer ko cp => specO.OuterStmt ko cp
    | .inner bn => R_inner.Good l bn
  children l
    | .outer ko cp => (outerChildren l ko cp).map OuterExtractNode.inner
    | .inner bn => (R_inner.children l bn).map OuterExtractNode.inner
  calls l
    | .outer ko cp, .inner c => outerCalls l ko cp c
    | .inner bn, .inner c => R_inner.calls l bn c
    | _, .outer _ _ => []

/-- Instantiation of `outerUnifiedRecSystem` with the entry-gated weak two-key pinned system
`EntryGatedWeak.twoKeyEntryRecSystemWeak` (`fixedCheckWeakOf` on `kA` and `kV`). -/
noncomputable abbrev outerUnifiedRecSystemTwoKeyWeak {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (PA PV : Profile) (kA kV : Key) (msgsOf : ByteArray → ByteArray) (idxA : ℕ)
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (innerChildren : Log ByteAns → ByteNode → List ByteNode)
    (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    RecSystem ByteAns OuterExtractNode :=
  outerUnifiedRecSystem specO hvO
    (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV innerChildren innerCalls)
    outerChildren outerCalls

/-- `RelativizedValid` on an `.outer` node in `outerUnifiedRecSystem`. -/
theorem relativizedValid_outerUnified_outer_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (l : Log ByteAns) (ko : Digest) (cp : ByteArray × ByteArray) :
    RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l
        (.outer ko cp) ↔
      Outcome (specO.verifyO (specO.attemptO ko cp)) l true l ∧ specO.OuterStmt ko cp :=
  Iff.rfl

/-- `RelativizedValid` on an `.inner` node in `outerUnifiedRecSystem` coincides with
`RelativizedValid R_inner`. -/
theorem relativizedValid_outerUnified_inner_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (l : Log ByteAns) (bn : ByteNode) :
    RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l
        (.inner bn) ↔
      RelativizedValid R_inner l bn :=
  Iff.rfl

/-- **Split 1-hop relativized child-verification contract:** separates the outer-to-inner hop
(`outerStays`) from the inner recursive system (`innerRel : Relativized R_inner`). -/
structure OuterRelativized {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    Prop where
  /-- An accepted, witness-valid outer node verifies every extracted inner child whose recorded
  oracle-gate table is logged in `l`, making no fresh queries. -/
  outerStays : ∀ l ko cp,
    Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
    specO.OuterStmt ko cp →
    ∀ c ∈ outerChildren l ko cp,
      CallsLogged (outerCalls l ko cp c) l →
      Outcome (R_inner.verifier.verifyM c) l true l
  /-- The inner recursive system satisfies `Relativized R_inner`. -/
  innerRel : Relativized R_inner

/-- Exact equivalence between `OuterRelativized` and `Relativized` on `outerUnifiedRecSystem`. -/
theorem outerRelativized_iff_relativized {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns) :
    OuterRelativized specO hvO R_inner outerChildren outerCalls ↔
      Relativized (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) := by
  constructor
  · intro h
    refine ⟨fun l n hAcc hG c hc hlog => ?_⟩
    cases n with
    | outer ko cp =>
      obtain ⟨bn, hbn, rfl⟩ := List.mem_map.mp hc
      exact h.outerStays l ko cp hAcc hG bn hbn hlog
    | inner bn =>
      obtain ⟨bn', hbn', rfl⟩ := List.mem_map.mp hc
      exact h.innerRel.stays l bn hAcc hG bn' hbn' hlog
  · intro h
    refine ⟨fun l ko cp hAcc hG c hc hlog =>
        h.stays l (.outer ko cp) hAcc hG (.inner c) (List.mem_map_of_mem hc) hlog,
      ⟨fun l bn hAcc hG c hc hlog =>
        h.stays l (.inner bn) hAcc hG (.inner c) (List.mem_map_of_mem hc) hlog⟩⟩

/-- Every `OuterRelativized` proof lifts directly to `Relativized` on `outerUnifiedRecSystem`. -/
theorem OuterRelativized.toRelativized {AttO : Type}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (h : OuterRelativized specO hvO R_inner outerChildren outerCalls) :
    Relativized (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) :=
  (outerRelativized_iff_relativized specO hvO R_inner outerChildren outerCalls).mp h

/-- Canonical single-child selector for `OuterCompact`: whenever `OuterMirrorLenientHolds` holds on
`preambleOf cp`, returns the single inner `ByteNode` chosen from
`exists_outerCompactStepWitnessed_of_mirrorLenient`; otherwise returns `[]`. -/
noncomputable def outerCompactChildren
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest) :
    Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode := fun _ _ cp =>
  @dite _ (OuterMirrorLenientHolds (preambleOf cp)) (Classical.propDecidable _)
    (fun h => [Classical.choose (exists_outerCompactStepWitnessed_of_mirrorLenient preambleOf h)])
    (fun _ => [])

/-- `outerCompactChildren` satisfies `OuterCompactStepWitnessed` on every valid outer preamble. -/
theorem outerCompactChildren_spec
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (l : Log ByteAns) (ko : Digest) {cp : ByteArray × ByteArray}
    (hMir : OuterMirrorLenientHolds (preambleOf cp)) :
    ∃ rootInner : ByteNode,
      outerCompactChildren preambleOf l ko cp = [rootInner] ∧
      OuterCompactStepWitnessed preambleOf cp rootInner := by
  refine ⟨Classical.choose (exists_outerCompactStepWitnessed_of_mirrorLenient preambleOf hMir), ?_,
    Classical.choose_spec (exists_outerCompactStepWitnessed_of_mirrorLenient preambleOf hMir)⟩
  unfold outerCompactChildren
  exact dite_eq_left hMir

/-- Lifts an outer-step witness contract and `AcceptedSound R_inner` into `AcceptedSound` on
`outerUnifiedRecSystem`. -/
theorem outerUnifiedAcceptedSound {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {LeafInner HoldsInner : ByteNode → Prop}
    {WitInner : ByteNode → List ByteNode → Prop}
    {OuterWit : Digest → ByteArray × ByteArray → List ByteNode → Prop}
    (hOuterWit : ∀ l ko cp,
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      OuterWit ko cp (outerChildren l ko cp))
    (hInnerAcc : AcceptedSound R_inner LeafInner HoldsInner WitInner) :
    AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      (fun n => match n with | .outer _ _ => False | .inner bn => LeafInner bn)
      (fun n => match n with | .outer _ _ => True | .inner bn => HoldsInner bn)
      (fun n cs => match n with
        | .outer ko cp => ∃ cs', cs = cs'.map OuterExtractNode.inner ∧ OuterWit ko cp cs'
        | .inner bn => ∃ cs', cs = cs'.map OuterExtractNode.inner ∧ WitInner bn cs') := by
  refine ⟨fun l n hAcc hG hL => ?_, fun l n hAcc hG hL => ?_⟩
  · cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hInnerAcc.leaf l bn hAcc hG hL
  · cases n with
    | outer ko cp => exact ⟨outerChildren l ko cp, rfl, hOuterWit l ko cp hAcc hG⟩
    | inner bn => exact ⟨R_inner.children l bn, rfl, hInnerAcc.inner l bn hAcc hG hL⟩

/-- Specialization of `outerUnifiedAcceptedSound` targeting `OuterInnerWitnessedRel` directly. -/
theorem outerUnifiedAcceptedSound_outerInnerWitnessed {AttO : Type} {progA : Aiur.Modules.Program Fp}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) {HoldsInner : ByteNode → Prop}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hOuterWit : ∀ l ko cp,
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∃ rootInner : ByteNode,
        outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner)
    (hInnerAcc : AcceptedSound R_inner (IsVmNode kA kV) HoldsInner
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV)) :
    AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      (OuterExtractLeaf kA kV)
      (fun n => match n with | .outer _ _ => True | .inner bn => HoldsInner bn)
      (OuterInnerWitnessedRel preambleOf preparedA argsOf execChildren kA kV) := by
  refine ⟨fun l n hAcc hG hL => ?_, fun l n hAcc hG hL => ?_⟩
  · cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hInnerAcc.leaf l bn hAcc hG hL
  · cases n with
    | outer ko cp =>
      obtain ⟨rootInner, hch, hstep⟩ := hOuterWit l ko cp hAcc hG
      refine ⟨rootInner, ?_, hstep⟩
      simp [outerUnifiedRecSystem, hch]
    | inner bn => exact ⟨R_inner.children l bn, rfl, hInnerAcc.inner l bn hAcc hG hL⟩

/-! ## Section 2: `BadLog` Decomposition and Generic Two-Phase Relativized-ROM Engine -/

/-- `BadLog` on `outerUnifiedRomVerifier` decomposes into an accepted invalid `.outer` node or
`BadLog` on `vInner`. -/
theorem badLog_outerUnified_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    (Good : Log ByteAns → OuterExtractNode → Prop) (l : Log ByteAns) :
    BadLog (outerUnifiedRomVerifier specO hvO vInner) Good l ↔
      (∃ ko cp, Outcome (specO.verifyO (specO.attemptO ko cp)) l true l ∧
        ¬ Good l (.outer ko cp)) ∨
      BadLog vInner (fun l' bn => Good l' (.inner bn)) l := by
  constructor
  · rintro ⟨n, hn, hng⟩
    cases n with
    | outer ko cp => exact Or.inl ⟨ko, cp, hn, hng⟩
    | inner bn => exact Or.inr ⟨bn, hn, hng⟩
  · rintro (⟨ko, cp, hn, hng⟩ | ⟨bn, hn, hng⟩)
    · exact ⟨.outer ko cp, hn, hng⟩
    · exact ⟨.inner bn, hn, hng⟩

/-- Union bound lifting `SimKnowledgeSoundLoad` on the outer and inner verifiers to
`outerUnifiedRomVerifier` over a disjoint load index `ιO ⊕ ιI`. -/
theorem outerUnified_simKnowledgeSoundLoad {AttO ιO ιI : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {vInner : RomVerifier ByteAns ByteNode}
    {GoodO : Log ByteAns → Digest → ByteArray × ByteArray → Prop}
    {GoodI : Log ByteAns → ByteNode → Prop}
    {wtO : ιO → DomainSep.KeyedInput → ℕ} {wtI : ιI → DomainSep.KeyedInput → ℕ}
    {κO : ℕ → (ιO → ℕ) → ℝ} {κI : ℕ → (ιI → ℕ) → ℝ}
    (hO : SimKnowledgeSoundLoad (outerOnlyRomVerifier specO hvO)
      (fun l n => match n with | .outer ko cp => GoodO l ko cp | .inner _ => True) wtO κO)
    (hI : SimKnowledgeSoundLoad vInner GoodI wtI κI) :
    SimKnowledgeSoundLoad (outerUnifiedRomVerifier specO hvO vInner)
      (fun l n => match n with | .outer ko cp => GoodO l ko cp | .inner bn => GoodI l bn)
      (Sum.elim wtO wtI)
      (fun Q W => κO Q (fun i => W (.inl i)) + κI Q (fun i => W (.inr i))) := by
  intro A E Q W hQ hW
  refine (prob_le_add_of_outcome
    (E₁ := fun _ l => BadLog (outerOnlyRomVerifier specO hvO)
      (fun l' n => match n with | .outer ko cp => GoodO l' ko cp | .inner _ => True) l)
    (E₂ := fun _ l => BadLog vInner GoodI l)
    (fun _ l _ hbad => ?_)).trans
    (add_le_add (hO A E Q _ hQ fun i => hW (.inl i)) (hI A E Q _ hQ fun i => hW (.inr i)))
  rcases (badLog_outerUnified_iff specO hvO vInner _ l).mp hbad with ⟨ko, cp, hn, hng⟩ | hi
  · exact Or.inl ⟨.outer ko cp, hn, hng⟩
  · exact Or.inr hi

/-- Path correspondence for inner nodes inside `outerUnifiedRecSystem`. -/
theorem nodeAt_outerUnified_inner_iff {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (R_inner : RecSystem ByteAns ByteNode)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (l : Log ByteAns) :
    ∀ (p : List ℕ) (bn : ByteNode) (n : OuterExtractNode),
      nodeAt (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls).children
          l (.inner bn) p = some n ↔
        ∃ m : ByteNode, n = .inner m ∧ nodeAt R_inner.children l bn p = some m
  | [], bn, n => by
    constructor
    · intro h
      simp only [nodeAt, Option.some.injEq] at h
      exact ⟨bn, h.symm, rfl⟩
    · rintro ⟨m, rfl, hm⟩
      simp only [nodeAt, Option.some.injEq] at hm ⊢
      exact congrArg OuterExtractNode.inner hm
  | i :: p, bn, n => by
    simp only [nodeAt, outerUnifiedRecSystem, List.getElem?_map]
    cases hget : (R_inner.children l bn)[i]? with
    | none => simp
    | some c => exact nodeAt_outerUnified_inner_iff specO hvO R_inner outerChildren outerCalls l p c n

/-- **Deterministic single-root + inner-`BadLog` induction.** Because `.outer` nodes emit only
`.inner` children, all nodes reachable at depth `≤ 1 + d` below `.outer ko cp` satisfy
`RelativizedValid` whenever the single root verifies from `l` and satisfies `specO.OuterStmt ko cp`,
`l` is not a `BadLog` for `R_inner`, `OuterRelativized` holds, and `ValidTreeCallsLogged` holds up
to depth `1 + d`. -/
theorem all_relativizedValid_outerUnified_of_root {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativized specO hvO R_inner outerChildren outerCalls)
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {d : ℕ}
    (hroot : Outcome (specO.verifyO (specO.attemptO ko cp)) l true l)
    (hRootGood : specO.OuterStmt ko cp)
    (hnbInner : ¬ BadLog R_inner.verifier R_inner.Good l)
    (hlog : ValidTreeCallsLogged
      (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l (.outer ko cp) (1 + d)) :
    ∀ (p : List ℕ) (n : OuterExtractNode), p.length ≤ 1 + d →
      nodeAt (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls).children
        l (.outer ko cp) p = some n →
      RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls) l n := by
  intro p n hp hn
  have hRootVal :
      RelativizedValid (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
        l (.outer ko cp) := ⟨hroot, hRootGood⟩
  cases p with
  | nil =>
    simp only [nodeAt, Option.some.injEq] at hn
    exact hn ▸ hRootVal
  | cons i q =>
    simp only [nodeAt, outerUnifiedRecSystem, List.getElem?_map] at hn
    cases hget : (outerChildren l ko cp)[i]? with
    | none => simp [hget] at hn
    | some c₀ =>
      simp only [hget, Option.map_some] at hn
      have hc₀Mem : c₀ ∈ outerChildren l ko cp := List.mem_of_getElem? hget
      have hcalls₀ : CallsLogged (outerCalls l ko cp c₀) l :=
        hlog [] (.outer ko cp) (by simp) rfl hRootVal (.inner c₀) (List.mem_map_of_mem hc₀Mem)
      have hc₀Out : Outcome (R_inner.verifier.verifyM c₀) l true l :=
        hRel.outerStays l ko cp (accepts_of_outcome hroot) hRootGood c₀ hc₀Mem hcalls₀
      have hlogIn : ValidTreeCallsLogged R_inner l c₀ d := by
        intro r m hr hm hvm c hc
        have hmU : nodeAt (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls).children
            l (.outer ko cp) (i :: r) = some (.inner m) := by
          simp only [nodeAt, outerUnifiedRecSystem, List.getElem?_map, hget, Option.map_some]
          exact (nodeAt_outerUnified_inner_iff specO hvO R_inner outerChildren outerCalls l r c₀
            (.inner m)).mpr ⟨m, rfl, hm⟩
        exact hlog (i :: r) (.inner m) (by simp; omega) hmU hvm (.inner c) (List.mem_map_of_mem hc)
      obtain ⟨m, rfl, hm⟩ :=
        (nodeAt_outerUnified_inner_iff specO hvO R_inner outerChildren outerCalls l q c₀ n).mp hn
      exact all_relativizedValid_of_not_badLog hRel.innerRel hc₀Out hnbInner hlogIn q m
        (by simp at hp; omega) hm

/-- Deterministic lift from all-nodes `RelativizedValid` + `AcceptedSound` to `¬ TreeFails`. -/
private theorem not_treeFails_of_all_relativizedValid
    {R : RecSystem ByteAns OuterExtractNode}
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    (hAcc : AcceptedSound R Leaf Holds Witnessed)
    {TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
      (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
      OuterExtractNode → ℕ → Log ByteAns → Prop}
    {D : ℕ}
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      (∀ p n, p.length ≤ D → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ D l)
    {l : Log ByteAns} {n₀ : OuterExtractNode}
    (hall : ∀ p n, p.length ≤ D → nodeAt R.children l n₀ p = some n → RelativizedValid R l n) :
    ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ D l :=
  hNotFails l n₀
    (fun p n hp hm => hall p n hp (nodeAt_pruneLeaves hm))
    (fun l' n hv hL => hAcc.leaf l' n (accepts_of_outcome hv.1) hv.2 hL)
    (fun l' n hv hL => by
      rw [pruneLeaves_of_not_leaf hL]
      exact hAcc.inner l' n (accepts_of_outcome hv.1) hv.2 hL)
    (fun _ _ hL => pruneLeaves_of_leaf hL)

/-- **Generic logged 1-hop relativized-ROM soundness** (directly in `experiment`, no
`+ 1 / 2 ^ 256` term, parameterized over any setup `setup : OracleComp ByteAns K` and output maps
`koOf, cpOf`). -/
theorem outer_relativized_sound_logged_generic {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativized specO hvO R_inner outerChildren outerCalls)
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    (hAcc : AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
      (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
      OuterExtractNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
      (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l)
    (setup : OracleComp ByteAns K) (adv : K → OracleComp ByteAns A)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop) {errO errI : ℝ}
    (hOuter : prob (fun r l => OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1))
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errO)
    (hAccTrue : ∀ r l,
      Outcome (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] r l →
      OuterAcc r l → r.2 = true)
    (hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errI) :
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    let rootO : K × A → OuterExtractNode := fun p => .outer (koOf p) (cpOf p)
    prob (fun r l => OuterAcc r l ∧ ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO r.1) (1 + d) l)
      (experiment R.verifier (afterSetup setup adv) rootO) [] ≤ errO + errI := by
  intro R rootO
  refine (prob_le_add_of_outcome
    (E₁ := fun r l => OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1))
    (E₂ := fun _ l => BadLog R_inner.verifier R_inner.Good l)
    fun r l hout ⟨hOA, hlog, hF⟩ => ?_).trans (add_le_add hOuter hInner)
  by_cases hG : specO.OuterStmt (koOf r.1) (cpOf r.1)
  · refine Or.inr ?_
    by_contra hnb
    have hroot : Outcome (specO.verifyO (specO.attemptO (koOf r.1) (cpOf r.1))) l true l :=
      root_stays_after hout (hAccTrue r l hout hOA)
    exact not_treeFails_of_all_relativizedValid hAcc hNotFails
      (all_relativizedValid_outerUnified_of_root specO hvO hRel hroot hG hnb hlog) hF
  · exact Or.inl ⟨hOA, hG⟩

private theorem prob_resolveTree_of_logged {Node α : Type}
    (E₀ : OracleComp ByteAns α) (R : RecSystem ByteAns Node)
    (root : α → Node) (d : ℕ) (P Q : α → Log ByteAns → Prop) {B : ℝ}
    (h : prob (fun a l => P a l ∧ ValidTreeCallsLogged R l (root a) d ∧ Q a l) E₀ [] ≤ B) :
    prob (fun al l' => P al.1 al.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
        Q al.1 al.2)
      (resolveTree R d root E₀) [] ≤ B + 1 / (2 : ℝ) ^ 256 := by
  refine (prob_le_add_of_outcome
    (E₁ := fun al _ => P al.1 al.2 ∧ ValidTreeCallsLogged R al.2 (root al.1) d ∧ Q al.1 al.2)
    (E₂ := fun al l' =>
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent R al.2 (root al.1) d G) ∧
      ¬ ValidTreeCallsLogged R al.2 (root al.1) d)
    fun ⟨a, l⟩ _ _ ⟨hP, hcon, hQ⟩ => ?_).trans ?_
  · refine add_le_add ?_ (prob_unlogged_digest_le E₀ R root d)
    rw [resolveTree,
      prob_resolveWith_fst (E := fun a l => P a l ∧ ValidTreeCallsLogged R l (root a) d ∧ Q a l)]
    exact h
  · by_cases hlog : ValidTreeCallsLogged R l (root a) d
    · exact Or.inl ⟨hP, hlog, hQ⟩
    · exact Or.inr ⟨hcon, hlog⟩

/-- **Generic oracle-consistent 1-hop relativized-ROM soundness** (in `resolveTree`, replacing
`ValidTreeCallsLogged` with `ValidTreeOracleConsistent` at an additive cost of `1 / 2 ^ 256` with
zero dependence on `d`, branching factor, or node count). -/
theorem outer_relativized_sound_generic {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (hRel : OuterRelativized specO hvO R_inner outerChildren outerCalls)
    {Leaf Holds : OuterExtractNode → Prop}
    {Witnessed : OuterExtractNode → List OuterExtractNode → Prop}
    (hAcc : AcceptedSound (outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
      (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
      OuterExtractNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
      (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        Witnessed n (pruneLeaves Leaf R.children l' n)) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l)
    (setup : OracleComp ByteAns K) (adv : K → OracleComp ByteAns A)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop) {errO errI : ℝ}
    (hOuter : prob (fun r l => OuterAcc r l ∧ ¬ specO.OuterStmt (koOf r.1) (cpOf r.1))
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errO)
    (hAccTrue : ∀ r l,
      Outcome (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] r l →
      OuterAcc r l → r.2 = true)
    (hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l)
      (experiment (outerUnifiedRomVerifier specO hvO R_inner.verifier)
        (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))) [] ≤ errI) :
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    let rootO : K × A → OuterExtractNode := fun p => .outer (koOf p) (cpOf p)
    prob (fun rl l' => OuterAcc rl.1 rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO rl.1.1) (1 + d) rl.2)
      (resolveTree R (1 + d) (fun r => rootO r.1)
        (experiment R.verifier (afterSetup setup adv) rootO)) [] ≤
      errO + errI + 1 / (2 : ℝ) ^ 256 := by
  intro R rootO
  exact prob_resolveTree_of_logged _ R (fun r => rootO r.1) (1 + d)
    OuterAcc (fun r l => TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
      (rootO r.1) (1 + d) l)
    (outer_relativized_sound_logged_generic specO hvO hRel hAcc TreeFails d hNotFails
      setup adv koOf cpOf OuterAcc hOuter hAccTrue hInner)

/-! ## Section 3: Query-Budget Helpers and Parametric / Transparent / ZK / 3-Stage Headlines -/

private theorem aiurProfile_shards_le_pow16 (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile Ix.Cert.MultiStark.Pinned.aiurBounds
  cases Ix.Cert.MultiStark.Pinned.pinnedBuild k <;>
    simp [Ix.Cert.MultiStark.Pinned.aiurBoundsOf, Ix.Cert.MultiStark.Pinned.aiurSizeBounds,
      Ix.Cert.MultiStark.MAX_BATCH_SHARDS]

/-- Tight baseline query bound `NS_I + ND_I ≤ 2 ^ 45` on any two deployed imported pinned keys,
leaving more than `2 ^ 47` of headroom below `2 ^ 48` for the outer setup and verifier queries. -/
theorem twoKeyWeak_ns_add_nd_le_pow45
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    (fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV) +
      max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) ≤ 2 ^ 45 := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hdecA hchkA
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hdecV hchkV
  cases Option.some.inj (hsA'.symm.trans hsA)
  cases Option.some.inj (hsV'.symm.trans hsV)
  obtain ⟨hwA, -, hksA, hTA, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, -, hksV, hTV, -, -, -, -, -, -, -, -, -⟩ := checked_hyps hchkV' htsV
  have hSA := aiurProfile_shards_le_pow16 kA
  have hSV := aiurProfile_shards_le_pow16 kV
  have hNTA := fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV := fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA := numQueries_lt_of_keyWith_toPinnedSystem hwA hksA
  have hqV := numQueries_lt_of_keyWith_toPinnedSystem hwV hksV
  have hNA : ByteQueries.pinnedBatchQueries (sysA.withFixedCommit default).fri.numQueries
      (aiurProfile kA).bounds.shards ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSA (by omega)) 2304
  have hNV : ByteQueries.pinnedBatchQueries (sysV.withFixedCommit default).fri.numQueries
      (aiurProfile kV).bounds.shards ≤ 2304 + 2 ^ 16 * (50721 + 6985 * 2 ^ 16) := by
    rw [ByteQueries.pinnedBatchQueries_eq]
    exact Nat.add_le_add_left (Nat.mul_le_mul hSV (by omega)) 2304
  simp only [nodeQueries]
  omega

/-- A 1-shard outer key with `NT ≤ 2 ^ 34` and `q < 2 ^ 16` spends at most `2 ^ 36` total setup and
verification queries. -/
theorem outer_oneShard_queries_le_pow36 {NT q : ℕ} (hNT : NT ≤ 2 ^ 34) (hq : q < 2 ^ 16) :
    NT + (NT + ByteQueries.byteBatchQueries q 1) ≤ 2 ^ 36 := by
  rw [ByteQueries.byteBatchQueries_eq]
  omega

private theorem keyWith_check_of_root {k : Key} {r : Digest}
    (hroot : k.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (keyWith k d).check = true := by
  have h1 : (keyWith k d).check = (keyWith k r).check := rfl
  rw [h1, VerifyBytesUnpinnedBase.keyWith_eq_self hroot]
  exact hck

private theorem zkKeyWith_check_of_root {k : ZkKey} {r : Digest}
    (hroot : k.key.preprocessedCommit = some #[r]) (hck : k.check = true) (d : Digest) :
    (KeygenZk.zkKeyWith k d).check = true := by
  have h1 : (KeygenZk.zkKeyWith k d).check = (KeygenZk.zkKeyWith k r).check := rfl
  rw [h1, VerifyBytesZkSingleImported.zkKeyWith_eq_self hroot]
  exact hck

private theorem queryBound_outerRoot_exp {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS Q : ℕ} (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hQ : ∀ k, (adv k).QueryBound Q)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))).QueryBound
      ((NS + Q) + specO.queryBoundVerifyO) := by
  refine (queryBound_afterSetup hS hQ).bind fun p => ?_
  exact queryBound_bind_pure (specO.verifyO_queryBound (specO.attemptO (koOf p) (cpOf p))) _

private theorem queryCost_outerRoot_exp {AttO K A : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    {setup : OracleComp ByteAns K} {NS W B : ℕ}
    {wt : DomainSep.KeyedInput → ℕ} (hwt : ∀ x, wt x ≤ B)
    (hS : setup.QueryBound NS)
    {adv : K → OracleComp ByteAns A} (hW : ∀ k, (adv k).QueryCost wt W)
    (koOf : K × A → Digest) (cpOf : K × A → ByteArray × ByteArray) :
    (experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))).QueryCost wt
      (NS * B + W + specO.queryBoundVerifyO * B) := by
  have h1 : (afterSetup setup adv).QueryCost wt (NS * B + (W + 0)) :=
    (hS.queryCost hwt).bind fun k => (hW k).bind fun _ => queryCost_pure _ 0
  have h2 : (experiment (outerUnifiedRomVerifier specO hvO vInner)
      (afterSetup setup adv) (fun p => .outer (koOf p) (cpOf p))).QueryCost wt
      (NS * B + (W + 0) + (specO.queryBoundVerifyO * B + 0)) :=
    h1.bind fun p =>
      ((specO.verifyO_queryBound (specO.attemptO (koOf p) (cpOf p))).queryCost hwt).bind fun ok =>
        queryCost_pure (p, ok) 0
  exact h2.mono (by omega)

/-- **Parametric logged 1-hop relativized-ROM extraction core** (no `ChildKnowledgeAfter`, no
`+ 1 / 2 ^ 256` term). Combines any single-outer soundness bound `errO` on `specO` with the 123-bit
simultaneous weak extraction bound for `twoKeyEntryRecSystemWeak` against the named extractor
`(RelativizedValid R, pruneLeaves Leaf R.children)`. -/
theorem outer_relativized_extract_core_logged {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (hOuterQueries : specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ)
        (innerChildren : Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV innerChildren innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (Leaf Holds : OuterExtractNode → Prop)
          (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
        AcceptedSound R Leaf Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
            Witnessed n (pruneLeaves Leaf R.children l' n)) →
          (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray) (errO : ℝ),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤ errO →
          (∀ out l, Outcome E₀ [] out l →
            specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) →
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer r.1.1 (output r.1.2)) (1 + d) l) E₀ [] ≤
            errO +
              (((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries +
                max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨hvb, vA, hvA, vV, hvV, -, hsetup, hlift⟩ :=
    twoKeyEntryRecSystemWeak_sim_knowledge_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  have h45 := twoKeyWeak_ns_add_nd_le_pow45 hdecA hchkA hsA hdecV hchkV hsV
  refine ⟨hvb, vA, hvA, vV, hvV, ?_⟩
  intro idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel Leaf Holds Witnessed
    hAcc TreeFails d hNotFails A adv Q hQ WI hWI output errO E₀ hOuter hAccTrue NS_I
  obtain ⟨hqIn, hlogIn⟩ := hlift idxA innerChildren innerCalls
  have hqR : R.verifier.queries =
      max specO.queryBoundVerifyO
        (max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV)) := by
    change max specO.queryBoundVerifyO R_inner.verifier.queries = _
    rw [hqIn]
  have hQB : E₀.QueryBound ((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries) :=
    (queryBound_outerRoot_exp specO hvO R_inner.verifier specO.setupO_queryBound
      (fun ko => hQ (specO.vkBytesO ko)) Prod.fst (fun p => output p.2)).mono
      (by have : specO.queryBoundVerifyO ≤ R.verifier.queries := Nat.le_max_left _ _; omega)
  have hQC : ∀ i : Bool,
      E₀.QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
        ((NS_I + specO.queryBoundSetupO) *
            ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI i +
          R.verifier.queries *
            ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
    intro i
    let B := (bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1
    refine (queryCost_outerRoot_exp specO hvO R_inner.verifier (B := B)
      (fun x => transcriptLoad_le .v6Batch _ x) specO.setupO_queryBound
      (fun ko => hWI i (specO.vkBytesO ko)) Prod.fst (fun p => output p.2)).mono ?_
    have h1 : specO.queryBoundSetupO * B ≤ (NS_I + specO.queryBoundSetupO) * B :=
      Nat.mul_le_mul_right B (Nat.le_add_left _ _)
    have h2 : specO.queryBoundVerifyO * B ≤ R.verifier.queries * B :=
      Nat.mul_le_mul_right B (Nat.le_max_left _ _)
    dsimp only [B] at h1 h2 ⊢
    omega
  have hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l) E₀ [] ≤
      (((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries +
        max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
    refine (prob_mono (fun _ l ⟨n, hn, hng⟩ => hlogIn l n hn hng) E₀ []).trans ?_
    exact hsetup _ E₀ (NS_I + specO.queryBoundSetupO) R.verifier.queries Q WI
      (by omega) (by omega) hQB hQC
  exact outer_relativized_sound_logged_generic specO hvO hRel hAcc TreeFails d hNotFails
    specO.setupO (fun ko => adv (specO.vkBytesO ko)) Prod.fst (fun p => output p.2)
    (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l) hOuter hAccTrue hInner

/-- **Parametric 1-hop relativized-ROM extraction core** (no `ChildKnowledgeAfter`). Replaces
`ValidTreeCallsLogged` with `ValidTreeOracleConsistent` in `resolveTree`, bounding failure of the
named adversary-independent extractor `(RelativizedValid R, pruneLeaves Leaf R.children)` at any
depth `1 + d` by:
```
errO + ((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries + max (WI true) (WI false)) / 2 ^ 123 + 1 / 2 ^ 256
```
with zero factor in depth `d`, branching factor, or node count. -/
theorem outer_relativized_extract_core {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (hOuterQueries : specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    (∀ (claimsBytes proofBytes : ByteArray),
      Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedWeak vkA claimsBytes proofBytes = true →
        (aiurProfile kA).verifyBytesPinnedWeakOf Cryptix.CertiFRI.P3.Encoding.keyedDigest (encodeKey kA)
          claimsBytes (proofMessagesBytes proofBytes) proofBytes = true) ∧
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ)
        (innerChildren : Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV innerChildren innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (Leaf Holds : OuterExtractNode → Prop)
          (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
        AcceptedSound R Leaf Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
            Witnessed n (pruneLeaves Leaf R.children l' n)) →
          (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray) (errO : ℝ),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤ errO →
          (∀ out l, Outcome E₀ [] out l →
            specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) →
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            errO +
              (((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries +
                max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 := by
  obtain ⟨hvb, vA, hvA, vV, hvV, hlogged⟩ :=
    outer_relativized_extract_core_logged specO hvO hOuterQueries
      hdecA hchkA hsA hdecV hchkV hsV s₀
  refine ⟨hvb, vA, hvA, vV, hvV, ?_⟩
  intro idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel Leaf Holds Witnessed
    hAcc TreeFails d hNotFails A adv Q hQ WI hWI output errO E₀ hOuter hAccTrue NS_I
  exact prob_resolveTree_of_logged E₀ R (fun r => .outer r.1.1 (output r.1.2)) (1 + d)
    (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
    (fun r l => TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
      (.outer r.1.1 (output r.1.2)) (1 + d) l)
    (hlogged idxA innerChildren innerCalls outerChildren outerCalls hRel Leaf Holds Witnessed
      hAcc TreeFails d hNotFails A adv Q hQ WI hWI output errO hOuter hAccTrue)

/-- **Transparent imported `OuterCompact` 1-hop relativized-ROM extraction core** (both logged and
oracle-consistent forms, returning a single shared `(vO, vA, vV)` triple). Instantiates
`outer_relativized_extract_core` with `outerVerify_source_sound_closed` (124 bits) and
`outerTransparent_outcome_accepts_implies_true`. -/
theorem outer_compact_relativized_extract_core
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      ∀ (idxA : ℕ)
        (innerChildren : Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV innerChildren innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (Leaf Holds : OuterExtractNode → Prop)
          (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
        AcceptedSound R Leaf Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
            Witnessed n (pruneLeaves Leaf R.children l' n)) →
          (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let workO : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer r.1.1 (output r.1.2)) (1 + d) l) E₀ [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 := by
  intro NTO NO preambleOf
  obtain ⟨hS1, hFT⟩ := outerLink_fixedTraceOk_of_check hP hsysO hckO hwO hkcO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_source_sound_closed hP hpre LO hret hsysO hckO hwO hrootO hkcO
  let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
  have hNT : NTO ≤ 2 ^ 34 := fixedRootQueries_le_of_fixedTraceOk hFT
  have hq : sysO.fri.numQueries < 2 ^ 16 := numQueries_lt_of_toSystem hwO hsysO
  have hOuterQ : specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47 := by
    change NTO + (NTO + ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) ≤ 2 ^ 47
    rw [hS1]
    exact (outer_oneShard_queries_le_pow36 hNT hq).trans (by omega)
  obtain ⟨_, vA, hvA, vV, hvV, hcore⟩ :=
    outer_relativized_extract_core_logged specO hvO hOuterQ hdecA hchkA hsA hdecV hchkV hsV s₀
  have hdecO : ∀ e, decodeKey (encodeKey (keyWith keyO e)) = some (keyWith keyO e) :=
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwO)
      (keyWith_check_of_root hrootO hckO default)
  have hsysO' : ∀ e, (keyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesUnpinnedBase.toSystem_keyWith hsysO hrootO
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro _ idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel Leaf Holds Witnessed
    hAcc TreeFails d hNotFails A adv Q WO hQ hWO WI hWI output E₀ NS_I workO workI
  have hOuter124 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤ workO / 2 ^ 124 := by
    have hraw := hSound A adv Q WO hQ hWO output
    exact (le_min (prob_le_one _ _ _) hraw).trans
      (outerImported_tightBound_bits_124 hS1 hsysO hwO hFT Q WO)
  have hAccTrue : ∀ out l, Outcome E₀ [] out l →
      specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true :=
    fun _ _ hout hOA =>
      outerTransparent_outcome_accepts_implies_true hdecO hsysO' hvO adv output hout hOA
  have hlogBound := hcore idxA innerChildren innerCalls outerChildren outerCalls hRel Leaf Holds
    Witnessed hAcc TreeFails d hNotFails A adv Q hQ WI hWI output (workO / 2 ^ 124)
    hOuter124 hAccTrue
  refine ⟨prob_resolveTree_of_logged E₀ R (fun r => .outer r.1.1 (output r.1.2)) (1 + d)
    (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
    (fun r l => TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
      (.outer r.1.1 (output r.1.2)) (1 + d) l)
    hlogBound, hlogBound⟩

/-- **Hiding (`--mode stark-zk`, `v6-zk`) imported `OuterCompact` 1-hop relativized-ROM extraction
core** (both oracle-consistent and logged forms).

**Honest `v6-zk` status:** This theorem composes CertiFRI's single-verifier `123.7`-bit classical
byte-ROM soundness bound (`outerVerify_zk_source_sound_bits_123_7_closed`, requiring no outer `.v6ZkSingle`
transcript load parameter `WO`) with the `123`-bit simultaneous weak inner bound. It is strictly a
soundness result in the relativized ROM and makes no privacy, hiding, or zero-knowledge claim. -/
theorem outer_zk_relativized_extract_core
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
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      ∀ (idxA : ℕ)
        (innerChildren : Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV innerChildren innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (Leaf Holds : OuterExtractNode → Prop)
          (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
        AcceptedSound R Leaf Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
            Witnessed n (pruneLeaves Leaf R.children l' n)) →
          (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let workO : ℝ := (((NTO + Q) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (.outer r.1.1 (output r.1.2)) (1 + d) l) E₀ [] ≤
            workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 := by
  intro NTO NO preambleOf
  obtain ⟨k', sys', hH⟩ := ZkKeyChecksSound.zkKeyChecksSingleImported_sound hkcO
  have hckDef : (KeygenZk.zkKeyWith keyO default).check = true :=
    zkKeyWith_check_of_root hrootO hckO default
  have hdecSelf : decodeZkKey (encodeZkKey keyO) = some keyO := by
    simpa [VerifyBytesZkSingleImported.zkKeyWith_eq_self hrootO] using
      decodeZkKey_zkKeyWith hwO hrwO hmlO hckDef (KeygenZk.fixedRootZk sysO TO)
  have hkEq : keyO = k' := Option.some.inj (hdecSelf.symm.trans hH.hdec)
  subst hkEq
  have hsEq : sysO = sys' := Option.some.inj (hsysO.symm.trans hH.hks)
  subst hsEq
  have hNT : NTO ≤ 2 ^ 34 := fixedRootQueriesZk_le_of_fixedTraceOkZk hH.hT
  have hq : sysO.fri.numQueries < 2 ^ 16 := by
    rw [(KeyChecksProfile.zkToSystem_params hsysO).2.2]
    exact numQueries_lt_of_wireOk hwO
  obtain ⟨vO, hvO, hSound⟩ :=
    outerVerify_zk_source_sound_bits_123_7_closed
      hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
  let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
    (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
  have hOuterQ : specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47 :=
    (outer_oneShard_queries_le_pow36 hNT hq).trans (by omega)
  obtain ⟨_, vA, hvA, vV, hvV, hcore⟩ :=
    outer_relativized_extract_core_logged specO hvO hOuterQ hdecA hchkA hsA hdecV hchkV hsV s₀
  have hsysO' : ∀ e, (KeygenZk.zkKeyWith keyO e).toSystem = some (sysO.withFixedCommit e) :=
    VerifyBytesZkSingleImported.toSystem_zkKeyWith hsysO hrootO
  refine ⟨vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro _ idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel Leaf Holds Witnessed
    hAcc TreeFails d hNotFails A adv Q hQ WI hWI output E₀ NS_I workO workI
  have hOuter1237 :
      prob (fun out l =>
          specO.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ specO.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤
        workO / (2 : ℝ) ^ (123.7 : ℝ) :=
    hSound A adv Q hQ output
  have hAccTrue : ∀ out l, Outcome E₀ [] out l →
      specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true :=
    fun _ _ hout hOA =>
      outerZk_outcome_accepts_implies_true hwO hrwO hmlO hckDef hsysO' hvO adv output hout hOA
  have hlogBound := hcore idxA innerChildren innerCalls outerChildren outerCalls hRel Leaf Holds
    Witnessed hAcc TreeFails d hNotFails A adv Q hQ WI hWI output
    (workO / (2 : ℝ) ^ (123.7 : ℝ)) hOuter1237 hAccTrue
  refine ⟨prob_resolveTree_of_logged E₀ R (fun r => .outer r.1.1 (output r.1.2)) (1 + d)
    (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
    (fun r l => TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
      (.outer r.1.1 (output r.1.2)) (1 + d) l)
    hlogBound, hlogBound⟩

/-- Arithmetic roll-up combining the 124-bit transparent outer term, 123-bit inner term, and
`1 / 2 ^ 256` unlogged-call term. -/
theorem outerRel_bound_124_123_le {wO wI : ℝ} (hwO : 0 ≤ wO) (hwI : 0 ≤ wI) :
    wO / 2 ^ 124 + wI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ≤
      (wO + wI) / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
    (wO + wI) / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ≤
      max wO wI / 2 ^ 122 + 1 / (2 : ℝ) ^ 256 :=
  let ⟨h1, h2⟩ := outer124_add_aggr123_le hwO hwI
  ⟨add_le_add h1 le_rfl, add_le_add h2 le_rfl⟩

/-- Arithmetic roll-up combining the 123.7-bit ZK outer term, 123-bit inner term, and
`1 / 2 ^ 256` unlogged-call term. -/
theorem outerRel_bound_123_7_123_le {wO wI : ℝ} (hwO : 0 ≤ wO) :
    wO / (2 : ℝ) ^ (123.7 : ℝ) + wI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ≤
      (wO + wI) / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
    (wO + wI) / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ≤
      max wO wI / 2 ^ 122 + 1 / (2 : ℝ) ^ 256 := by
  have h1 := outer123_7_add_aggr123_le (wA := wI) hwO
  have h2 := (outer123_add_aggr123_le (wO := wO) (wA := wI)).2
  exact ⟨add_le_add h1 le_rfl, add_le_add h2 le_rfl⟩

/-- Outer marginal reduction for a 3-stage experiment (`pairSetup setupPre specO.setupO`, no
`rootI` and no online inner verifier): commutes `setupPre` past `specO.setupO` via
`prob_bind_comm` into `jointOuterAdv setupPre adv`. -/
theorem prob_threeStage_outerOnly_eq {KPre A AttO : Type}
    (setupPre : OracleComp ByteAns KPre)
    (specO : ThreeStageOuterSpec Digest AttO)
    (adv : KPre × ByteArray → OracleComp ByteAns A)
    (output : KPre × A → ByteArray × ByteArray) :
    let E₃ :=
      (pairSetup setupPre specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO)
    prob (fun out l =>
        specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
        ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₃ [] =
    prob (fun out l =>
        specO.OuterAccepts out.1.1 (output out.1.2) l ∧
        ¬ specO.OuterStmt out.1.1 (output out.1.2))
      (byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => specO.attemptO p.1 (output p.2))) [] := by
  intro E₃
  have hE₃ : E₃ =
      setupPre.bind fun kp =>
        specO.setupO.bind fun ko =>
          (adv (kp, specO.vkBytesO ko)).bind fun a =>
            (specO.verifyO (specO.attemptO ko (output (kp, a)))).bind fun okO =>
              .pure (((kp, ko), a), okO) := by
    simp only [E₃, pairSetup, bind_assoc, pure_bind]
  have hInv : DLookupInvariant (fun (out : ((KPre × Digest) × A) × Bool) l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) := by
    intro out l₁ l₂ hl
    exact and_congr
      (specO.outerAccepts_dlookup out.1.1.2 (output (out.1.1.1, out.1.2)) () l₁ l₂ hl) Iff.rfl
  rw [hE₃, prob_bind_comm hInv setupPre specO.setupO]
  let repack : ((KPre × Digest) × A) × Bool → (Digest × (KPre × A)) × Bool :=
    fun out => ((out.1.1.2, (out.1.1.1, out.1.2)), out.2)
  have hRhs :
      byteExperiment specO.verifyO
        (specO.setupO.bind fun ko => (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka =>
          .pure (ko, ka))
        (fun p => specO.attemptO p.1 (output p.2)) =
      (specO.setupO.bind fun ko =>
        setupPre.bind fun kp =>
          (adv (kp, specO.vkBytesO ko)).bind fun a =>
            (specO.verifyO (specO.attemptO ko (output (kp, a)))).bind fun okO =>
              .pure (((kp, ko), a), okO)).bind fun out => .pure (repack out) := by
    simp only [byteExperiment, jointOuterAdv, bind_assoc, pure_bind, repack]
  rw [hRhs, prob_bind_pure]

/-- **3-stage independent-setup 1-hop relativized-ROM extraction core** (matching
`CompiledIxVMOuterE2E.threeStageJointExp` with `rootI` and online `V_I.verifyM` removed). Runs
`pairSetup setupPre specO.setupO` (e.g. `setupPre = twoKeySetup …`), commutes `setupPre` past
`specO.setupO` into `jointOuterAdv setupPre adv` for the outer event, and bounds `BadLog` of
`twoKeyEntryRecSystemWeak` directly in the single shared-oracle experiment. -/
theorem outer_relativized_extract_threeStage_core {AttO KPre : Type}
    (setupPre : OracleComp ByteAns KPre) {NSPre : ℕ} (hSPre : setupPre.QueryBound NSPre)
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (hQueries : NSPre + specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47)
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      ∀ (idxA : ℕ)
        (innerChildren : Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV innerChildren innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (Leaf Holds : OuterExtractNode → Prop)
          (Witnessed : OuterExtractNode → List OuterExtractNode → Prop),
        AcceptedSound R Leaf Holds Witnessed →
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
          (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
            Witnessed n (pruneLeaves Leaf R.children l' n)) →
          (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : KPre × ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : KPre × A → ByteArray × ByteArray) (errO : ℝ),
          let rootO : (KPre × Digest) × A → OuterExtractNode :=
            fun p => .outer p.1.2 (output (p.1.1, p.2))
          let E₃ := experiment R.verifier
            (afterSetup (pairSetup setupPre specO.setupO) (fun p => adv (p.1, specO.vkBytesO p.2)))
            rootO
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko =>
                (jointOuterAdv setupPre adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤ errO →
          (∀ out l, Outcome E₃ [] out l →
            specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l → out.2 = true) →
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let NS' := max NS_I NSPre + specO.queryBoundSetupO
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (rootO rl.1.1) (1 + d) rl.2)
            (resolveTree R (1 + d) (fun r => rootO r.1) E₃) [] ≤
            errO +
              (((NS' + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
              ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
              TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children)
                (rootO r.1) (1 + d) l) E₃ [] ≤
            errO +
              (((NS' + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨_, vA, hvA, vV, hvV, -, hsetup, hlift⟩ :=
    twoKeyEntryRecSystemWeak_sim_knowledge_bits_123 hdecA hchkA hsA hdecV hchkV hsV s₀
  have h45 := twoKeyWeak_ns_add_nd_le_pow45 hdecA hchkA hsA hdecV hchkV hsV
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel Leaf Holds Witnessed
    hAcc TreeFails d hNotFails A adv Q hQ WI hWI output errO rootO E₃ hOuter hAccTrue NS_I NS'
  obtain ⟨hqIn, hlogIn⟩ := hlift idxA innerChildren innerCalls
  have hE₃Eq : E₃ =
      (pairSetup setupPre specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO) := by
    simp only [E₃, Ix.Cert.Aggr.Recursion.experiment, afterSetup, R, outerUnifiedRecSystem,
      outerUnifiedRomVerifier, rootO, bind_assoc, pure_bind]
  have hOuterE₃ : prob (fun out l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₃ [] ≤ errO := by
    rw [hE₃Eq, prob_threeStage_outerOnly_eq setupPre specO adv output]
    exact hOuter
  have hqR : R.verifier.queries =
      max specO.queryBoundVerifyO
        (max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
          (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV)) := by
    change max specO.queryBoundVerifyO R_inner.verifier.queries = _
    rw [hqIn]
  have hSP := queryBound_pairSetup hSPre specO.setupO_queryBound
  have hQB : E₃.QueryBound ((NS' + Q) + R.verifier.queries) :=
    (queryBound_outerRoot_exp specO hvO R_inner.verifier hSP
      (fun p => hQ (p.1, specO.vkBytesO p.2)) (fun p => p.1.2) (fun p => output (p.1.1, p.2))).mono
      (by
        have : NSPre + specO.queryBoundSetupO ≤ NS' := Nat.add_le_add_right (Nat.le_max_right _ _) _
        have : specO.queryBoundVerifyO ≤ R.verifier.queries := Nat.le_max_left _ _
        omega)
  have hQC : ∀ i : Bool,
      E₃.QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) i)
        (NS' * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) +
          WI i +
          R.verifier.queries *
            ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
    intro i
    let B := (bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1
    refine (queryCost_outerRoot_exp specO hvO R_inner.verifier (B := B)
      (fun x => transcriptLoad_le .v6Batch _ x) hSP
      (fun p => hWI i (p.1, specO.vkBytesO p.2))
      (fun p => p.1.2) (fun p => output (p.1.1, p.2))).mono ?_
    have h1 : (NSPre + specO.queryBoundSetupO) * B ≤ NS' * B :=
      Nat.mul_le_mul_right B (Nat.add_le_add_right (Nat.le_max_right _ _) _)
    have h2 : specO.queryBoundVerifyO * B ≤ R.verifier.queries * B :=
      Nat.mul_le_mul_right B (Nat.le_max_left _ _)
    dsimp only [B] at h1 h2 ⊢
    omega
  have hInner : prob (fun _ l => BadLog R_inner.verifier R_inner.Good l) E₃ [] ≤
      (((NS' + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
    refine (prob_mono (fun _ l ⟨n, hn, hng⟩ => hlogIn l n hn hng) E₃ []).trans ?_
    exact hsetup _ E₃ NS' R.verifier.queries Q WI (by omega) (by omega) hQB hQC
  exact ⟨outer_relativized_sound_generic specO hvO hRel hAcc TreeFails d hNotFails
      (pairSetup setupPre specO.setupO) (fun p => adv (p.1, specO.vkBytesO p.2))
      (fun p => p.1.2) (fun p => output (p.1.1, p.2))
      (fun r l => specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l)
      hOuterE₃ hAccTrue hInner,
    outer_relativized_sound_logged_generic specO hvO hRel hAcc TreeFails d hNotFails
      (pairSetup setupPre specO.setupO) (fun p => adv (p.1, specO.vkBytesO p.2))
      (fun p => p.1.2) (fun p => output (p.1.1, p.2))
      (fun r l => specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l)
      hOuterE₃ hAccTrue hInner⟩

private theorem mem_of_dlookup_eq_some' {X : Type} {Y : X → Type} [DecidableEq X] :
    ∀ {l : Log Y} {x : X} {y : Y x}, l.dlookup x = some y → ⟨x, y⟩ ∈ l
  | [], _, _, h => by simp at h
  | ⟨a, _⟩ :: rest, x, y, h => by
    by_cases hxa : x = a
    · subst hxa
      simp only [List.dlookup_cons_eq, Option.some.injEq] at h
      subst h
      exact List.mem_cons_self
    · simp [List.dlookup, Ne.symm hxa] at h
      exact List.mem_cons_of_mem _ (mem_of_dlookup_eq_some' h)

/-- Transparent outer acceptance bridge after an arbitrary independent prefix `setupPre`. -/
theorem outerTransparent_threeStage_outcome_accepts_implies_true {KPre A : Type}
    (setupPre : OracleComp ByteAns KPre)
    {Pf : Profile} {kO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (hdec : ∀ d, decodeKey (encodeKey (keyWith kO d)) = some (keyWith kO d))
    (hsys : ∀ d, (keyWith kO d).toSystem = some (sysO.withFixedCommit d))
    {verifyM : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool}
    (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf kO sysO TO)
      (fixedRootQueries GoldilocksExt3.starkModel sysO TO +
        ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards) verifyM)
    (adv : KPre × ByteArray → OracleComp ByteAns A)
    (output : KPre × A → ByteArray × ByteArray)
    {out : ((KPre × Digest) × A) × Bool} {l : Log ByteAns}
    (hout : Outcome
      ((pairSetup setupPre (keygenRoot sysO TO)).bind fun p =>
        (adv (p.1, encodeKey (keyWith kO p.2))).bind fun a =>
          (verifyM (p.2, compactSingleOf (keyWith kO default).compactShape
            (output (p.1, a)).1 (output (p.1, a)).2)).bind fun okO =>
            .pure ((p, a), okO)) [] out l)
    (hAcc : ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      Pf.verifyCompactSingleBytesOf G (encodeKey (keyWith kO out.1.1.2))
        (output (out.1.1.1, out.1.2)).1 (output (out.1.1.1, out.1.2)).2 = true) :
    out.2 = true := by
  obtain ⟨G, hG, hVer⟩ := hAcc
  obtain ⟨⟨kp, ko⟩, l₁, hPair, hRest⟩ := outcome_bind.mp hout
  obtain ⟨kp', l₀, _, hPair2⟩ := outcome_bind.mp hPair
  obtain ⟨ko', l₁', hKey, hPairPure⟩ := outcome_bind.mp hPair2
  obtain ⟨hkpko, rfl⟩ := outcome_pure.mp hPairPure
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkpko
  obtain ⟨a, lₐ, hAdvRun, hRest2⟩ := outcome_bind.mp hRest
  obtain ⟨okO, lᵥ, hVerRun, hPure⟩ := outcome_bind.mp hRest2
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hPure
  have hG₁ : ∀ x y, l₁.dlookup x = some y → G x = y :=
    fun x y hxy => hG x y (dlookup_of_prefix hxy (hAdvRun.prefix.trans hVerRun.prefix))
  have hRoot : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF GoldilocksExt3.starkModel sysO TO) = ko := by
    have hrun := hKey.run_eq hG₁
    rw [keygenRoot, run_merkleRootComp, funHasher_byteIface] at hrun
    exact hrun
  have hCheck := (fixedSingleCheckOf_of_verifyCompactSingleBytesOf Pf kO sysO TO hdec hsys hRoot hVer).1
  have hRunEq := hVerRun.run_eq hG
  rw [hvO.run_eq] at hRunEq
  exact hRunEq.symm.trans hCheck

private theorem badLog_entryWeak_to_logInvalid
    {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (hwA : kA.wireOk = true) (hckA : (keyWith kA default).check = true)
    (hksA : (keyWith kA default).toPinnedSystem = some sysA)
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {l : Log ByteAns}
    (hbad : BadLog
      (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls).verifier
      (twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA hvA hvV children calls).Good l) :
    LogInvalidAcceptedWith (fun _ => 0) PV kV vV
      (fun l' d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l' d pb) l ∨
    LogInvalidAcceptedWith (fun _ => 0) PA kA vA
      (fun l' d pb => ExtractedFieldPlainBaseValidBytes kA sysA TA PA.bounds (569 / 1024) l' d pb) l := by
  obtain ⟨n, hn, hng⟩ := badLog_of_gate (aggrEntryGate kA kV idxA) hbad
  obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx kA kV)
    (Good := twoKeyGoods PA PV kA kV sysA sysV TA TV) hng
  have hst' := RomVerifier.dispatch_verifyM
    (V := Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)
    (Y := ByteAns) hi
  change Outcome ((RomVerifier.dispatch (familyIdx kA kV)
    (Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyVerifiersWeak PA PV kA kV msgsOf hvA hvV)).verifyM n)
    l true l at hn
  rw [hst'] at hn
  cases i
  · exact Or.inl (logInvalidAcceptedWeak_of_fixedNodeWeak hvV
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hn hg)
  · exact Or.inr (logInvalidAcceptedWeak_of_fixedNodeWeak hvA
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwA) hckA)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksA) hn hg)

/-- **Dependent 2-stage inner keygen (`FixedIxvmKey`) + independent outer setup 1-hop
relativized-ROM extraction core.** Models stage 1 computing `(dV, hV) ← keygenRootAndPlainDigest kV
sysV TV` and stage 2 computing `dA ← keygenRoot (sysA (dV, hV)) (TA (dV, hV))` (where `PA, kA, sysA,
TA` all depend on `(dV, hV)`), paired with an independent outer setup `specO.setupO`. Commutes the
2-stage inner setup past `specO.setupO` into `jointOuterAdv` for the outer event and applies
`PrefixSim.dependentTwoKey_rootAndPlainDigest_sim_tight_weak` for simultaneous inner extraction. -/
theorem outer_relativized_extract_dependentInner_core {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {PV : Profile} {kV : Key} {sysV : System Goldilocks Digest} {TV : FixedTrace Goldilocks}
    (hwV : kV.wireOk = true) (hckV : (keyWith kV default).check = true)
    (hksV : (keyWith kV default).toPinnedSystem = some sysV)
    (hTV : fixedTraceOk sysV TV = true)
    (hmaV : PV.multiArity = false) (hblV : PV.fri.logBlowup = 2) (hqnV : 128 ≤ PV.fri.numQueries)
    (hqpowV : PV.fri.queryPowBits = 20) (hcpowV : PV.fri.commitPowBits ≤ 64)
    (hadmV : sysV.admissible = true)
    (hpinV : Admissible.pinningOk Goldilocks.order 3 5 PV.bounds sysV = true)
    (hmainV : Admissible.mainWidthOk sysV = true)
    (hplainV : Admissible.constraintsPlainOk sysV = true)
    {friA : FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : Digest × Digest → Profile) (kA : Digest × Digest → Key)
    (sysA : Digest × Digest → System Goldilocks Digest)
    (TA : Digest × Digest → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ p, (PA p).bounds.shards ≤ SA)
    (hSQA : ∀ p, (PA p).bounds.shards *
      shardQueriesPinnedSponge (sysA p) (PA p).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ p, fixedRootQueries GoldilocksExt3.starkModel (sysA p) (TA p) ≤ NTA)
    (hrMaxA : ∀ p, pinnedSpongeMaxSteps (PA p).bounds.toBounds 32 ≤ rMaxA)
    (hPA_fri : ∀ p, (PA p).fri = friA)
    (hPA_ma : ∀ p, (PA p).multiArity = false)
    (hwA : ∀ p, (kA p).wireOk = true)
    (hckA : ∀ p, (keyWith (kA p) default).check = true)
    (hksA : ∀ p, (keyWith (kA p) default).toPinnedSystem = some (sysA p))
    (hTA : ∀ p, fixedTraceOk (sysA p) (TA p) = true)
    (hadmA : ∀ p, (sysA p).admissible = true)
    (hpinA : ∀ p, Admissible.pinningOk Goldilocks.order 3 5 (PA p).bounds (sysA p) = true)
    (hmainA : ∀ p, Admissible.mainWidthOk (sysA p) = true)
    (hplainA : ∀ p, Admissible.constraintsPlainOk (sysA p) = true)
    (s₀ : Digest) :
    let NTV := fixedRootQueries GoldilocksExt3.starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    let setupAV : OracleComp ByteAns ((Digest × Digest) × Digest) :=
      afterSetup (keygenRootAndPlainDigest kV sysV TV) fun p => keygenRoot (sysA p) (TA p)
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV)
        (NTV + ByteQueries.pinnedBatchQueries sysV.fri.numQueries PV.bounds.shards) vV)
      (vA : Digest × Digest → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ∀ p, ComputesByteVerifier (fixedCheckWeakOf (PA p) (kA p) (sysA p) (TA p))
        (fixedRootQueries GoldilocksExt3.starkModel (sysA p) (TA p) +
          ByteQueries.pinnedBatchQueries (sysA p).fri.numQueries (PA p).bounds.shards) (vA p)),
      ∀ (idxA : Digest × Digest → ℕ)
        (innerChildren : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
        (innerCalls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Digest × Digest → Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Digest × Digest → Log ByteAns → Digest → ByteArray × ByteArray →
          ByteNode → Log ByteAns),
        let R_inner (pV : Digest × Digest) :=
          twoKeyEntryRecSystemWeak (PA pV) PV (kA pV) kV proofMessagesBytes (idxA pV)
            (hvA pV) hvV (innerChildren pV) (innerCalls pV)
        let R (pV : Digest × Digest) :=
          outerUnifiedRecSystem specO hvO (R_inner pV) (outerChildren pV) (outerCalls pV)
        (∀ pV, OuterRelativized specO hvO (R_inner pV) (outerChildren pV) (outerCalls pV)) →
        ∀ (A : Type) (adv : ((Digest × Digest) × Digest) × ByteArray → OracleComp ByteAns A)
          (Q WV WA : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
          ∀ (output : ((Digest × Digest) × Digest) × A → ByteArray × ByteArray) (d : ℕ) (errO : ℝ),
          let E₃ :=
            experiment (outerOnlyRomVerifier specO hvO)
              (afterSetup (pairSetup setupAV specO.setupO) (fun p => adv (p.1, specO.vkBytesO p.2)))
              (fun p => .outer p.1.2 (output (p.1.1, p.2)))
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2))
            (byteExperiment specO.verifyO
              (specO.setupO.bind fun ko =>
                (jointOuterAdv setupAV adv (specO.vkBytesO ko)).bind fun ka => .pure (ko, ka))
              (fun p => specO.attemptO p.1 (output p.2))) [] ≤ errO →
          (∀ out l, Outcome E₃ [] out l →
            specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l → out.2 = true) →
          let Qin := specO.queryBoundSetupO + Q + specO.queryBoundVerifyO
          let WVin := specO.queryBoundSetupO * (PV.bounds.shards + 1) + WV +
            specO.queryBoundVerifyO * (PV.bounds.shards + 1)
          let WAin := specO.queryBoundSetupO * (SA + 1) + WA +
            specO.queryBoundVerifyO * (SA + 1)
          let rootOf (out : ((((Digest × Digest) × Digest) × Digest) × A) × Bool) :
              OuterExtractNode := .outer out.1.1.2 (output (out.1.1.1, out.1.2))
          prob (fun rl l' =>
              let Rcur := R rl.1.1.1.1.1
              specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent Rcur rl.2 (rootOf rl.1) (1 + d) G) ∧
              ∃ p n, p.length ≤ 1 + d ∧
                nodeAt Rcur.children rl.2 (rootOf rl.1) p = some n ∧
                ¬ RelativizedValid Rcur rl.2 n)
            (resolveWith E₃ fun out l =>
              queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d))) [] ≤
            errO +
              (prefixSimBound NTV SQV (NTV + 1 + NTA) Qin WVin +
               prefixSimBound NTA SQA (NTV + 1 + NTA) Qin WAin) +
              1 / (2 : ℝ) ^ 256 ∧
          prob (fun out l =>
              let Rcur := R out.1.1.1.1
              specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
              ValidTreeCallsLogged Rcur l (rootOf out) (1 + d) ∧
              ∃ p n, p.length ≤ 1 + d ∧
                nodeAt Rcur.children l (rootOf out) p = some n ∧
                ¬ RelativizedValid Rcur l n) E₃ [] ≤
            errO +
              (prefixSimBound NTV SQV (NTV + 1 + NTA) Qin WVin +
               prefixSimBound NTA SQA (NTV + 1 + NTA) Qin WAin) := by
  intro NTV SQV setupAV
  obtain ⟨vV, vA, hvV, hvA, hdep⟩ := dependentTwoKey_rootAndPlainDigest_sim_tight_weak
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinV hmainV hplainV
    hblA hqnA hqpowA hcpowA PA kA sysA TA SA SQA NTA rMaxA
    hSA hSQA hNTA hrMaxA hPA_fri hPA_ma hwA hckA hksA hTA hadmA hpinA hmainA hplainA s₀
  refine ⟨vV, hvV, vA, hvA, ?_⟩
  intro idxA innerChildren innerCalls outerChildren outerCalls R_inner R hRel
    A adv Q WV WA hQ hWV hWA output d errO E₃ hOuter hAccTrue Qin WVin WAin rootOf
  have hE₃Eq : E₃ =
      (pairSetup setupAV specO.setupO).bind fun p =>
        (adv (p.1, specO.vkBytesO p.2)).bind fun a =>
          (specO.verifyO (specO.attemptO p.2 (output (p.1, a)))).bind fun okO =>
            .pure ((p, a), okO) := by
    simp only [E₃, Ix.Cert.Aggr.Recursion.experiment, afterSetup, outerOnlyRomVerifier,
      bind_assoc, pure_bind]
  have hOuterE₃ : prob (fun out l =>
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₃ [] ≤ errO := by
    rw [hE₃Eq, prob_threeStage_outerOnly_eq setupAV specO adv output]
    exact hOuter
  have hInnerE₃ : prob (fun out l =>
      BadLog (R_inner out.1.1.1.1).verifier (R_inner out.1.1.1.1).Good l) E₃ [] ≤
      prefixSimBound NTV SQV (NTV + 1 + NTA) Qin WVin +
      prefixSimBound NTA SQA (NTV + 1 + NTA) Qin WAin := by
    let repack : (((Digest × Digest) × Digest) × ((Digest × A) × Bool)) →
        ((((Digest × Digest) × Digest) × Digest) × A) × Bool :=
      fun r => (((r.1, r.2.1.1), r.2.1.2), r.2.2)
    have hRe : E₃ =
        (afterSetup setupAV (jointInnerAdv specO adv output)).bind fun r => .pure (repack r) := by
      simp only [E₃, Ix.Cert.Aggr.Recursion.experiment, afterSetup, pairSetup, jointInnerAdv,
        outerOnlyRomVerifier, bind_assoc, pure_bind, repack]
    rw [hRe, prob_bind_pure]
    have hQIn := jointInnerAdv_queryBound specO hQ output
    have hWVIn : ∀ kAV, (jointInnerAdv specO adv output kAV).QueryCost
        (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WVin := by
      intro kAV
      unfold jointInnerAdv
      have hwt := fun x => transcriptLoad_le .v6Batch (PV.bounds.shards + 1) x
      exact ((specO.setupO_queryBound.queryCost hwt).bind fun ko =>
        (hWV (kAV, specO.vkBytesO ko)).bind fun a =>
          ((specO.verifyO_queryBound _).queryCost hwt).bind fun _ =>
            queryCost_pure _ 0).mono (by simp only [WVin]; omega)
    have hWAIn : ∀ kAV, (jointInnerAdv specO adv output kAV).QueryCost
        (transcriptLoad .v6Batch (SA + 1)) WAin := by
      intro kAV
      unfold jointInnerAdv
      have hwt := fun x => transcriptLoad_le .v6Batch (SA + 1) x
      exact ((specO.setupO_queryBound.queryCost hwt).bind fun ko =>
        (hWA (kAV, specO.vkBytesO ko)).bind fun a =>
          ((specO.verifyO_queryBound _).queryCost hwt).bind fun _ =>
            queryCost_pure _ 0).mono (by simp only [WAin]; omega)
    have hmono : ∀ (r : ((Digest × Digest) × Digest) × ((Digest × A) × Bool)) (l : Log ByteAns),
        BadLog (R_inner (repack r).1.1.1.1).verifier (R_inner (repack r).1.1.1.1).Good l →
        LogInvalidAcceptedWith (fun _ => 0) PV kV vV
          (fun l' d pb => ExtractedFieldPlainBaseValidBytes kV sysV TV PV.bounds (569 / 1024) l' d pb) l ∨
        LogInvalidAcceptedWith (fun _ => 0) (PA r.1.1) (kA r.1.1) (vA r.1.1)
          (fun l' d pb => ExtractedFieldPlainBaseValidBytes (kA r.1.1) (sysA r.1.1) (TA r.1.1)
            (PA r.1.1).bounds (569 / 1024) l' d pb) l := by
      intro r l hbad
      dsimp only [repack, R_inner] at hbad
      exact badLog_entryWeak_to_logInvalid (hvA r.1.1) hvV (hwA r.1.1) (hckA r.1.1) (hksA r.1.1)
        hwV hckV hksV (innerChildren r.1.1) (innerCalls r.1.1) hbad
    have hpm := prob_mono hmono (afterSetup setupAV (jointInnerAdv specO adv output)) []
    have hdp := hdep _ (jointInnerAdv specO adv output) Qin WVin WAin hQIn hWVIn hWAIn
    exact hpm.trans hdp
  have hlogBound : prob (fun out l =>
      let Rcur := R out.1.1.1.1
      specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
      ValidTreeCallsLogged Rcur l (rootOf out) (1 + d) ∧
      ∃ p n, p.length ≤ 1 + d ∧
        nodeAt Rcur.children l (rootOf out) p = some n ∧
        ¬ RelativizedValid Rcur l n) E₃ [] ≤
      errO +
        (prefixSimBound NTV SQV (NTV + 1 + NTA) Qin WVin +
         prefixSimBound NTA SQA (NTV + 1 + NTA) Qin WAin) := by
    have hsplit : prob (fun out l =>
        let Rcur := R out.1.1.1.1
        specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
        ValidTreeCallsLogged Rcur l (rootOf out) (1 + d) ∧
        ∃ p n, p.length ≤ 1 + d ∧
          nodeAt Rcur.children l (rootOf out) p = some n ∧
          ¬ RelativizedValid Rcur l n) E₃ [] ≤
        prob (fun out l => specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
          ¬ specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))) E₃ [] +
        prob (fun out l => BadLog (R_inner out.1.1.1.1).verifier (R_inner out.1.1.1.1).Good l)
          E₃ [] := by
      refine prob_le_add_of_outcome ?_
      intro out l hout ⟨hOA, hlog, p, n, hp, hn, hnv⟩
      by_cases hG : specO.OuterStmt out.1.1.2 (output (out.1.1.1, out.1.2))
      · refine Or.inr ?_
        by_contra hnb
        have hroot : Outcome
            (specO.verifyO (specO.attemptO out.1.1.2 (output (out.1.1.1, out.1.2)))) l true l :=
          root_stays hout (hAccTrue out l hout hOA)
        exact hnv (all_relativizedValid_outerUnified_of_root specO hvO (hRel out.1.1.1.1)
          hroot hG hnb hlog p n hp hn)
      · exact Or.inl ⟨hOA, hG⟩
    exact hsplit.trans (add_le_add hOuterE₃ hInnerE₃)
  refine ⟨?_, hlogBound⟩
  let pairs (out : ((((Digest × Digest) × Digest) × Digest) × A) × Bool) (l : Log ByteAns)
      (e : Sigma ByteAns) : Prop :=
    ∃ (p : List ℕ) (n : OuterExtractNode), p.length < 1 + d ∧
      nodeAt (R out.1.1.1.1).children l (rootOf out) p = some n ∧
      RelativizedValid (R out.1.1.1.1) l n ∧
      ∃ c ∈ (R out.1.1.1.1).children l n, ((R out.1.1.1.1).calls l n c).dlookup e.1 = some e.2
  have hunlog : prob (fun rl l' =>
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent (R rl.1.1.1.1.1) rl.2 (rootOf rl.1) (1 + d) G) ∧
      ¬ ValidTreeCallsLogged (R rl.1.1.1.1.1) rl.2 (rootOf rl.1) (1 + d))
    (resolveWith E₃ fun out l =>
      queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d))) [] ≤ 1 / (2 : ℝ) ^ 256 := by
    have hcard : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
      rw [Nat.cast_pow, Nat.cast_ofNat]
    refine (prob_mono_of_outcome ?_).trans
      ((prob_unlogged_pairs_le_inv_card E₃
        (fun out l => queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d)))
        pairs (M := 2 ^ 256) (by positivity) (fun _ => card_digest.ge)).trans_eq hcard)
    rintro ⟨out, l⟩ l' hout ⟨⟨G, hG, hcon⟩, hnl⟩
    obtain ⟨-, _, hq⟩ := outcome_resolveWith hout
    refine ⟨?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩
      have hGx := hcon p n hp hn hvn c hc x y hxy
      have hmem := mem_treeCalls_of_nodeAt hp hn hc (mem_of_dlookup_eq_some' hxy)
      obtain ⟨y', hy'⟩ := outcome_queryAll_mem hq ⟨x, y⟩ hmem
      exact ((hG x y' hy').symm.trans hGx) ▸ hy'
    · exact fun hall => hnl fun p n hp hn hvn c hc x y hxy =>
        hall ⟨x, y⟩ ⟨p, n, hp, hn, hvn, c, hc, hxy⟩
  have hsplitR : prob (fun rl l' =>
      let Rcur := R rl.1.1.1.1.1
      specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent Rcur rl.2 (rootOf rl.1) (1 + d) G) ∧
      ∃ p n, p.length ≤ 1 + d ∧
        nodeAt Rcur.children rl.2 (rootOf rl.1) p = some n ∧
        ¬ RelativizedValid Rcur rl.2 n)
    (resolveWith E₃ fun out l =>
      queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d))) [] ≤
    prob (fun rl _ =>
      let Rcur := R rl.1.1.1.1.1
      specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
      ValidTreeCallsLogged Rcur rl.2 (rootOf rl.1) (1 + d) ∧
      ∃ p n, p.length ≤ 1 + d ∧
        nodeAt Rcur.children rl.2 (rootOf rl.1) p = some n ∧
        ¬ RelativizedValid Rcur rl.2 n)
    (resolveWith E₃ fun out l =>
      queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d))) [] +
    prob (fun rl l' =>
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
        ValidTreeOracleConsistent (R rl.1.1.1.1.1) rl.2 (rootOf rl.1) (1 + d) G) ∧
      ¬ ValidTreeCallsLogged (R rl.1.1.1.1.1) rl.2 (rootOf rl.1) (1 + d))
    (resolveWith E₃ fun out l =>
      queryAll (treeCalls (R out.1.1.1.1) l (rootOf out) (1 + d))) [] := by
    refine prob_le_add_of_outcome ?_
    rintro ⟨out, l⟩ _ _ ⟨hOA, hcon, hfail⟩
    by_cases hlog : ValidTreeCallsLogged (R out.1.1.1.1) l (rootOf out) (1 + d)
    · exact Or.inl ⟨hOA, hlog, hfail⟩
    · exact Or.inr ⟨hcon, hlog⟩
  refine hsplitR.trans (add_le_add ?_ hunlog)
  rw [prob_resolveWith_fst (E := fun out l =>
    let Rcur := R out.1.1.1.1
    specO.OuterAccepts out.1.1.2 (output (out.1.1.1, out.1.2)) l ∧
    ValidTreeCallsLogged Rcur l (rootOf out) (1 + d) ∧
    ∃ p n, p.length ≤ 1 + d ∧
      nodeAt Rcur.children l (rootOf out) p = some n ∧
      ¬ RelativizedValid Rcur l n)]
  exact hlogBound

/-! ## Section 4: `FixedIxvmKey` Specializations (Inner `AcceptedSound` Discharged) -/

/-- Unified 1-hop `AcceptedSound` on `outerUnifiedRecSystem` for `FixedIxvmKey` (targeting
`OuterInnerWitnessedRel` and `CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)`), discharged
directly from `AcceptedSoundFixed.acceptedSound_fixed_weak` and
`AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak`. -/
theorem outerUnifiedAcceptedSound_fixed_ixvm_aggr {AttO : Type}
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest)
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA)
    (hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV)
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hOuterWit : ∀ l ko cp,
      Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
      specO.OuterStmt ko cp →
      ∃ rootInner : ByteNode,
        outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner) :
    let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
    let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
      proofMessagesBytes idxA hvA hvV sel.children innerCalls
    let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
    AcceptedSound R (OuterExtractLeaf kA kV)
      (fun n => match n with
        | .outer _ _ => True
        | .inner bn =>
            Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn)
      (OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
        (FixedExecChildren s kb tbl linkA.cert) kA kV) := by
  intro sel R_inner R
  have hInnerCap := acceptedSound_fixed_weak_compiledCap hvA hvV P hchkA hsA linkA hchkV hsV innerCalls
  have hInnerRel := acceptedSound_aggrWitnessedRelFor_fixed_weak preparedA hsrc hfind hvA hvV P
    hchkA hsA linkA hchkV hsV innerCalls
  exact outerUnifiedAcceptedSound_outerInnerWitnessed specO hvO preambleOf preparedA claimArgsOf
    (FixedExecChildren s kb tbl linkA.cert) kA kV hOuterWit ⟨hInnerCap.leaf, hInnerRel.inner⟩

/-- **Transparent `OuterCompact` → `FixedIxvmKey` 1-hop relativized-ROM extraction** (zero
`ChildKnowledgeAfter`, inner `AcceptedSound` discharged). Specializes
`outer_compact_relativized_extract_core` using `AcceptedSoundFixed.acceptedSound_fixed_weak` and
`AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak`, plugging directly into
`OuterCompactStepWitnessed`, `InnerAggrKeyBound`, `OuterInnerWitnessedRel`, and
`OuterExtractedInnerFails` with the named extractor
`(RelativizedValid R, pruneLeaves (OuterExtractLeaf kA kV) R.children)`. -/
theorem outer_relativized_extract_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (s₀ : Digest) :
    let NTO := fixedRootQueries GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
    InnerAggrKeyBound progA kA ∧
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
      ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV sel.children innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        let ch := pruneLeaves (OuterExtractLeaf kA kV) R.children
        (∀ l ko cp,
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          OuterMirrorLenientHolds (preambleOf cp) →
          ∃ rootInner : ByteNode,
            outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner) →
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        (∀ l n, RelativizedValid R_inner l n → ¬ IsVmNode kA kV n →
          FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l n)) ∧
        (∀ l n, RelativizedValid R l n → ¬ OuterExtractLeaf kA kV n →
          OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
            (FixedExecChildren s kb tbl linkA.cert) kA kV n (ch l n)) ∧
        (∀ l n, RelativizedValid R l n → OuterExtractLeaf kA kV n →
          OuterExtractLeafValidFullVSet hΩ kA kV idxV n) ∧
        (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray) (d : ℕ),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let workO : ℝ := (((NTO + Q) + (NTO + NO) + WO : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (.outer rl.1.1.1 (output rl.1.1.2)) d rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (.outer r.1.1 (output r.1.2)) d l) E₀ [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 := by
  intro NTO NO preambleOf
  obtain ⟨vO, hvO, vA, hvA, vV, hvV, hcore⟩ :=
    outer_compact_relativized_extract_core hP hpre LO hret hsysO hckO hwO hrootO hkcO
      P.decA hchkA hsA P.decV hchkV hsV s₀
  refine ⟨hAggrKey, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro specO sel innerCalls outerChildren outerCalls R_inner R ch hOuterWit hRel
  have hFixedAcc := acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV innerCalls
  have hUniAcc := outerUnifiedAcceptedSound_fixed_ixvm_aggr preparedA hsrc hfind specO hvO
    preambleOf hvA hvV P hchkA hsA linkA hchkV hsV innerCalls outerChildren outerCalls hOuterWit
  have hLeafLift : ∀ n, OuterExtractLeaf kA kV n →
      (match n with
        | .outer _ _ => True
        | .inner bn =>
            Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn) →
      OuterExtractLeafValidFullVSet hΩ kA kV idxV n := by
    intro n hL hH
    cases n with
    | outer _ _ => exact False.elim hL
    | inner bn => exact hLeafSound bn hL hH
  refine ⟨fun l n hv hnv => hFixedAcc.inner l n (accepts_of_outcome hv.1) hv.2 hnv,
    fun l n hv hnl => by
      dsimp only [ch]
      rw [pruneLeaves_of_not_leaf hnl]
      exact hUniAcc.inner l n (accepts_of_outcome hv.1) hv.2 hnl,
    fun l n hv hL => hLeafLift n hL (hUniAcc.leaf l n (accepts_of_outcome hv.1) hv.2 hL),
    fun l n hL => pruneLeaves_of_leaf hL, ?_⟩
  intro A adv Q WO hQ hWO WI hWI output d
  exact hcore idxA _ innerCalls outerChildren outerCalls hRel
    (OuterExtractLeaf kA kV) _
    (OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV)
    hUniAcc
    (fun Valid' ch' n₀ _ l => OuterExtractedInnerFails preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails Valid' ch' n₀ d l)
    d
    (fun l n₀ hall hleafV hwit hprune => by
      cases n₀ with
      | outer ko cp =>
        exact not_outerExtractedInnerFails_of_valid hΩ hAggrKey hImp hall
          (fun l' n hv hL => hLeafLift n hL (hleafV l' n hv hL)) hwit hprune
      | inner _ => exact id)
    A adv Q WO hQ hWO WI hWI output

/-- **Hiding (`v6-zk`) `OuterCompact` → `FixedIxvmKey` 1-hop relativized-ROM extraction**
(soundness-only, zero `ChildKnowledgeAfter`, inner `AcceptedSound` discharged). Uses the `123.7`-bit
single-verifier `v6-zk` outer bound with no privacy or hiding claim. -/
theorem outer_zk_relativized_extract_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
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
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (s₀ : Digest) :
    let NTO := fixedRootQueriesZk GoldilocksExt3.starkModel sysO TO
    let NO := ByteQueries.byteBatchQueries sysO.fri.numQueries 1
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactZkSingleOf (KeygenZk.zkKeyWith keyO default).compactShape cp.1 cp.2).preamble
    InnerAggrKeyBound progA kA ∧
    ∃ (vO : Digest × ZkSingleAttempt → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckZkOf Pf keyO sysO TO) (NTO + NO) vO)
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let specO := (outerZkImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
      ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV sel.children innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        let ch := pruneLeaves (OuterExtractLeaf kA kV) R.children
        (∀ l ko cp,
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          OuterMirrorLenientHolds (preambleOf cp) →
          ∃ rootInner : ByteNode,
            outerChildren l ko cp = [rootInner] ∧ OuterCompactStepWitnessed preambleOf cp rootInner) →
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray) (d : ℕ),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          let workO : ℝ := (((NTO + Q) + (NTO + NO) : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (.outer rl.1.1.1 (output rl.1.1.2)) d rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (.outer r.1.1 (output r.1.2)) d l) E₀ [] ≤
            workO / (2 : ℝ) ^ (123.7 : ℝ) + workI / 2 ^ 123 := by
  intro NTO NO preambleOf
  obtain ⟨vO, hvO, vA, hvA, vV, hvV, hcore⟩ :=
    outer_zk_relativized_extract_core hP hpre LO hret hsysO hckO hwO hrwO hmlO hrootO hkcO
      P.decA hchkA hsA P.decV hchkV hsV s₀
  refine ⟨hAggrKey, vO, hvO, vA, hvA, vV, hvV, ?_⟩
  intro specO sel innerCalls outerChildren outerCalls R_inner R ch hOuterWit hRel A adv Q hQ WI hWI
    output d
  have hUniAcc := outerUnifiedAcceptedSound_fixed_ixvm_aggr preparedA hsrc hfind specO hvO
    preambleOf hvA hvV P hchkA hsA linkA hchkV hsV innerCalls outerChildren outerCalls hOuterWit
  exact hcore idxA _ innerCalls outerChildren outerCalls hRel
    (OuterExtractLeaf kA kV) _
    (OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV)
    hUniAcc
    (fun Valid' ch' n₀ _ l => OuterExtractedInnerFails preambleOf preparedA claimArgsOf
      (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails Valid' ch' n₀ d l)
    d
    (fun l n₀ hall hleafV hwit hprune => by
      cases n₀ with
      | outer ko cp =>
        exact not_outerExtractedInnerFails_of_valid hΩ hAggrKey hImp hall
          (fun l' n hv hL => by
            cases n with
            | outer _ _ => exact False.elim hL
            | inner bn => exact hLeafSound bn hL (hleafV l' (.inner bn) hv hL))
          hwit hprune
      | inner _ => exact id)
    A adv Q hQ WI hWI output

/-- Direct `FixedInnerWitnessed` specialization of `outer_relativized_extract_core` using
`AcceptedSoundFixed.acceptedSound_fixed_weak` (without fixing `preparedA` or a leaf-soundness
universe `VSet.{u}`). -/
theorem outer_relativized_extract_fixed_weak {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (hOuterQueries : specO.queryBoundSetupO + specO.queryBoundVerifyO ≤ 2 ^ 47)
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier
        (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) vV),
      let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
      ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (OuterWit : Digest → ByteArray × ByteArray → List ByteNode → Prop),
        let R_inner := twoKeyEntryRecSystemWeak (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes idxA hvA hvV sel.children innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        (∀ l ko cp,
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          specO.OuterStmt ko cp →
          OuterWit ko cp (outerChildren l ko cp)) →
        OuterRelativized specO hvO R_inner outerChildren outerCalls →
        AcceptedSound R
          (OuterExtractLeaf kA kV)
          (fun n => match n with
            | .outer _ _ => True
            | .inner bn => Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
                kA kV sysV TV idxV bn)
          (fun n cs => match n with
            | .outer ko cp => ∃ cs', cs = cs'.map OuterExtractNode.inner ∧ OuterWit ko cp cs'
            | .inner bn => ∃ cs', cs = cs'.map OuterExtractNode.inner ∧
                FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA bn cs') ∧
        ∀ (TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
            (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
            OuterExtractNode → ℕ → Log ByteAns → Prop)
          (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
          (∀ p n, p.length ≤ 1 + d →
            nodeAt (pruneLeaves (OuterExtractLeaf kA kV) R.children) l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → OuterExtractLeaf kA kV n →
            match n with
            | .outer _ _ => True
            | .inner bn => Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
                kA kV sysV TV idxV bn) →
          (∀ l' n, RelativizedValid R l' n → ¬ OuterExtractLeaf kA kV n →
            match n with
            | .outer ko cp => ∃ cs',
                pruneLeaves (OuterExtractLeaf kA kV) R.children l' n =
                  cs'.map OuterExtractNode.inner ∧ OuterWit ko cp cs'
            | .inner bn => ∃ cs',
                pruneLeaves (OuterExtractLeaf kA kV) R.children l' n =
                  cs'.map OuterExtractNode.inner ∧
                FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA bn cs') →
          (∀ l' n, OuterExtractLeaf kA kV n →
            pruneLeaves (OuterExtractLeaf kA kV) R.children l' n = []) →
          ¬ TreeFails (RelativizedValid R)
              (pruneLeaves (OuterExtractLeaf kA kV) R.children) n₀ (1 + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q : ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          ∀ (WI : Bool → ℕ),
          (∀ b vk, (adv vk).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray) (errO : ℝ),
          let E₀ := experiment R.verifier
            (afterSetup specO.setupO (fun ko => adv (specO.vkBytesO ko)))
            (fun p => .outer p.1 (output p.2))
          prob (fun out l =>
              specO.OuterAccepts out.1.1 (output out.1.2) l ∧
              ¬ specO.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤ errO →
          (∀ out l, Outcome E₀ [] out l →
            specO.OuterAccepts out.1.1 (output out.1.2) l → out.2 = true) →
          let NS_I := fixedRootQueries GoldilocksExt3.starkModel (sysA.withFixedCommit default) TA +
            fixedRootQueries GoldilocksExt3.starkModel (sysV.withFixedCommit default) TV
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) G) ∧
              TreeFails (RelativizedValid R)
                (pruneLeaves (OuterExtractLeaf kA kV) R.children)
                (.outer rl.1.1.1 (output rl.1.1.2)) (1 + d) rl.2)
            (resolveTree R (1 + d) (fun r => .outer r.1.1 (output r.1.2)) E₀) [] ≤
            errO +
              (((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries +
                max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 +
              1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (.outer r.1.1 (output r.1.2)) (1 + d) ∧
              TreeFails (RelativizedValid R)
                (pruneLeaves (OuterExtractLeaf kA kV) R.children)
                (.outer r.1.1 (output r.1.2)) (1 + d) l) E₀ [] ≤
            errO +
              (((NS_I + specO.queryBoundSetupO + Q) + R.verifier.queries +
                max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
  obtain ⟨_, vA, hvA, vV, hvV, hlogged⟩ :=
    outer_relativized_extract_core_logged specO hvO hOuterQueries
      P.decA hchkA hsA P.decV hchkV hsV s₀
  refine ⟨vA, hvA, vV, hvV, ?_⟩
  intro sel innerCalls outerChildren outerCalls OuterWit R_inner R hOuterWit hRel
  have hUniAcc := outerUnifiedAcceptedSound specO hvO (outerCalls := outerCalls) hOuterWit
    (acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV innerCalls)
  refine ⟨hUniAcc, ?_⟩
  intro TreeFails d hNotFails A adv Q hQ WI hWI output errO E₀ hOuter hAccTrue _
  have hlb := hlogged idxA _ innerCalls outerChildren outerCalls hRel
    (OuterExtractLeaf kA kV) _ _ hUniAcc TreeFails d hNotFails
    A adv Q hQ WI hWI output errO hOuter hAccTrue
  exact ⟨prob_resolveTree_of_logged E₀ R (fun r => .outer r.1.1 (output r.1.2)) (1 + d)
    (fun r l => specO.OuterAccepts r.1.1 (output r.1.2) l)
    (fun r l => TreeFails (RelativizedValid R)
      (pruneLeaves (OuterExtractLeaf kA kV) R.children)
      (.outer r.1.1 (output r.1.2)) (1 + d) l) hlb, hlb⟩

/-! ## Section 5: Non-Vacuity Witnesses and Negative Controls -/

/-- Negative control: `outerOnlyRomVerifier` rejects every `.inner` node from every log. -/
theorem outerOnlyRomVerifier_rejects_all_inner {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (l : Log ByteAns) (bn : ByteNode) :
    ¬ Accepts (outerOnlyRomVerifier specO hvO) l (.inner bn) := by
  rintro ⟨_, _, hv⟩
  cases hv

/-- `outerUnifiedRomVerifier` accepts every `.inner` node accepted by `vInner` (unlike
`outerOnlyRomVerifier`). -/
theorem outerUnifiedRomVerifier_accepts_inner_of_vInner {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {vInner : RomVerifier ByteAns ByteNode} {l : Log ByteAns} {bn : ByteNode}
    (h : Accepts vInner l bn) :
    Accepts (outerUnifiedRomVerifier specO hvO vInner) l (.inner bn) :=
  (outerUnifiedRomVerifier_accepts_inner_iff specO hvO vInner l bn).mpr h

/-- Negative control: `outerUnifiedRomVerifier` rejects every `.inner` node rejected by `vInner`
(unlike a trivial accept-all verifier). -/
theorem outerUnifiedRomVerifier_rejects_inner_of_vInner_rejects {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    {vInner : RomVerifier ByteAns ByteNode} {l : Log ByteAns} {bn : ByteNode}
    (h : ¬ Accepts vInner l bn) :
    ¬ Accepts (outerUnifiedRomVerifier specO hvO vInner) l (.inner bn) :=
  fun ha => h ((outerUnifiedRomVerifier_accepts_inner_iff specO hvO vInner l bn).mp ha)

/-- Negative control: `outerUnifiedRomVerifier` rejects every `.outer` node rejected by
`outerOnlyRomVerifier`. -/
theorem outerUnifiedRomVerifier_rejects_outer_of_outerOnly_rejects {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO)
    (vInner : RomVerifier ByteAns ByteNode)
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray}
    (h : ¬ Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp)) :
    ¬ Accepts (outerUnifiedRomVerifier specO hvO vInner) l (.outer ko cp) :=
  fun ha => h ((outerUnifiedRomVerifier_accepts_outer_iff specO hvO vInner l ko cp).mp ha)

/-- **Concrete separation control:** for any outer verifier `(specO, hvO)`, exhibits a concrete
inner verifier `vInner` and two concrete `ByteNode`s `(bnGood, bnBad)` such that:
1. `outerUnifiedRomVerifier` accepts `.inner bnGood`, while `outerOnlyRomVerifier` rejects it;
2. `outerUnifiedRomVerifier` rejects `.inner bnBad`. -/
theorem outerUnifiedRomVerifier_inner_controls {AttO : Type}
    (specO : ThreeStageOuterSpec Digest AttO)
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO) :
    ∃ (vInner : RomVerifier ByteAns ByteNode) (bnGood bnBad : ByteNode),
      Accepts (outerUnifiedRomVerifier specO hvO vInner) [] (.inner bnGood) ∧
      ¬ Accepts (outerOnlyRomVerifier specO hvO) [] (.inner bnGood) ∧
      ¬ Accepts (outerUnifiedRomVerifier specO hvO vInner) [] (.inner bnBad) := by
  let vInner : RomVerifier ByteAns ByteNode :=
    { verdict := fun _ bn => bn.1.size == 1
      verifyM := fun bn => .pure (bn.1.size == 1)
      queries := 0
      run_eq := fun _ _ => rfl
      queryBound := fun _ => trivial }
  let bnGood : ByteNode := (ByteArray.mk #[1], ByteArray.empty, ByteArray.empty)
  let bnBad : ByteNode := (ByteArray.empty, ByteArray.empty, ByteArray.empty)
  refine ⟨vInner, bnGood, bnBad, ?_, outerOnlyRomVerifier_rejects_all_inner specO hvO [] bnGood, ?_⟩
  · exact ⟨fun _ => default, fun _ _ h => by simp at h, rfl⟩
  · rintro ⟨_, _, hv⟩
    simp [outerUnifiedRomVerifier, vInner, bnBad] at hv

/-- **General refutation of `OuterRelativized` at the outer-to-inner hop:** if an accepted,
witness-valid outer node emits a child whose call table is logged in `l` yet `R_inner.verifier`
rejects that child against some oracle extending `l`, then `OuterRelativized` fails. -/
theorem not_outerRelativized_of_false_outer_child {AttO : Type}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {c : ByteNode}
    (hAcc : Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp))
    (hG : specO.OuterStmt ko cp) (hc : c ∈ outerChildren l ko cp)
    (hlog : CallsLogged (outerCalls l ko cp c) l)
    (f : DomainSep.KeyedInput → Digest)
    (hrej : R_inner.verifier.verdict (l.toFun f) c = false) :
    ¬ OuterRelativized specO hvO R_inner outerChildren outerCalls := fun hRel => by
  have hst := hRel.outerStays l ko cp hAcc hG c hc hlog
  have hrun := (R_inner.verifier.run_eq c (l.toFun f)).symm.trans (hst.run_toFun f)
  rw [hrej] at hrun
  cases hrun

/-- **General refutation of `OuterRelativized` in the inner subtree:** a non-relativized `R_inner`
refutes `OuterRelativized`. -/
theorem not_outerRelativized_of_false_inner {AttO : Type}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    {R_inner : RecSystem ByteAns ByteNode}
    {outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    (h : ¬ Relativized R_inner) :
    ¬ OuterRelativized specO hvO R_inner outerChildren outerCalls :=
  fun hRel => h hRel.innerRel

/-- Fixed probe query used by `outerRelativized_honest_nonvacuous`. -/
private def probeKey : DomainSep.KeyedInput :=
  DomainSep.plainInput ByteArray.empty

/-- Nontrivial 1-query inner verifier accepting `bn` iff `bn.1 = (G probeKey).toBytes`. -/
private noncomputable def honestInnerVerifier : RomVerifier ByteAns ByteNode where
  verdict G bn := @decide (bn.1 = (G probeKey).toBytes) (Classical.propDecidable _)
  verifyM bn := (query probeKey).bind fun d =>
    .pure (@decide (bn.1 = d.toBytes) (Classical.propDecidable _))
  queries := 1
  run_eq _ _ := by simp
  queryBound _ := fun _ => trivial

/-- Nontrivial 1-query inner recursive system (leaf at `bn.2.1.isEmpty`, single-child step peeling
one byte from `bn.2.1` and recording `probeKey ↦ d`). -/
private noncomputable def honestInnerSystem : RecSystem ByteAns ByteNode where
  verifier := honestInnerVerifier
  Good l bn := ∃ d : Digest, l.dlookup probeKey = some d ∧ bn.1 = d.toBytes
  children _ bn :=
    match bn.2.1.data.toList with
    | [] => []
    | _ :: rest => [(bn.1, ⟨rest.toArray⟩, ByteArray.empty)]
  calls l _ _ :=
    match l.dlookup probeKey with
    | some d => [⟨probeKey, d⟩]
    | none => []

/-- Nontrivial 1-query outer verifier checking `G probeKey = att`. -/
private noncomputable def honestOuterVerdict (G : DomainSep.KeyedInput → Digest) (att : Digest) :
    Bool :=
  @decide (G probeKey = att) (Classical.propDecidable _)

private noncomputable def honestOuterVerifyM (att : Digest) : OracleComp ByteAns Bool :=
  (query probeKey).bind fun d => .pure (@decide (d = att) (Classical.propDecidable _))

private theorem honestOuter_computes :
    ComputesByteVerifier honestOuterVerdict 1 honestOuterVerifyM where
  run_eq _ _ := by simp [honestOuterVerdict, honestOuterVerifyM]
  queryBound _ := fun _ => trivial

private noncomputable def honestOuterSpec : ThreeStageOuterSpec Digest Digest where
  setupO := query probeKey
  queryBoundSetupO := 1
  setupO_queryBound := queryBound_query probeKey
  vkBytesO := Digest.toBytes
  attemptO := fun ko _ => ko
  verifyO := honestOuterVerifyM
  queryBoundVerifyO := 1
  verifyO_queryBound := honestOuter_computes.queryBound
  OuterAccepts := fun ko cp l =>
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      G probeKey = ko ∧ cp.1 = ko.toBytes
  outerAccepts_dlookup := fun ko cp _ l₁ l₂ hl => by
    constructor <;> rintro ⟨G, hG, h1, h2⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).trans hxy), h1, h2⟩
    · exact ⟨G, fun x y hxy => hG x y ((hl x).symm.trans hxy), h1, h2⟩
  outerAccepts_prefix_anti := fun {_ _ _ _} hpre ⟨G, hG, h1, h2⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), h1, h2⟩
  OuterStmt := fun ko _ => ko = ko

/-- **Honest non-vacuity witness:** instantiates every hypothesis of
`outer_relativized_sound_generic` and `outer_relativized_sound_logged_generic` on a nontrivial
oracle-querying 1-hop outer+inner system (`honestOuterSpec` + `honestInnerSystem`). Acceptance and
oracle consistency hold with probability `1`, the oracle-consistent failure bound is
`1 / 2 ^ 256 < 1`, and the logged failure bound is `0 < 1`. -/
theorem outerRelativized_honest_nonvacuous :
    let outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode :=
      fun _ ko _ => [(ko.toBytes, ByteArray.empty, ByteArray.empty)]
    let outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns :=
      fun _ ko _ _ => [⟨probeKey, ko⟩]
    let R := outerUnifiedRecSystem honestOuterSpec honestOuter_computes honestInnerSystem
      outerChildren outerCalls
    let Leaf : OuterExtractNode → Prop := fun n => match n with
      | .outer _ _ => False
      | .inner bn => bn.2.1.data.toList = []
    let TreeFails : (Log ByteAns → OuterExtractNode → Prop) →
        (Log ByteAns → OuterExtractNode → List OuterExtractNode) →
        OuterExtractNode → ℕ → Log ByteAns → Prop :=
      fun _ ch n₀ D l => ∃ p bn, p.length ≤ D ∧ nodeAt ch l n₀ p = some (.inner bn) ∧
        bn.1.size ≠ 32
    let adv : Digest → OracleComp ByteAns ByteArray := fun ko => .pure ko.toBytes
    let rootO : Digest × ByteArray → OuterExtractNode := fun p => .outer p.1 (p.2, ByteArray.empty)
    let E₀ := experiment R.verifier (afterSetup honestOuterSpec.setupO adv) rootO
    OuterRelativized honestOuterSpec honestOuter_computes honestInnerSystem
      outerChildren outerCalls ∧
    prob (fun rl l' =>
        honestOuterSpec.OuterAccepts rl.1.1.1 (rl.1.1.2, ByteArray.empty) rl.2 ∧
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) 1 G)
      (resolveTree R 1 (fun r => rootO r.1) E₀) [] = 1 ∧
    prob (fun rl l' =>
        honestOuterSpec.OuterAccepts rl.1.1.1 (rl.1.1.2, ByteArray.empty) rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) 1 G) ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO rl.1.1) 1 rl.2)
      (resolveTree R 1 (fun r => rootO r.1) E₀) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    prob (fun r l =>
        honestOuterSpec.OuterAccepts r.1.1 (r.1.2, ByteArray.empty) l ∧
        ValidTreeCallsLogged R l (rootO r.1) 1 ∧
        TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) (rootO r.1) 1 l) E₀ [] ≤ 0 := by
  intro outerChildren outerCalls R Leaf TreeFails adv rootO E₀
  have hRel : OuterRelativized honestOuterSpec honestOuter_computes honestInnerSystem
      outerChildren outerCalls := by
    refine ⟨fun l ko cp _ _ c hc hlog => ?_, ⟨fun l bn _ hG c hc _ => ?_⟩⟩
    · simp only [outerChildren, List.mem_singleton] at hc
      subst hc
      have hdl : l.dlookup probeKey = some ko :=
        hlog probeKey ko (by
          dsimp only [outerCalls]
          exact List.dlookup_cons_eq (l := ([] : Log ByteAns)) probeKey ko)
      dsimp only [honestInnerSystem, honestInnerVerifier]
      rw [query_bind, outcome_queryBind_of_lookup hdl, outcome_pure]
      exact ⟨(@decide_eq_true _ (Classical.propDecidable _) rfl).symm, rfl⟩
    · obtain ⟨d, hdl, hbn1⟩ := hG
      cases hxs : bn.2.1.data.toList with
      | nil => simp [honestInnerSystem, hxs] at hc
      | cons _ rest =>
        simp only [honestInnerSystem, hxs, List.mem_singleton] at hc
        subst hc
        dsimp only [honestInnerSystem, honestInnerVerifier]
        rw [query_bind, outcome_queryBind_of_lookup hdl, outcome_pure]
        exact ⟨(@decide_eq_true _ (Classical.propDecidable _) hbn1).symm, rfl⟩
  have hInnerAcc : AcceptedSound honestInnerSystem
      (fun bn => bn.2.1.data.toList = [])
      (fun bn => bn.1.size = 32)
      (fun bn cs => bn.1.size = 32 ∧ ∀ c ∈ cs, c.1.size = 32) := by
    refine ⟨fun _ bn _ ⟨d, _, hbn1⟩ _ => by rw [hbn1]; exact Encoding.digest_toBytes_size d,
      fun _ bn _ ⟨d, _, hbn1⟩ _ => ?_⟩
    have hsz : bn.1.size = 32 := by rw [hbn1]; exact Encoding.digest_toBytes_size d
    refine ⟨hsz, fun c hc => ?_⟩
    cases hxs : bn.2.1.data.toList with
    | nil => simp [honestInnerSystem, hxs] at hc
    | cons _ rest =>
      simp only [honestInnerSystem, hxs, List.mem_singleton] at hc
      subst hc
      exact hsz
  have hAcc := outerUnifiedAcceptedSound honestOuterSpec honestOuter_computes
    (outerChildren := outerChildren) (outerCalls := outerCalls)
    (OuterWit := fun _ _ cs => ∀ c ∈ cs, c.1.size = 32)
    (fun _ ko _ _ _ c hc => by
      simp only [outerChildren, List.mem_singleton] at hc
      subst hc
      exact Encoding.digest_toBytes_size ko)
    hInnerAcc
  have hNotFails : ∀ (l : Log ByteAns) (n₀ : OuterExtractNode),
      (∀ p n, p.length ≤ 1 → nodeAt (pruneLeaves Leaf R.children) l n₀ p = some n →
        RelativizedValid R l n) →
      (∀ l' n, RelativizedValid R l' n → Leaf n →
        match n with | .outer _ _ => True | .inner bn => bn.1.size = 32) →
      (∀ l' n, RelativizedValid R l' n → ¬ Leaf n →
        match n with
        | .outer _ _ => ∃ cs' : List ByteNode,
            pruneLeaves Leaf R.children l' n = cs'.map OuterExtractNode.inner ∧
            ∀ c ∈ cs', c.1.size = 32
        | .inner bn => ∃ cs' : List ByteNode,
            pruneLeaves Leaf R.children l' n = cs'.map OuterExtractNode.inner ∧
            bn.1.size = 32 ∧ ∀ c ∈ cs', c.1.size = 32) →
      (∀ l' n, Leaf n → pruneLeaves Leaf R.children l' n = []) →
      ¬ TreeFails (RelativizedValid R) (pruneLeaves Leaf R.children) n₀ 1 l := by
    rintro l n₀ hall hleaf hwit _ ⟨p, bn, hp, hm, hne⟩
    have hv := hall p (.inner bn) hp hm
    by_cases hL : Leaf (.inner bn)
    · exact hne (hleaf l (.inner bn) hv hL)
    · obtain ⟨_, _, hsz, _⟩ := hwit l (.inner bn) hv hL
      exact hne hsz
  have hOuter0 : prob (fun r l =>
      honestOuterSpec.OuterAccepts r.1.1 (r.1.2, ByteArray.empty) l ∧
      ¬ honestOuterSpec.OuterStmt r.1.1 (r.1.2, ByteArray.empty)) E₀ [] ≤ 0 :=
    (prob_eq_zero_of_outcome fun _ _ _ ⟨_, hne⟩ => hne rfl).le
  have hAccTrue : ∀ r l, Outcome E₀ [] r l →
      honestOuterSpec.OuterAccepts r.1.1 (r.1.2, ByteArray.empty) l → r.2 = true := by
    rintro ⟨⟨ko, bs⟩, ok⟩ l hout ⟨G, hG, hGp, _⟩
    obtain ⟨p, l₁, _, hV⟩ := outcome_bind.mp hout
    obtain ⟨ok', l₂, hRun, hP⟩ := outcome_bind.mp hV
    obtain ⟨hpr, rfl⟩ := outcome_pure.mp hP
    cases hpr
    have hrun := hRun.run_eq hG
    simp only [R, outerUnifiedRecSystem, outerUnifiedRomVerifier, honestOuterSpec,
      honestOuterVerifyM, rootO, run_bind, run_query, run_pure, hGp, decide_true] at hrun
    exact hrun.symm
  have hInner0 : prob (fun _ l => BadLog honestInnerSystem.verifier honestInnerSystem.Good l)
      E₀ [] ≤ 0 := by
    refine (prob_eq_zero_of_outcome fun _ l _ ⟨bn, hn, hng⟩ => ?_).le
    dsimp only [honestInnerSystem, honestInnerVerifier] at hn
    rw [query_bind] at hn
    cases hdl : l.dlookup probeKey with
    | none =>
      obtain ⟨_, hy⟩ := (outcome_queryBind_of_fresh hdl _ _ _).mp hn
      have hlen := hy.prefix.length_le
      simp at hlen
    | some d =>
      rw [outcome_queryBind_of_lookup hdl, outcome_pure] at hn
      exact hng ⟨d, hdl, @of_decide_eq_true _ (Classical.propDecidable _) hn.1.symm⟩
  have hbound := outer_relativized_sound_generic honestOuterSpec honestOuter_computes hRel hAcc
    TreeFails 0 hNotFails honestOuterSpec.setupO adv Prod.fst (fun p => (p.2, ByteArray.empty))
    (fun r l => honestOuterSpec.OuterAccepts r.1.1 (r.1.2, ByteArray.empty) l)
    hOuter0 hAccTrue hInner0
  have hlogBound := outer_relativized_sound_logged_generic honestOuterSpec honestOuter_computes hRel
    hAcc TreeFails 0 hNotFails honestOuterSpec.setupO adv Prod.fst (fun p => (p.2, ByteArray.empty))
    (fun r l => honestOuterSpec.OuterAccepts r.1.1 (r.1.2, ByteArray.empty) l)
    hOuter0 hAccTrue hInner0
  refine ⟨hRel, ?_, hbound.trans (by norm_num), by norm_num, hlogBound.trans (by norm_num)⟩
  refine prob_eq_one_of_outcome fun ⟨⟨⟨ko, bs⟩, ok⟩, l⟩ l' hout => ?_
  obtain ⟨hr, _, hq⟩ := outcome_resolveWith hout
  obtain ⟨p, l₁, hA, hV⟩ := outcome_bind.mp hr
  obtain ⟨ko', l₀, hSetup, hA2⟩ := outcome_bind.mp hA
  obtain ⟨d, hdEq, rfl⟩ := (outcome_queryBind_of_fresh rfl _ _ _).mp hSetup
  cases hdEq
  obtain ⟨bs', l₁', hAdv, hAPure⟩ := outcome_bind.mp hA2
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hAdv
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hAPure
  obtain ⟨ok', l₂, hRun, hVPure⟩ := outcome_bind.mp hV
  obtain ⟨hpr, rfl⟩ := outcome_pure.mp hVPure
  cases hpr
  have hdl0 : ([(⟨probeKey, ko⟩ : Sigma ByteAns)]).dlookup probeKey = some ko :=
    List.dlookup_cons_eq (l := ([] : Log ByteAns)) probeKey ko
  dsimp only [R, outerUnifiedRecSystem, outerUnifiedRomVerifier, honestOuterSpec,
    honestOuterVerifyM, rootO] at hRun
  rw [query_bind, List.nil_append, outcome_queryBind_of_lookup hdl0, outcome_pure] at hRun
  obtain ⟨rfl, rfl⟩ := hRun
  refine ⟨⟨_, fun _ _ hxy => Log.toFun_of_dlookup (fun _ => ko) hxy,
      Log.toFun_of_dlookup _ hdl0, rfl⟩,
    l'.toFun (fun _ => ko), fun _ _ hxy => Log.toFun_of_dlookup _ hxy, ?_⟩
  intro path n hplen hn _ c hc x y hxy
  obtain rfl : path = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp only [nodeAt, Option.some.injEq] at hn
  subst hn
  obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
  simp only [R, outerUnifiedRecSystem, outerCalls, rootO] at hxy
  by_cases hx : x = probeKey
  · subst hx
    simp only [List.dlookup_cons_eq, Option.some.injEq] at hxy
    subst hxy
    exact Log.toFun_of_dlookup _ (dlookup_of_prefix hdl0 hq.prefix)
  · simp [List.dlookup, Ne.symm hx] at hxy

end Refine.EndToEnd.OuterRelExtract
