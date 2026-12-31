import Ix.Cert.MultiStark.MultiAritySim
import Ix.Cert.Aggr.PrefixSim
import Ix.Cert.Aggr.EntryGatedWeak
import Ix.Cert.Aggr.RelativizedRom
import IxCCAiur.Compression.WireBridge.OuterHopWireBridge
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMOuterExtract
import IxCCAiur.Compression.Refine.EndToEnd.AcceptedSoundFixed

/-!
# Parametric Multi-Hop Relativized-ROM Extraction (`Refine.EndToEnd.MultiHopRelExtract`)

Replaces `CompiledIxVMOuterExtract.multiHopFinalOnlyRomVerifier` (which returns `false` on every
`.midHop` and `.inner` node, forcing an external `ChildKnowledgeAfter` hypothesis) with a **unified**
`(m + 1)`-hop relativized-ROM recursion verifier and named, adversary-independent extractor over
`MultiHopExtractNode m`, eliminating `ChildKnowledgeAfter` with no branching-factor `B ^ d`, depth
`d`, or tree-size `N` blowup.

## Architecture

1. **Unified multi-hop verifier (`multiHopUnifiedRomVerifier`):** dispatches on
   `MultiHopExtractNode m`:
   * `.finalHop ko cp` → terminal compact-single verifier `specFinal.verifyO` (`.v6Single`,
     parametric in `ShippedFinalHopExtractPackage`, covering both `lb = 4` and `lb = 5`, transparent
     and hiding `--stark-zk`, Option B and Option C);
   * `.midHop i bn` → intermediate `v6Batch` multi-arity pinned **strong** verifier
     `midHopNodeVerifier` wrapping `fixedCheckOf` for hop `i : Fin m` (backed by
     `Ix.Cert.MultiStark.MultiAritySim` at `lb = 4`, `Preset.balanced` / `Preset.ultraZk`,
     `shards ≤ 2 ^ 16`, or `Ix.Cert.Aggr.PrefixSim` for dependent staged setups);
   * `.inner bn` → inner entry-gated two-key aggregation verifier `twoKeyEntryRecSystemWeak`
     wrapping `fixedCheckWeakOf` for `(kA, kV)` (backed by `Ix.Cert.Aggr.EntryGatedWeak` /
     `Ix.Cert.Aggr.RelativizedRom`, or `Ix.Cert.Aggr.PrefixSim` for dependent two-key setup).

   Because no child of any node in `multiHopUnifiedRecSystem` is a `.finalHop` node, the single
   `.finalHop` node reachable at depth `0` is the adversary-returned proof, and
   `experiment R_uni.verifier (afterSetup specFinal.setupO …) (fun p => .finalHop p.1 (output p.2))`
   is **definitionally equal** to the terminal `byteExperiment` (the adversary receives only the
   terminal verifying key and outputs only the terminal proof).

2. **Three-layer `BadLog` decomposition (zero `ChildKnowledgeAfter`):**
   * **Terminal hop:** single-node soundness on the adversary-returned `.finalHop` root (124 bits
     when transparent, 123.7 bits in general), avoiding any requirement for `.v6Single` or `v6-zk`
     inside `MultiAritySim` / `PrefixSim`.
   * **Intermediate hops `i : Fin m`:** simultaneous 124-bit extraction via
     `MultiAritySim.verifyBytesPinned_knowledgeField_multi_sim_setup_bits_124_of_imported`,
     contributing only an additive sum of `m` terms. Staged dependent-setup helpers
     (`stagedMidHops_badLog_le_ep1`, `stagedMidHops_badLog_le_ep1_of_keygenStep`, and
     `dependentTwoKeyWeak_badLog_le`) connect `PrefixSim.stagedSetup` and
     `PrefixSim.dependentTwoKey_rootAndPlainDigest_sim_tight_weak` directly to the same `BadLog`
     predicates.
   * **Inner aggregation subtree:** simultaneous 123-bit weak-verifier extraction via
     `EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123`, contributing one additive
     term independent of inner tree depth `d` and node count.
   * **Unlogged oracle calls:** either bounded once across the entire resolved tree by
     `1 / (2 : ℝ) ^ 256` via `RelativizedRom.prob_unlogged_digest_le` (under
     `ValidTreeOracleConsistent` in `resolveTree`), or dropped with `0` extra loss directly in the
     root experiment under `ValidTreeCallsLogged`.

3. **Explicit `lb = 4` vs `lb = 5`, `stage1Pinning`, `hqdom`, and wire-bridge boundaries:**
   * In the shipped 4-hop `lean-tiling2-v1` ladder (`compactFourHops = 4 = 3 + 1`), intermediate
     hops 1–3 (`i : Fin 3`) use `lb = 4` pinned multi-arity `v6Batch` profiles (`Preset.ultraZk` /
     `Preset.balanced`, `stage1Pinning = true`), while terminal hop 4 uses unpinned `.v6Single`
     `lb = 5` profiles (`stage1Pinning = false`). Intermediate `lb = 5` hops and `.v6Single`
     simultaneous extraction are outside `MultiAritySim` / `PrefixSim`.
   * Because `Key.toPinnedSystem` requires `stage1Pinning = true` while `Key.toSystem` (used by
     `ShippedNarrowHop` and `CompiledIxVMOuterExtract.ShippedHopsBindPins`) requires
     `stage1Pinning = false`, `stage1Pinning_disjoint_shippedNarrowHop_midHopPinnedSpec` records
     that a `MidHopPinnedSpec` and a transparent `ShippedNarrowHop` never share the same `vkBytes`.
     Accordingly, `multiHop_relativized_extract_core` and `fourHop_relativized_extract_fixed_ixvm_aggr`
     use `PinnedMidKeysBindPins` / `PinnedMultiHopExtractedChainValid` /
     `PinnedMultiHopExtractedFails` (mirroring `CompiledIxVMOuterExtract.MultiHopExtractedChainValid`
     and `MultiHopExtractedFails` with `midVk i = (mid i).vkBytes`, reusing `FinalHopStepWitnessed`,
     `MidHopStepWitnessed`, `MultiHopWitnessedRel`, `ShippedFinalOnlyLiveClaimHolds`, and
     `InnerAggrKeyBound`), avoiding any vacuous equality between pinned and unpinned keys. For
     callers supplying abstract intermediate verifiers alongside `ShippedHopsBindPins`,
     `multiHop_relativized_extract_shipped_of_sim` targets
     `CompiledIxVMOuterExtract.MultiHopExtractedFails` directly.
   * `midHop_strong_of_outerHopWireBridge` ties `WireBridge.OuterHopWireBridge`'s
     `verifyBytesPinned_{seg,segBalanced,tiling2,tiling2Balanced}_of_outerRoot_multi` (and
     `verifyBytesPinned_of_outerRecursionEntry_multi`) to `midHopNodeVerifier`, keeping both
     `WireBridge.rootCanonicalScheduleOk` and `MidHopQuotientDomainOk`
     (`logDeg + Nat.log2 qd ≤ 32 - k.params.logBlowup`, i.e., `≤ 28` at `lb = 4`) explicit.
   * `MultiHopRelativized` decomposes `Relativized` into `finalStays`, `midStays`, and `innerRel`,
     leaving the single remaining ROM heuristic (modeling in-circuit BLAKE3 evaluations as oracle
     gates logged in `calls` and checked against `G`) completely explicit.

All declarations list their type and hypothesis binders explicitly (no section `variable`s).
-/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace Refine.EndToEnd.MultiHopRelExtract

open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.Stark
open Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.ByteLink
  Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed Cryptix.CertiFRI.P3.GoldilocksExt3
  Cryptix.CertiFRI.P3.TranscriptSim Cryptix.CertiFRI.P3.TightBound
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractBase (ExtractedFieldPlainBaseValidBytes)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedExtractSim (LogInvalidAccepted LogInvalidAcceptedWith)
open Cryptix.CertiFRI.P3.Wire
  (Key ZkKey decodeKey encodeKey decodeZkKey encodeZkKey encodeKey_of_decodeKey
   decodeKey_encodeKey PinnedBatch decodeBatchPinned)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.OuterCompact
  (OuterHopPin compressWrapStatementArgs HopChainValid chainHopStatementsChecked
   tiling2ExpectedArgs)
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes)
open Ix.Cert.MultiStark.MultiAritySim
open Ix.Cert.MultiStarkRefinement (packDigest8V05 addressV05_blake3Pure_size)
open Ix.Cert.ProgramBridge (Tiling2RootSpec)
open Ix.Cert.IxVMBridge (Digest8 batchClaimsFp)
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion hiding Relativized
open Ix.Cert.Aggr.RecursionPinned
  Ix.Cert.Aggr.RecursionIx Ix.Cert.Aggr.RecursionDeployed Ix.Cert.Aggr.RecursionConsumer
  Ix.Cert.Aggr.RecursionPcdIx Ix.Cert.Aggr.RecursionPcdDepth
  Ix.Cert.Aggr.RecursionPinnedTight Ix.Cert.Aggr.MultiStarkAggrPcd
open Ix.Cert.Aggr.RelativizedRom
  (BadLog badLog_of_gate SimKnowledgeSoundLoad RelativizedValid OracleConsistent Relativized
   ValidTreeOracleConsistent ValidTreeCallsLogged resolveTree outcome_resolveWith
   prob_resolveWith_fst prob_unlogged_digest_le)
open Ix.Cert.Aggr.PrefixSim
  (StagedHist stagedSetup stagedKeygenStep prefixSimBound
   transcriptFree_stagedKeygenStep queryBound_stagedKeygenStep)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Refine.Lenient (verifyMultiStarkProofPureF)
open Refine.Outer (CompressWrapStatementSecondPreimage)
open Refine.EndToEnd.CompiledIxVMOuterE2E (ThreeStageOuterSpec)
open Refine.EndToEnd.CompressWrapMultiHopE2E
  (outerHopPinClaimsBytes compressWrapStmtDigest
   OuterTiling2CompressWrapMirrorLenientHolds
   chainHopStatementsChecked_ofFn_eq tiling2ExpectedArgs_ofFn_eq)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (CompiledIxVMLeafValidFullVSet CompiledIxVMVSetFullConsumerFails
   not_compiledIxVMVSetFullConsumerFails_of_valid)
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops)
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E
  (ShippedNarrowHop ShippedPinnedHop)
open Refine.EndToEnd.CompiledIxVMOuterExtract
  (MultiHopExtractNode multiHopFinalOnlyRomVerifier multiHopExtractRecSystem
   FinalHopStepWitnessed MidHopStepWitnessed InnerAggrKeyBound ShippedHopsBindPins
   MultiHopExtractLeaf MultiHopExtractLeafValidFullVSet MultiHopWitnessedRel
   projectMultiHopInnerCh nodeAt_projectMultiHopInnerCh_lift
   ShippedFinalOnlyLiveClaimHolds MultiHopExtractSecondPreimage
   MultiHopExtractedChainValid MultiHopExtractedFails
   not_multiHopExtractedFails_of_valid compressWrapNodeWitnesses_knownTarget
   aggrWitnessedRelFor_active_of_isAggrNode outer_div_bits_chain
   ShippedFinalHopExtractPackage shippedNarrowHop_toExtractPackage)
open Refine.EndToEnd.AcceptedSoundFixed
  (claimArgsOf FixedInnerWitnessed FixedExecChildren fixedWeakSelector
   acceptedSound_fixed_weak acceptedSound_aggrWitnessedRelFor_fixed_weak)

universe u

/-! ## Section 1: Unified Multi-Hop Verifier, Routing, `MultiHopRelativized`, & `RecSystem` -/

/-- Exact 4-hop ladder decomposition matching `compactFourHops = 4`. -/
theorem compactFourHops_eq : compactFourHops = 3 + 1 := rfl

/-- Embed a byte-level child of the terminal hop `.finalHop` into `MultiHopExtractNode m`:
directly `.inner c` when `m = 0`, or `.midHop (Fin.last m') c` when `m = m' + 1`. -/
def finalChildNode : (m : ℕ) → ByteNode → MultiHopExtractNode m
  | 0, c => .inner c
  | m' + 1, c => .midHop (Fin.last m') c

/-- Embed a byte-level child of intermediate hop `i : Fin m` into `MultiHopExtractNode m`:
`.inner c` when `i.val = 0`, or `.midHop ⟨j, _⟩ c` when `i.val = j + 1`. -/
def midChildNode {m : ℕ} (i : Fin m) (c : ByteNode) : MultiHopExtractNode m :=
  match i.val, i.isLt with
  | 0, _ => .inner c
  | j + 1, hlt => .midHop ⟨j, by omega⟩ c

/-- **Unified `(m + 1)`-hop `RomVerifier` on `MultiHopExtractNode m`:** dispatches `.finalHop` to
the terminal compact-single verifier `specFinal.verifyO`, `.midHop i` to the intermediate hop's
verifier `vMid i`, and `.inner` to the inner two-key aggregation verifier `vInner`. -/
def multiHopUnifiedRomVerifier (m : ℕ) {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) :
    RomVerifier ByteAns (MultiHopExtractNode m) where
  verdict G
    | .finalHop ko cp => VFinal G (specFinal.attemptO ko cp)
    | .midHop i bn => (vMid i).verdict G bn
    | .inner bn => vInner.verdict G bn
  verifyM
    | .finalHop ko cp => specFinal.verifyO (specFinal.attemptO ko cp)
    | .midHop i bn => (vMid i).verifyM bn
    | .inner bn => vInner.verifyM bn
  queries :=
    max specFinal.queryBoundVerifyO
      (max (Finset.univ.sup fun i : Fin m => (vMid i).queries) vInner.queries)
  run_eq n G := by
    cases n with
    | finalHop ko cp => exact hvFinal.run_eq (specFinal.attemptO ko cp) G
    | midHop i bn => exact (vMid i).run_eq bn G
    | inner bn => exact vInner.run_eq bn G
  queryBound n := by
    cases n with
    | finalHop ko cp =>
      exact (hvFinal.queryBound (specFinal.attemptO ko cp)).mono (le_max_left _ _)
    | midHop i bn =>
      exact ((vMid i).queryBound bn).mono
        ((Finset.le_sup (f := fun j : Fin m => (vMid j).queries) (Finset.mem_univ i)).trans
          ((le_max_left _ _).trans (le_max_right _ _)))
    | inner bn =>
      exact (vInner.queryBound bn).mono ((le_max_right _ _).trans (le_max_right _ _))

/-- Exact definitional identity: running `experiment` on `multiHopUnifiedRomVerifier` with a
`.finalHop` root executes ONLY the terminal outer STARK verifier `specFinal.verifyO` (identical to
`byteExperiment`, with zero intermediate or inner verifier calls). -/
theorem experiment_multiHopUnified_eq_byteExperiment (m : ℕ) {AttO A : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode)
    (adv : ByteArray → OracleComp ByteAns A)
    (output : A → ByteArray × ByteArray) :
    experiment (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner)
      (afterSetup specFinal.setupO (fun ko => adv (specFinal.vkBytesO ko)))
      (fun p => .finalHop p.1 (output p.2)) =
    byteExperiment specFinal.verifyO
      (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
      (fun p => specFinal.attemptO p.1 (output p.2)) :=
  rfl

/-- Unified child map on `MultiHopExtractNode m`: `.finalHop` maps via `finalChildNode m`,
`.midHop i` maps via `midChildNode i`, and `.inner` maps via `.inner`. No `.finalHop` node is ever
emitted as a child. -/
def multiHopUnifiedChildren {m : ℕ}
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (chInner : Log ByteAns → ByteNode → List ByteNode)
    (l : Log ByteAns) : MultiHopExtractNode m → List (MultiHopExtractNode m)
  | .finalHop ko cp => (chFinal l ko cp).map (finalChildNode m)
  | .midHop i bn => (chMid i l bn).map (midChildNode i)
  | .inner bn => (chInner l bn).map MultiHopExtractNode.inner

/-- Unified oracle-gate call table map aligned with `multiHopUnifiedChildren`. -/
def multiHopUnifiedCalls {m : ℕ}
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (l : Log ByteAns) : MultiHopExtractNode m → MultiHopExtractNode m → Log ByteAns
  | .finalHop ko cp, .midHop i c => if i.val + 1 = m then callsFinal l ko cp c else []
  | .finalHop ko cp, .inner c => if m = 0 then callsFinal l ko cp c else []
  | .midHop i bn, .midHop j c => if i.val = j.val + 1 then callsMid i l bn c else []
  | .midHop i bn, .inner c => if i.val = 0 then callsMid i l bn c else []
  | .inner bn, .inner c => callsInner l bn c
  | _, _ => []

/-- Unified `(m + 1)`-hop `RecSystem` combining the terminal hop, `m` intermediate hops, and the
inner recursive system `RInner`. -/
def multiHopUnifiedRecSystem {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    RecSystem ByteAns (MultiHopExtractNode m) where
  verifier := multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier
  Good l
    | .finalHop ko cp => specFinal.OuterStmt ko cp
    | .midHop i bn => goodMid i l bn
    | .inner bn => RInner.Good l bn
  children := multiHopUnifiedChildren chFinal chMid RInner.children
  calls := multiHopUnifiedCalls callsFinal callsMid RInner.calls

/-- Verifier computation invoked on a child of the terminal hop `.finalHop`. -/
def finalChildVerifyM : (m : ℕ) → (Fin m → RomVerifier ByteAns ByteNode) →
    RomVerifier ByteAns ByteNode → ByteNode → OracleComp ByteAns Bool
  | 0, _, vInner, c => vInner.verifyM c
  | m' + 1, vMid, _, c => (vMid (Fin.last m')).verifyM c

/-- Verifier computation invoked on a child of intermediate hop `i : Fin m`. -/
def midChildVerifyM {m : ℕ} (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) (i : Fin m) (c : ByteNode) : OracleComp ByteAns Bool :=
  match i.val, i.isLt with
  | 0, _ => vInner.verifyM c
  | j + 1, hlt => (vMid ⟨j, by omega⟩).verifyM c

private theorem unified_verifyM_finalChildNode {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) (c : ByteNode) :
    (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner).verifyM (finalChildNode m c) =
      finalChildVerifyM m vMid vInner c := by
  cases m <;> rfl

private theorem unified_verifyM_midChildNode {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode) (i : Fin m) (c : ByteNode) :
    (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner).verifyM (midChildNode i c) =
      midChildVerifyM vMid vInner i c := by
  rcases i with ⟨iv, hlt⟩
  cases iv <;> rfl

private theorem unified_calls_finalChildNode {m : ℕ}
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (l : Log ByteAns) (ko : Digest) (cp : ByteArray × ByteArray) (c : ByteNode) :
    multiHopUnifiedCalls callsFinal callsMid callsInner l (.finalHop ko cp) (finalChildNode m c) =
      callsFinal l ko cp c := by
  cases m <;> simp [multiHopUnifiedCalls, finalChildNode]

private theorem unified_calls_midChildNode {m : ℕ}
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (l : Log ByteAns) (i : Fin m) (bn c : ByteNode) :
    multiHopUnifiedCalls callsFinal callsMid callsInner l (.midHop i bn) (midChildNode i c) =
      callsMid i l bn c := by
  rcases i with ⟨iv, hlt⟩
  cases iv <;> simp [multiHopUnifiedCalls, midChildNode]

/-- **Per-layer relativized child-verification soundness (`MultiHopRelativized`):**
splits `Relativized` on `multiHopUnifiedRecSystem` into explicit terminal-hop (`finalStays`),
intermediate-hop (`midStays`), and inner two-key (`innerRel`) obligations. -/
structure MultiHopRelativized {m : ℕ} {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    (VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns) : Prop where
  /-- An accepted, statement-valid terminal hop verifies every child whose call table is logged,
  without making fresh oracle queries from `l`. -/
  finalStays : ∀ l ko cp,
    (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      VFinal G (specFinal.attemptO ko cp) = true) →
    specFinal.OuterStmt ko cp →
    ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
      Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l
  /-- An accepted, witness-valid intermediate hop `i` verifies every child whose call table is
  logged, without making fresh oracle queries from `l`. -/
  midStays : ∀ (i : Fin m) l bn,
    Accepts (vMid i) l bn → goodMid i l bn →
    ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
      Outcome (midChildVerifyM vMid RInner.verifier i c) l true l
  /-- The inner recursive system is relativized-sound. -/
  innerRel : Relativized RInner

/-- Assemble `Relativized` on `multiHopUnifiedRecSystem` from `MultiHopRelativized`. -/
theorem MultiHopRelativized.toRelativized {m : ℕ} {AttO : Type}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (h : MultiHopRelativized specFinal VFinal vMid goodMid RInner chFinal chMid callsFinal callsMid) :
    Relativized
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid) := by
  refine ⟨fun l n hAcc hG c hc hlog => ?_⟩
  cases n with
  | finalHop ko cp =>
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    simp only [multiHopUnifiedRecSystem, unified_verifyM_finalChildNode]
    simp only [multiHopUnifiedRecSystem, unified_calls_finalChildNode] at hlog
    exact h.finalStays l ko cp hAcc hG c' hc' hlog
  | midHop i bn =>
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    simp only [multiHopUnifiedRecSystem, unified_verifyM_midChildNode]
    simp only [multiHopUnifiedRecSystem, unified_calls_midChildNode] at hlog
    exact h.midStays i l bn hAcc hG c' hc' hlog
  | inner bn =>
    obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hc
    exact h.innerRel.stays l bn hAcc hG c' hc' hlog

/-- Generalized `(m + 1)`-hop witness relation parameterized by an arbitrary inner witness relation
`WitnessedInner`. Definitionally equal to `CompiledIxVMOuterExtract.MultiHopWitnessedRel` when
`WitnessedInner = AggrWitnessedRelFor preparedA argsOf execChildren kA kV`. -/
def MultiHopWitnessedRelOf {m : ℕ} (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (WitnessedInner : ByteNode → List ByteNode → Prop) :
    MultiHopExtractNode m → List (MultiHopExtractNode m) → Prop
  | .finalHop _ cp, cs =>
      match m, cs with
      | 0, cs => ∃ rootInner : ByteNode, cs = [.inner rootInner] ∧ FinalHopStepWitnessed hLast cp rootInner
      | m' + 1, cs => ∃ bn : ByteNode, cs = [.midHop (Fin.last m') bn] ∧ FinalHopStepWitnessed hLast cp bn
  | .midHop idx bn, cs =>
      match idx.val, idx.isLt with
      | 0, _ => ∃ rootInner : ByteNode, cs = [.inner rootInner] ∧ MidHopStepWitnessed (pins idx) bn rootInner
      | j + 1, hlt => ∃ childBn : ByteNode, cs = [.midHop ⟨j, by omega⟩ childBn] ∧ MidHopStepWitnessed (pins idx) bn childBn
  | .inner bn, cs =>
      ∃ cs' : List ByteNode, cs = cs'.map MultiHopExtractNode.inner ∧ WitnessedInner bn cs'

/-- Exact equivalence between `MultiHopWitnessedRelOf` instantiated with `AggrWitnessedRelFor` and
`CompiledIxVMOuterExtract.MultiHopWitnessedRel`. -/
theorem multiHopWitnessedRelOf_aggr_iff {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (n : MultiHopExtractNode m) (cs : List (MultiHopExtractNode m)) :
    MultiHopWitnessedRelOf hLast pins
        (AggrWitnessedRelFor preparedA argsOf execChildren kA kV) n cs ↔
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n cs := by
  cases n with
  | finalHop ko cp => cases m <;> rfl
  | midHop idx bn =>
    rcases idx with ⟨iv, hlt⟩
    cases iv <;> rfl
  | inner bn => rfl

/-- Lift a leaf-holds predicate from inner `ByteNode`s to `MultiHopExtractNode m`. -/
def MultiHopLiftHolds (m : ℕ) (HoldsInner : ByteNode → Prop) : MultiHopExtractNode m → Prop
  | .finalHop _ _ => True
  | .midHop _ _ => True
  | .inner bn => HoldsInner bn

/-- Assemble `AcceptedSound` on `multiHopUnifiedRecSystem` from terminal-hop witnessing,
intermediate-hop witnessing, and inner `AcceptedSound`. -/
theorem multiHop_acceptedSound_of_layers {m : ℕ} {AttO : Type}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin} {kA kV : Key}
    {HoldsInner : ByteNode → Prop} {WitnessedInner : ByteNode → List ByteNode → Prop}
    (hFinalWit : ∀ l ko cp,
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn)
    (hMidWit : ∀ (i : Fin m) l bn,
      Accepts (vMid i) l bn → goodMid i l bn →
      ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn)
    (hInnerAcc : AcceptedSound RInner (IsVmNode kA kV) HoldsInner WitnessedInner) :
    AcceptedSound
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid)
      (MultiHopExtractLeaf m kA kV)
      (MultiHopLiftHolds m HoldsInner)
      (MultiHopWitnessedRelOf hLast pins WitnessedInner) := by
  refine ⟨fun l n hAcc hG hL => ?_, fun l n hAcc hG hnL => ?_⟩
  · cases n with
    | finalHop _ _ => exact False.elim hL
    | midHop _ _ => exact False.elim hL
    | inner bn => exact hInnerAcc.leaf l bn hAcc hG hL
  · cases n with
    | finalHop ko cp =>
      obtain ⟨childBn, hch, hw⟩ := hFinalWit l ko cp hAcc hG
      cases m with
      | zero => exact ⟨childBn, by simp [multiHopUnifiedRecSystem, multiHopUnifiedChildren, hch, finalChildNode], hw⟩
      | succ m' => exact ⟨childBn, by simp [multiHopUnifiedRecSystem, multiHopUnifiedChildren, hch, finalChildNode], hw⟩
    | midHop idx bn =>
      obtain ⟨childBn, hch, hw⟩ := hMidWit idx l bn hAcc hG
      rcases idx with ⟨iv, hlt⟩
      cases iv with
      | zero => exact ⟨childBn, by simp [multiHopUnifiedRecSystem, multiHopUnifiedChildren, hch, midChildNode], hw⟩
      | succ j => exact ⟨childBn, by simp [multiHopUnifiedRecSystem, multiHopUnifiedChildren, hch, midChildNode], hw⟩
    | inner bn =>
      exact ⟨RInner.children l bn, rfl, hInnerAcc.inner l bn hAcc hG hnL⟩

/-! ## Section 2: Generic Three-Layer `BadLog` Decomposition & Relativized Induction -/

private theorem no_finalHop_child {m : ℕ}
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (chInner : Log ByteAns → ByteNode → List ByteNode)
    {l : Log ByteAns} {u c : MultiHopExtractNode m}
    (hc : c ∈ multiHopUnifiedChildren chFinal chMid chInner l u)
    (ko : Digest) (cp : ByteArray × ByteArray) : c ≠ .finalHop ko cp := by
  cases u with
  | finalHop _ _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    cases m <;> simp [finalChildNode]
  | midHop i _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    rcases i with ⟨iv, hlt⟩
    cases iv <;> simp [midChildNode]
  | inner _ =>
    obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
    simp

/-- **Deterministic depth-independent induction with single-node root soundness:**
if the terminal root `.finalHop ko cp` verifies from `l` without fresh queries and satisfies
`specFinal.OuterStmt ko cp`, none of the `m` intermediate hops has a `BadLog` in `l`, the inner
system has no `BadLog` in `l`, `MultiHopRelativized` holds, and `ValidTreeCallsLogged` holds up to
depth `D`, then every reachable node at depth `≤ D` satisfies `RelativizedValid`. No `BadLog`
hypothesis is required on `.finalHop`. -/
theorem all_relativizedValid_of_not_layerBad {m : ℕ} {AttO : Type}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hRel : MultiHopRelativized specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid)
    {l : Log ByteAns} {ko : Digest} {cp : ByteArray × ByteArray} {D : ℕ}
    (hroot : Outcome (specFinal.verifyO (specFinal.attemptO ko cp)) l true l)
    (hgoodRoot : specFinal.OuterStmt ko cp)
    (hnbMid : ∀ i : Fin m, ¬ BadLog (vMid i) (goodMid i) l)
    (hnbInner : ¬ BadLog RInner.verifier RInner.Good l)
    (hlog : ValidTreeCallsLogged
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid)
      l (.finalHop ko cp) D) :
    let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid
    ∀ (p : List ℕ) (n : MultiHopExtractNode m), p.length ≤ D →
      nodeAt R.children l (.finalHop ko cp) p = some n → RelativizedValid R l n := by
  intro R
  have hRelU := hRel.toRelativized hvFinal
  suffices ∀ (k : ℕ) (p : List ℕ) (n : MultiHopExtractNode m), k ≤ D → p.length = k →
      nodeAt R.children l (.finalHop ko cp) p = some n → RelativizedValid R l n from
    fun p n hp hn => this p.length p n hp rfl hn
  intro k
  induction k with
  | zero =>
    intro p n _ hp hn
    obtain rfl : p = [] := List.eq_nil_of_length_eq_zero hp
    simp only [nodeAt, Option.some.injEq] at hn
    subst hn
    exact ⟨hroot, hgoodRoot⟩
  | succ k ih =>
    intro p n hkD hp hn
    have hne : p ≠ [] := by rintro rfl; simp at hp
    obtain ⟨q, j, rfl⟩ := exists_snoc_of_ne_nil hne
    obtain ⟨u, hu, hmem⟩ := nodeAt_snoc hn
    have hqlen : q.length = k := by simp at hp; omega
    have hvu : RelativizedValid R l u := ih q u (by omega) hqlen hu
    have hcalls : CallsLogged (R.calls l u n) l := hlog q u (by omega) hu hvu n hmem
    have hstay : Outcome (R.verifier.verifyM n) l true l :=
      hRelU.stays l u (accepts_of_outcome hvu.1) hvu.2 n hmem hcalls
    refine ⟨hstay, ?_⟩
    cases n with
    | finalHop ko' cp' =>
      exact False.elim (no_finalHop_child chFinal chMid RInner.children hmem ko' cp' rfl)
    | midHop i bn =>
      by_contra hng
      exact hnbMid i ⟨bn, hstay, hng⟩
    | inner bn =>
      by_contra hng
      exact hnbInner ⟨bn, hstay, hng⟩

/-- **Generic three-layer relativized-ROM extraction engine (zero `ChildKnowledgeAfter`):**
given an arbitrary setup `setup`, adversary `adv`, terminal output `output`, single-node terminal
error `finalErr`, per-hop simultaneous `BadLog` bounds `midErr : Fin m → ℝ`, and inner simultaneous
`BadLog` bound `innerErr`, proves both:
1. the oracle-consistent bound in `resolveTree` (`finalErr + ∑ i, midErr i + innerErr + 1 / 2 ^ 256`),
2. the logged-call bound directly in `experiment` (`finalErr + ∑ i, midErr i + innerErr`),
with the fixed, named extractor `(RelativizedValid R, pruneLeaves Leaf R.children)`. -/
theorem multiHop_relativized_extract_of_bounds {m : ℕ} {AttO K A : Type}
    {setup : OracleComp ByteAns K}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    {RInner : RecSystem ByteAns ByteNode}
    {chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode}
    {chMid : Fin m → Log ByteAns → ByteNode → List ByteNode}
    {callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns}
    {callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {Leaf Holds : MultiHopExtractNode m → Prop}
    {Witnessed : MultiHopExtractNode m → List (MultiHopExtractNode m) → Prop}
    (hRel : MultiHopRelativized specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid)
    (hAcc : AcceptedSound
      (multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid)
      Leaf Holds Witnessed)
    (TreeFails : (Log ByteAns → MultiHopExtractNode m → Prop) →
      (Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)) →
      MultiHopExtractNode m → ℕ → Log ByteAns → Prop)
    (D : ℕ)
    (hNotFails :
      let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
        chFinal chMid callsFinal callsMid
      let ch := pruneLeaves Leaf R.children
      ∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode m),
        (∀ p n, p.length ≤ D → nodeAt ch l n₀ p = some n → RelativizedValid R l n) →
        (∀ l' n, RelativizedValid R l' n → Leaf n → Holds n) →
        (∀ l' n, RelativizedValid R l' n → ¬ Leaf n → Witnessed n (ch l' n)) →
        (∀ l' n, Leaf n → ch l' n = []) →
        ¬ TreeFails (RelativizedValid R) ch n₀ D l)
    (koOf : K → Digest) (adv : K → OracleComp ByteAns A) (output : A → ByteArray × ByteArray)
    (OuterAcc : (K × A) × Bool → Log ByteAns → Prop)
    {finalErr innerErr : ℝ} {midErr : Fin m → ℝ}
    (hAccTrue : ∀ r l,
      Outcome (experiment
        (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
        (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p.2))) [] r l →
      OuterAcc r l → r.2 = true)
    (hFinalErr :
      prob (fun r l => OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1.2))
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p.2))) [] ≤ finalErr)
    (hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l)
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p.2))) [] ≤ midErr i)
    (hInnerErr :
      prob (fun _ l => BadLog RInner.verifier RInner.Good l)
        (experiment
          (multiHopUnifiedRomVerifier m specFinal hvFinal vMid RInner.verifier)
          (afterSetup setup adv) (fun p => .finalHop (koOf p.1) (output p.2))) [] ≤ innerErr) :
    let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid
    let root : K × A → MultiHopExtractNode m := fun p => .finalHop (koOf p.1) (output p.2)
    let ch := pruneLeaves Leaf R.children
    let E₀ := experiment R.verifier (afterSetup setup adv) root
    prob (fun rl l' =>
        OuterAcc rl.1 rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) D G) ∧
        TreeFails (RelativizedValid R) ch (root rl.1.1) D rl.2)
      (resolveTree R D (fun r => root r.1) E₀) [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr + 1 / (2 : ℝ) ^ 256 ∧
    prob (fun r l =>
        OuterAcc r l ∧ ValidTreeCallsLogged R l (root r.1) D ∧
        TreeFails (RelativizedValid R) ch (root r.1) D l) E₀ [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr := by
  intro R root ch E₀
  have hDet : ∀ (r : (K × A) × Bool) (l : Log ByteAns),
      Outcome E₀ [] r l → OuterAcc r l → ValidTreeCallsLogged R l (root r.1) D →
      TreeFails (RelativizedValid R) ch (root r.1) D l →
      (OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1.2)) ∨
        (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
        BadLog RInner.verifier RInner.Good l := by
    intro r l hout hOA hlog hF
    by_cases hG : specFinal.OuterStmt (koOf r.1.1) (output r.1.2)
    · by_cases hM : ∃ i : Fin m, BadLog (vMid i) (goodMid i) l
      · exact Or.inr (Or.inl hM)
      · by_cases hI : BadLog RInner.verifier RInner.Good l
        · exact Or.inr (Or.inr hI)
        · have hTrue := hAccTrue r l hout hOA
          have hStay : Outcome (specFinal.verifyO (specFinal.attemptO (koOf r.1.1) (output r.1.2)))
              l true l := root_stays_after hout hTrue
          have hall := all_relativizedValid_of_not_layerBad hRel hStay hG
            (fun i hi => hM ⟨i, hi⟩) hI hlog
          exact False.elim (hNotFails l (root r.1)
            (fun p n hp hm => hall p n hp (nodeAt_pruneLeaves hm))
            (fun l' n hv hL => hAcc.leaf l' n (accepts_of_outcome hv.1) hv.2 hL)
            (fun l' n hv hL => by
              rw [pruneLeaves_of_not_leaf hL]
              exact hAcc.inner l' n (accepts_of_outcome hv.1) hv.2 hL)
            (fun _ _ hL => pruneLeaves_of_leaf hL) hF)
    · exact Or.inl ⟨hOA, hG⟩
  let Bad := fun (r : (K × A) × Bool) (l : Log ByteAns) =>
    (OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1.2)) ∨
      (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
      BadLog RInner.verifier RInner.Good l
  have hBad : prob Bad E₀ [] ≤ finalErr + ∑ i : Fin m, midErr i + innerErr := by
    have h1 := prob_or_le
      (fun r l => OuterAcc r l ∧ ¬ specFinal.OuterStmt (koOf r.1.1) (output r.1.2))
      (fun _ l => (∃ i : Fin m, BadLog (vMid i) (goodMid i) l) ∨
        BadLog RInner.verifier RInner.Good l) E₀ []
    have h2 := prob_or_le
      (fun (_ : (K × A) × Bool) l => ∃ i : Fin m, BadLog (vMid i) (goodMid i) l)
      (fun _ l => BadLog RInner.verifier RInner.Good l) E₀ []
    have hM := prob_exists_key_le
      (fun i (_ : (K × A) × Bool) l => BadLog (vMid i) (goodMid i) l) E₀ [] hMidErr
    have hsum : prob Bad E₀ [] ≤ finalErr + ((∑ i : Fin m, midErr i) + innerErr) :=
      h1.trans (add_le_add hFinalErr (h2.trans (add_le_add hM hInnerErr)))
    linarith
  refine ⟨?_, ?_⟩
  · refine (prob_le_add_of_outcome
      (E₁ := fun rl _ => Bad rl.1 rl.2)
      (E₂ := fun rl l' =>
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) D G) ∧
        ¬ ValidTreeCallsLogged R rl.2 (root rl.1.1) D)
      fun ⟨r, l⟩ l' hout ⟨hOA, hcon, hF⟩ => ?_).trans ?_
    · rw [resolveTree, prob_resolveWith_fst (E := Bad)]
      exact add_le_add hBad (prob_unlogged_digest_le E₀ R (fun r => root r.1) D)
    · obtain ⟨hr, -⟩ := outcome_resolveWith hout
      by_cases hlog : ValidTreeCallsLogged R l (root r.1) D
      · exact Or.inl (hDet r l hr hOA hlog hF)
      · exact Or.inr ⟨hcon, hlog⟩
  · exact (prob_mono_of_outcome fun r l hr ⟨hOA, hlog, hF⟩ => hDet r l hr hOA hlog hF).trans hBad

/-- **Direct compatibility with `ShippedHopsBindPins` and
`CompiledIxVMOuterExtract.MultiHopExtractedFails`:** for any abstract intermediate verifiers
`vMid` and `goodMid` with simultaneous `BadLog` bounds `midErr`, wires
`CompiledIxVMOuterExtract.not_multiHopExtractedFails_of_valid` directly into
`multiHop_relativized_extract_of_bounds` (no `stage1Pinning` equality is imposed between `vMid`
and `hops`). -/
theorem multiHop_relativized_extract_shipped_of_sim
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} {AttO A : Type} {progA : Aiur.Modules.Program Fp}
    (hops : Fin (m + 1) → ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    {kA kV : Key} {idxV : Nat}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (goodMid : Fin m → Log ByteAns → ByteNode → Prop)
    (RInner : RecSystem ByteAns ByteNode)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {HoldsInner : ByteNode → Prop}
    (hLeafSound : ∀ bn, IsVmNode kA kV bn → HoldsInner bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (hRel : MultiHopRelativized specFinal VFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid)
    (hFinalWit : ∀ l ko cp,
      (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
        VFinal G (specFinal.attemptO ko cp) = true) →
      specFinal.OuterStmt ko cp →
      ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧
        FinalHopStepWitnessed (hops (Fin.last m)) cp childBn)
    (hMidWit : ∀ (i : Fin m) l bn,
      Accepts (vMid i) l bn → goodMid i l bn →
      ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn)
    (hInnerAcc : AcceptedSound RInner (IsVmNode kA kV) HoldsInner
      (AggrWitnessedRelFor preparedA argsOf execChildren kA kV))
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (adv : ByteArray → OracleComp ByteAns A) (output : A → ByteArray × ByteArray)
    (vkDig cb : Fin (m + 1) → ByteArray)
    (R_final : Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base) (d : ℕ)
    {finalErr innerErr : ℝ} {midErr : Fin m → ℝ}
    (hAccTrue : ∀ r l,
      Outcome (byteExperiment specFinal.verifyO
        (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
        (fun p => specFinal.attemptO p.1 (output p.2))) [] r l →
      specFinal.OuterAccepts r.1.1 (output r.1.2) l → r.2 = true)
    (hFinalErr :
      prob (fun r l => specFinal.OuterAccepts r.1.1 (output r.1.2) l ∧
          ¬ specFinal.OuterStmt r.1.1 (output r.1.2))
        (byteExperiment specFinal.verifyO
          (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specFinal.attemptO p.1 (output p.2))) [] ≤ finalErr)
    (hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l)
        (byteExperiment specFinal.verifyO
          (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specFinal.attemptO p.1 (output p.2))) [] ≤ midErr i)
    (hInnerErr :
      prob (fun _ l => BadLog RInner.verifier RInner.Good l)
        (byteExperiment specFinal.verifyO
          (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
          (fun p => specFinal.attemptO p.1 (output p.2))) [] ≤ innerErr) :
    let R := multiHopUnifiedRecSystem specFinal hvFinal vMid goodMid RInner
      chFinal chMid callsFinal callsMid
    let root : Digest × A → MultiHopExtractNode m := fun p => .finalHop p.1 (output p.2)
    let ch := pruneLeaves (MultiHopExtractLeaf m kA kV) R.children
    let E₀ := byteExperiment specFinal.verifyO
      (specFinal.setupO.bind fun ko => (adv (specFinal.vkBytesO ko)).bind fun a => .pure (ko, a))
      (fun p => specFinal.attemptO p.1 (output p.2))
    prob (fun rl l' =>
        specFinal.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) ((m + 1) + d) G) ∧
        MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
          vkDig cb R_final InnerFails (RelativizedValid R) ch (root rl.1.1) d rl.2)
      (resolveTree R ((m + 1) + d) (fun r => root r.1) E₀) [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr + 1 / (2 : ℝ) ^ 256 ∧
    prob (fun r l =>
        specFinal.OuterAccepts r.1.1 (output r.1.2) l ∧
        ValidTreeCallsLogged R l (root r.1) ((m + 1) + d) ∧
        MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV
          vkDig cb R_final InnerFails (RelativizedValid R) ch (root r.1) d l) E₀ [] ≤
      finalErr + ∑ i : Fin m, midErr i + innerErr := by
  refine multiHop_relativized_extract_of_bounds hvFinal hRel
    (multiHop_acceptedSound_of_layers hvFinal hFinalWit hMidWit hInnerAcc)
    (fun Valid' ch' n₀ _ l => MultiHopExtractedFails hops pins preparedA argsOf execChildren
      kA kV vkDig cb R_final InnerFails Valid' ch' n₀ d l)
    ((m + 1) + d) ?_ id (fun ko => adv (specFinal.vkBytesO ko)) output
    (fun r l => specFinal.OuterAccepts r.1.1 (output r.1.2) l)
    hAccTrue hFinalErr hMidErr hInnerErr
  intro _ _ l n₀ hall hleaf hwit hprune
  cases n₀ with
  | finalHop ko cp =>
    refine not_multiHopExtractedFails_of_valid hΩ hAggrKey hHopsPins hImp hall ?_ ?_ hprune
    · intro l' n hv hL
      cases n with
      | finalHop _ _ => exact False.elim hL
      | midHop _ _ => exact False.elim hL
      | inner bn => exact hLeafSound bn hL (hleaf l' (.inner bn) hv hL)
    · intro l' n hv hnL
      exact (multiHopWitnessedRelOf_aggr_iff _ _ _ _ _ _ _ _ _).mp (hwit l' n hv hnL)
  | midHop _ _ => exact id
  | inner _ => exact id

/-! ## Section 3: Strong Pinned Intermediate-Hop Verifier, `MultiAritySim`, & `PrefixSim` -/

/-- Oracle-free gate for a strong pinned intermediate hop of template `k₀` under profile `P`:
the node's key belongs to `k₀`'s commitment family and `P.verifyBytesPinnedOf` accepts the node
against some oracle (so it decodes and satisfies all statement/preamble checks). Unlike
`RecursionKeys.familyGate`, this omits `Pinned.batchPolicyOk`, covering both segmented (`seg`) and
1-shard `tiling2` intermediate hops uniformly. -/
noncomputable def midHopGate (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    (n : ByteNode) : Bool :=
  @decide ((∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
    (∃ G : DomainSep.KeyedInput → Digest,
      P.verifyBytesPinnedOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true))
    (Classical.propDecidable _)

theorem midHopGate_eq_true_iff {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode} :
    midHopGate P k₀ msgsOf n = true ↔
      (∃ d, n.1 = encodeKey (keyWith k₀ d)) ∧
      (∃ G : DomainSep.KeyedInput → Digest,
        P.verifyBytesPinnedOf G n.1 n.2.1 (msgsOf n.2.2) n.2.2 = true) := by
  unfold midHopGate
  exact ⟨@of_decide_eq_true _ (Classical.propDecidable _),
    @decide_eq_true _ (Classical.propDecidable _)⟩

/-- Every node passing `RecursionKeys.familyGate` passes `midHopGate`. -/
theorem midHopGate_of_familyGate {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {n : ByteNode} (h : familyGate P k₀ msgsOf n = true) :
    midHopGate P k₀ msgsOf n = true := by
  obtain ⟨hd, hG, -⟩ := familyGate_eq_true_iff.mp h
  exact midHopGate_eq_true_iff.mpr ⟨hd, hG⟩

/-- Strong pinned intermediate-hop `RomVerifier`: runs `verifyM` (computing `fixedCheckOf P k₀ sys T`)
and gates by `midHopGate P k₀ msgsOf`. -/
noncomputable def midHopNodeVerifier (P : Profile) (k₀ : Key) (msgsOf : ByteArray → ByteArray)
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM) :
    RomVerifier ByteAns ByteNode where
  verdict G n := fixedCheckOf P k₀ sys T G (familyAttempt k₀ n) && midHopGate P k₀ msgsOf n
  verifyM n := (verifyM (familyAttempt k₀ n)).bind fun b => .pure (b && midHopGate P k₀ msgsOf n)
  queries := N
  run_eq n G := by rw [run_bind, hv.run_eq]; rfl
  queryBound n := queryBound_bind_pure (hv.queryBound (familyAttempt k₀ n)) _

/-- Extracted-witness validity for a strong pinned intermediate hop at proximity parameter `θ`
(`Preset.balanced.theta = 77 / 256` or `Preset.ultraZk.theta = 37 / 128`). -/
def midHopGood (P : Profile) (k₀ : Key) (sys : System Goldilocks Digest)
    (T : FixedTrace Goldilocks) (θ : ℝ) (l : Log ByteAns) (n : ByteNode) : Prop :=
  ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds θ l (familyDigest k₀ n.1)
    (pinnedBatchOf n.2.2)

/-- Lift a logged accepting run of `midHopNodeVerifier` failing `midHopGood` into
`LogInvalidAccepted` at arbitrary proximity parameter `θ`. -/
theorem logInvalidAccepted_of_midHopNode {P : Profile} {k₀ : Key} {msgsOf : ByteArray → ByteArray}
    {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {θ : ℝ} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    (hdec : ∀ d, decodeKey (encodeKey (keyWith k₀ d)) = some (keyWith k₀ d))
    (hsys : ∀ d, (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    {l : Log ByteAns} {n : ByteNode}
    (hacc : Outcome ((midHopNodeVerifier P k₀ msgsOf hv).verifyM n) l true l)
    (hbad : ¬ midHopGood P k₀ sys T θ l n) :
    LogInvalidAccepted P k₀ verifyM
      (fun l d pb => ExtractedFieldPlainBaseValidBytes k₀ sys T P.bounds θ l d pb) l := by
  obtain ⟨b, l₁, hb, hpure⟩ := outcome_bind.mp hacc
  obtain ⟨hbt, hl⟩ := hpure
  subst hl
  obtain ⟨rfl, hgate⟩ := Bool.and_eq_true_iff.mp hbt.symm
  obtain ⟨⟨d, hd⟩, ⟨G', hG'⟩⟩ := midHopGate_eq_true_iff.mp hgate
  have hvk := familyDigest_spec ⟨d, hd⟩
  let G₀ : DomainSep.KeyedInput → Digest := Log.toFun l fun _ => default
  have hG₀ : ∀ x y, l.dlookup x = some y → G₀ x = y := fun _ _ hxy => Log.toFun_of_dlookup _ hxy
  refine ⟨familyDigest k₀ n.1, byteStmt msgsOf n, hb, ⟨G₀, hG₀, ?_⟩, hbad⟩
  have h := (hv.run_eq _ G₀).symm.trans (hb.run_eq hG₀)
  simp only [fixedCheckOf, familyAttempt, Bool.and_eq_true] at h
  show P.verifyBytesPinnedOf G₀ (encodeKey (keyWith k₀ (familyDigest k₀ n.1))) n.2.1
    (msgsOf n.2.2) n.2.2 = true
  rw [← hvk]
  exact verifyBytesPinnedOf_of_pinnedBatchCheckOf ((congrArg decodeKey hvk).trans (hdec _))
    (hsys _) hG' h.2

/-- **Checked pinned `lb = 4` multi-arity intermediate hop (`MidHopPinnedSpec`):**
covers both segmented first hops (`shards ≤ 2 ^ 16`, e.g., `outerSegProfile` / `segHopProfile`)
and 1-shard tiling2 intermediate hops (`shards = 1`, e.g., `outerTiling2Profile` /
`ShippedPinnedHop`) at `pre ∈ {.balanced, .ultraZk}`. -/
structure MidHopPinnedSpec where
  P : Profile
  pre : Preset
  hpre : pre = .balanced ∨ pre = .ultraZk
  hS : P.bounds.shards ≤ 2 ^ 16
  balance : Bool
  vkBytes : ByteArray
  key : Key
  sys : System Goldilocks Digest
  T : FixedTrace Goldilocks
  hdec : decodeKey vkBytes = some key
  hsys : key.toPinnedSystem = some sys
  hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true

namespace MidHopPinnedSpec

/-- Construct a `MidHopPinnedSpec` from any `ShippedPinnedHop` (`singlePinned` or
`mixedStrictPinned`). -/
def ofShippedPinned : ShippedPinnedHop → MidHopPinnedSpec
  | .singlePinned h =>
    { P := h.Pf, pre := h.pre, hpre := h.hpre, hS := h.hS1 ▸ (by decide : 1 ≤ 2 ^ 16)
      balance := h.balance, vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      hdec := h.hdec, hsys := h.hsys, hkc := h.hkc }
  | .mixedStrictPinned h =>
    { P := h.Pf, pre := h.pre, hpre := h.hpre, hS := h.hS1 ▸ (by decide : 1 ≤ 2 ^ 16)
      balance := h.balance, vkBytes := h.vkBytes, key := h.key, sys := h.sys, T := h.T
      hdec := h.hdec, hsys := h.hsys, hkc := h.hkc }

/-- Fixed-trace Merkle root query count of the intermediate hop. -/
noncomputable def setupQueries (h : MidHopPinnedSpec) : ℕ :=
  fixedRootQueries starkModel h.sys h.T

/-- Pinned-verifier query bound (`NT + pinnedBatchQueries`) of the intermediate hop. -/
noncomputable def verifyQueries (h : MidHopPinnedSpec) : ℕ :=
  nodeQueries h.P h.sys h.T

/-- Per-query `.v6Batch` transcript load of the intermediate hop. -/
def load (h : MidHopPinnedSpec) : DomainSep.KeyedInput → ℕ :=
  transcriptLoad .v6Batch (h.P.bounds.shards + 1)

theorem load_le (h : MidHopPinnedSpec) (x : DomainSep.KeyedInput) :
    h.load x ≤ h.P.bounds.shards + 1 :=
  transcriptLoad_le .v6Batch (h.P.bounds.shards + 1) x

end MidHopPinnedSpec

/-- Any `MidHopPinnedSpec` key has `stage1Pinning = true`, so its `vkBytes` can never coincide with
a transparent `ShippedNarrowHop` (whose `Key.toSystem = some _` forces `stage1Pinning = false`). -/
theorem stage1Pinning_disjoint_shippedNarrowHop_midHopPinnedSpec
    (hMid : MidHopPinnedSpec) (hNar : ShippedNarrowHop) (ht : hNar.isTransparent = true) :
    hMid.vkBytes ≠ hNar.vkBytes := by
  intro heq
  have hPinTrue : hMid.key.params.stage1Pinning = true := by
    have hs := hMid.hsys
    unfold Key.toPinnedSystem at hs
    cases hp : hMid.key.params.stage1Pinning with
    | true => rfl
    | false => simp [hp] at hs
  cases hNar with
  | singleTransparent h =>
    have hkeq : hMid.key = h.key := Option.some.inj (hMid.hdec.symm.trans (heq ▸ h.hdec))
    have hs := h.hsys
    unfold Key.toSystem at hs
    rw [← hkeq, hPinTrue] at hs
    simp at hs
  | mixedStrictTransparent h =>
    have hkeq : hMid.key = h.key := Option.some.inj (hMid.hdec.symm.trans (heq ▸ h.hdec))
    have hs := h.hsys
    unfold Key.toSystem at hs
    rw [← hkeq, hPinTrue] at hs
    simp at hs
  | singleZkPinnedVk _ => simp [ShippedNarrowHop.isTransparent] at ht
  | mixedStrictZkPinnedVk _ => simp [ShippedNarrowHop.isTransparent] at ht

private theorem keyWith_check_of_imported {P : Profile} {pre : Preset} {vkBytes : ByteArray}
    {k : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks} {balance : Bool}
    (hdec : decodeKey vkBytes = some k) (hsys : k.toPinnedSystem = some sys)
    (hkc : P.keyChecksPinnedImported pre vkBytes T balance true = true) :
    k.wireOk = true ∧ k.check = true ∧ fixedTraceOk sys T = true ∧
      k.preprocessedCommit = some #[FixedKeygen.fixedRoot sys T] ∧
      (∀ d, decodeKey (encodeKey (keyWith k d)) = some (keyWith k d)) ∧
      (∀ d, (keyWith k d).toPinnedSystem = some (sys.withFixedCommit d)) := by
  obtain ⟨k', sys', hdec', hsys', hw, hck, hT, hroot, -⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hsys] at hsys'; cases hsys'
  have hckDef : (keyWith k default).check = true := by
    have h1 : (keyWith k default).check = (keyWith k (FixedKeygen.fixedRoot sys T)).check := rfl
    rw [h1, VerifyBytesPinnedImported.keyWith_eq_self hroot]
    exact hck
  exact ⟨hw, hck, hT, hroot,
    VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hckDef,
    VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot⟩

/-- **Simultaneous 124-bit knowledge soundness for a checked `MidHopPinnedSpec`:**
provides the strong `fixedCheckOf` verifier `verifyM` alongside both the setup-free
`SimKnowledgeSoundLoad` bound and the setup+verifier 124-bit work bound (from
`MultiAritySim`). -/
theorem midHop_simKnowledgeSound_bits_124 (h : MidHopPinnedSpec)
    (msgsOf : ByteArray → ByteArray) (s₀ : Digest) :
    keyWith h.key (FixedKeygen.fixedRoot h.sys h.T) = h.key ∧
    (keygenBytes h.key h.sys h.T).run keyedDigest = encodeKey h.key ∧
    ∃ (verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hv : ComputesByteVerifier (fixedCheckOf h.P h.key h.sys h.T) h.verifyQueries verifyM),
      let V := midHopNodeVerifier h.P h.key msgsOf hv
      let G := midHopGood h.P h.key h.sys h.T h.pre.theta
      SimKnowledgeSoundLoad V G (fun (_ : Unit) => h.load)
        (fun Qc Wc => (((h.setupQueries + Qc) + h.verifyQueries + Wc () : ℕ) : ℝ) / 2 ^ 124) ∧
      (∀ (A : Type) (E : OracleComp ByteAns A) (NS ND Q W : ℕ),
        h.setupQueries + h.verifyQueries ≤ NS + ND → NS + ND ≤ 2 ^ 48 →
        E.QueryBound ((NS + Q) + ND) →
        E.QueryCost h.load (NS * (h.P.bounds.shards + 1) + W + ND * (h.P.bounds.shards + 1)) →
        prob (fun _ l => BadLog V G l) E [] ≤ (((NS + Q) + ND + W : ℕ) : ℝ) / 2 ^ 124) := by
  obtain ⟨hw, -, hT, -, hdecK, hsysK⟩ := keyWith_check_of_imported h.hdec h.hsys h.hkc
  obtain ⟨h1, h2, -, verifyM, hv, htight⟩ :=
    verifyBytesPinned_knowledgeField_multi_sim_checked_unique_plain_field_base_tight_of_imported
      h.hpre h.hdec h.hsys h.hkc s₀
  refine ⟨h1, h2, verifyM, hv, ?_, ?_⟩
  · intro A E Qc Wc hQ hW
    refine (prob_mono (fun _ l ⟨n, hacc, hbad⟩ =>
      logInvalidAccepted_of_midHopNode hv hdecK hsysK hacc hbad) E []).trans ?_
    exact simBound_prob_bits_124 (sys := h.sys.withFixedCommit default) hw (hsysK default) hT h.hS
      (htight A E Qc (Wc ()) hQ (hW ()))
  · intro A E NS ND Q W hLo hHi hQ hW
    refine (prob_mono (fun _ l ⟨n, hacc, hbad⟩ =>
      logInvalidAccepted_of_midHopNode hv hdecK hsysK hacc hbad) E []).trans ?_
    exact simBound_prob_setup_bits_124 (T := h.T) h.hS hLo hHi
      (htight A E ((NS + Q) + ND)
        (NS * (h.P.bounds.shards + 1) + W + ND * (h.P.bounds.shards + 1)) hQ hW)

/-- **Dependent `n`-stage setup simultaneous extraction (`PrefixSim` EP1 `lb = 4`):**
lifts `PrefixSim.verifyBytesPinned_knowledgeField_{ep1Balanced,ep1UltraZk}_sim_staged_tight`
directly to `BadLog` of `midHopNodeVerifier` and `midHopGood` under `stagedSetup step n`, charging
only `∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, ns j) Q (W i)`. -/
theorem stagedMidHops_badLog_le_ep1 {n : ℕ} {V : ℕ → Type} (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (P : ∀ i : Fin n, StagedHist V i.val → Profile)
    (k₀ : ∀ i : Fin n, StagedHist V i.val → Key)
    (sys : ∀ i : Fin n, StagedHist V i.val → System Goldilocks Digest)
    (T : ∀ i : Fin n, StagedHist V i.val → FixedTrace Goldilocks)
    (S SQ NT rMax : Fin n → ℕ)
    (hS : ∀ i h, (P i h).bounds.shards ≤ S i)
    (hSQ : ∀ i h, (P i h).bounds.shards *
      shardQueriesPinnedSponge (sys i h) (P i h).bounds.toBounds 32 ≤ SQ i)
    (hNT : ∀ i h, fixedRootQueries starkModel (sys i h) (T i h) ≤ NT i)
    (hrMax : ∀ i h, pinnedSpongeMaxSteps (P i h).bounds.toBounds 32 ≤ rMax i)
    (hP_fri : ∀ i h, (P i h).fri =
      match pre with | .balanced => FriParams.compact400KBBalanced | _ => FriParams.ultraCompact400KBZk)
    (hw : ∀ i h, (k₀ i h).wireOk = true)
    (hck : ∀ i h, (keyWith (k₀ i h) default).check = true)
    (hks : ∀ i h, (keyWith (k₀ i h) default).toPinnedSystem = some (sys i h))
    (hT : ∀ i h, fixedTraceOk (sys i h) (T i h) = true)
    (hadm : ∀ i h, (sys i h).admissible = true)
    (hpinOk : ∀ i h, Admissible.pinningOk Goldilocks.order 3 pre.listBound (P i h).bounds (sys i h) = true)
    (hmainOk : ∀ i h, Admissible.mainWidthOk (sys i h) = true)
    (hplainC : ∀ i h, Admissible.constraintsPlainOk (sys i h) = true)
    (msgsOf : ByteArray → ByteArray) (s₀ : Digest) :
    ∃ verifyM : ∀ i : Fin n, StagedHist V i.val → Digest × PinnedBatch → OracleComp ByteAns Bool,
      ∃ hv : ∀ i h, ComputesByteVerifier (fixedCheckOf (P i h) (k₀ i h) (sys i h) (T i h))
        (nodeQueries (P i h) (sys i h) (T i h)) (verifyM i h),
      ∀ (step : ∀ j : ℕ, StagedHist V j → OracleComp ByteAns (V j)) (ns : ℕ → ℕ),
        (∀ j h, Ix.Cert.Aggr.PrefixSim.TranscriptFree .v6Batch (step j h)) →
        (∀ j h, (step j h).QueryBound (ns j)) →
        ∀ (A : Type) (adv : StagedHist V n → OracleComp ByteAns A) (Q : ℕ) (W : Fin n → ℕ),
          (∀ h, (adv h).QueryBound Q) →
          (∀ i h, (adv h).QueryCost (transcriptLoad .v6Batch (S i + 1)) (W i)) →
          prob (fun (p : StagedHist V n × A) (l : Log ByteAns) => ∃ i : Fin n,
              let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
              BadLog (midHopNodeVerifier (P i hi) (k₀ i hi) msgsOf (hv i hi))
                (midHopGood (P i hi) (k₀ i hi) (sys i hi) (T i hi) pre.theta) l)
            (afterSetup (stagedSetup step n) adv) [] ≤
            ∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, ns j) Q (W i) := by
  rcases hpre with rfl | rfl
  · obtain ⟨verifyM, hv, hb⟩ :=
      Ix.Cert.Aggr.PrefixSim.verifyBytesPinned_knowledgeField_ep1Balanced_sim_staged_tight
        P k₀ sys T S SQ NT rMax hS hSQ hNT hrMax hP_fri hw hck hks hT hadm hpinOk hmainOk hplainC s₀
    refine ⟨verifyM, hv, fun step ns hfree hns A adv Q W hQ hW => ?_⟩
    refine (prob_mono (fun (p : StagedHist V n × A) (l : Log ByteAns) h => ?_)
      (afterSetup (stagedSetup step n) adv) []).trans (hb step ns hfree hns A adv Q W hQ hW)
    obtain ⟨i, bn, hacc, hbad⟩ := h
    let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
    exact ⟨i, logInvalidAccepted_of_midHopNode (θ := (77 / 256 : ℝ)) (hv i hi)
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec (hw i hi)) (hck i hi))
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem (hks i hi)) hacc hbad⟩
  · obtain ⟨verifyM, hv, hb⟩ :=
      Ix.Cert.Aggr.PrefixSim.verifyBytesPinned_knowledgeField_ep1UltraZk_sim_staged_tight
        P k₀ sys T S SQ NT rMax hS hSQ hNT hrMax hP_fri hw hck hks hT hadm hpinOk hmainOk hplainC s₀
    refine ⟨verifyM, hv, fun step ns hfree hns A adv Q W hQ hW => ?_⟩
    refine (prob_mono (fun (p : StagedHist V n × A) (l : Log ByteAns) h => ?_)
      (afterSetup (stagedSetup step n) adv) []).trans (hb step ns hfree hns A adv Q W hQ hW)
    obtain ⟨i, bn, hacc, hbad⟩ := h
    let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
    exact ⟨i, logInvalidAccepted_of_midHopNode (θ := (37 / 128 : ℝ)) (hv i hi)
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec (hw i hi)) (hck i hi))
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem (hks i hi)) hacc hbad⟩

/-- **Dependent `n`-stage `stagedKeygenStep` specialization** of `stagedMidHops_badLog_le_ep1`,
automatically discharging `TranscriptFree .v6Batch` and `QueryBound` via
`PrefixSim.transcriptFree_stagedKeygenStep` and `PrefixSim.queryBound_stagedKeygenStep`. -/
theorem stagedMidHops_badLog_le_ep1_of_keygenStep {n : ℕ} (pre : Preset)
    (hpre : pre = .balanced ∨ pre = .ultraZk)
    (kStep : ∀ j, StagedHist (fun _ => Digest × Digest) j → Key)
    (sysStep : ∀ j, StagedHist (fun _ => Digest × Digest) j → System Goldilocks Digest)
    (TStep : ∀ j, StagedHist (fun _ => Digest × Digest) j → FixedTrace Goldilocks)
    (nsStep : ℕ → ℕ)
    (hnsStep : ∀ j h, fixedRootQueries starkModel (sysStep j h) (TStep j h) + 1 ≤ nsStep j)
    (P : ∀ i : Fin n, StagedHist (fun _ => Digest × Digest) i.val → Profile)
    (S SQ NT rMax : Fin n → ℕ)
    (hS : ∀ (i : Fin n) h, (P i h).bounds.shards ≤ S i)
    (hSQ : ∀ (i : Fin n) h, (P i h).bounds.shards *
      shardQueriesPinnedSponge (sysStep i.val h) (P i h).bounds.toBounds 32 ≤ SQ i)
    (hNT : ∀ (i : Fin n) h, fixedRootQueries starkModel (sysStep i.val h) (TStep i.val h) ≤ NT i)
    (hrMax : ∀ (i : Fin n) h, pinnedSpongeMaxSteps (P i h).bounds.toBounds 32 ≤ rMax i)
    (hP_fri : ∀ (i : Fin n) h, (P i h).fri =
      match pre with | .balanced => FriParams.compact400KBBalanced | _ => FriParams.ultraCompact400KBZk)
    (hw : ∀ (i : Fin n) h, (kStep i.val h).wireOk = true)
    (hck : ∀ (i : Fin n) h, (keyWith (kStep i.val h) default).check = true)
    (hks : ∀ (i : Fin n) h, (keyWith (kStep i.val h) default).toPinnedSystem = some (sysStep i.val h))
    (hT : ∀ (i : Fin n) h, fixedTraceOk (sysStep i.val h) (TStep i.val h) = true)
    (hadm : ∀ (i : Fin n) h, (sysStep i.val h).admissible = true)
    (hpinOk : ∀ (i : Fin n) h, Admissible.pinningOk Goldilocks.order 3 pre.listBound (P i h).bounds
      (sysStep i.val h) = true)
    (hmainOk : ∀ (i : Fin n) h, Admissible.mainWidthOk (sysStep i.val h) = true)
    (hplainC : ∀ (i : Fin n) h, Admissible.constraintsPlainOk (sysStep i.val h) = true)
    (msgsOf : ByteArray → ByteArray) (s₀ : Digest) :
    ∃ verifyM : ∀ i : Fin n, StagedHist (fun _ => Digest × Digest) i.val →
        Digest × PinnedBatch → OracleComp ByteAns Bool,
      ∃ hv : ∀ i h, ComputesByteVerifier
        (fixedCheckOf (P i h) (kStep i.val h) (sysStep i.val h) (TStep i.val h))
        (nodeQueries (P i h) (sysStep i.val h) (TStep i.val h)) (verifyM i h),
      ∀ (A : Type) (adv : StagedHist (fun _ => Digest × Digest) n → OracleComp ByteAns A)
        (Q : ℕ) (W : Fin n → ℕ),
        (∀ h, (adv h).QueryBound Q) →
        (∀ i h, (adv h).QueryCost (transcriptLoad .v6Batch (S i + 1)) (W i)) →
        prob (fun p l => ∃ i : Fin n,
            let hi := StagedHist.take n i.val (Nat.le_of_lt i.isLt) p.1
            BadLog (midHopNodeVerifier (P i hi) (kStep i.val hi) msgsOf (hv i hi))
              (midHopGood (P i hi) (kStep i.val hi) (sysStep i.val hi) (TStep i.val hi) pre.theta) l)
          (afterSetup (stagedSetup (stagedKeygenStep kStep sysStep TStep) n) adv) [] ≤
          ∑ i : Fin n, prefixSimBound (NT i) (SQ i) (∑ j ∈ Finset.range n, nsStep j) Q (W i) := by
  obtain ⟨verifyM, hv, hb⟩ := stagedMidHops_badLog_le_ep1 pre hpre P
    (fun i => kStep i.val) (fun i => sysStep i.val) (fun i => TStep i.val)
    S SQ NT rMax hS hSQ hNT hrMax hP_fri hw hck hks hT hadm hpinOk hmainOk hplainC msgsOf s₀
  exact ⟨verifyM, hv, hb (stagedKeygenStep kStep sysStep TStep) nsStep
    (transcriptFree_stagedKeygenStep kStep sysStep TStep)
    (fun j h => (queryBound_stagedKeygenStep kStep sysStep TStep j h).mono (hnsStep j h))⟩

/-- **Dependent two-key weak inner-subtree simultaneous extraction (`PrefixSim`):**
lifts `PrefixSim.dependentTwoKey_rootAndPlainDigest_sim_tight_weak` directly to `BadLog` of
`Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak` when `(PA, kA, sysA, TA)` depends on the
IxVM keygen output `(dV, hV)`. -/
theorem dependentTwoKeyWeak_badLog_le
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
    {friA : Cryptix.CertiFRI.FriParams}
    (hblA : friA.logBlowup = 2) (hqnA : 128 ≤ friA.numQueries)
    (hqpowA : friA.queryPowBits = 20) (hcpowA : friA.commitPowBits ≤ 64)
    (PA : Digest × Digest → Profile) (kA : Digest × Digest → Key)
    (sysA : Digest × Digest → System Goldilocks Digest)
    (TA : Digest × Digest → FixedTrace Goldilocks) (SA SQA NTA rMaxA : ℕ)
    (hSA : ∀ p, (PA p).bounds.shards ≤ SA)
    (hSQA : ∀ p, (PA p).bounds.shards *
      shardQueriesPinnedSponge (sysA p) (PA p).bounds.toBounds 32 ≤ SQA)
    (hNTA : ∀ p, fixedRootQueries starkModel (sysA p) (TA p) ≤ NTA)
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
    (msgsOf : ByteArray → ByteArray) (s₀ : Digest) :
    let NTV := fixedRootQueries starkModel sysV TV
    let SQV := PV.bounds.shards * shardQueriesPinnedSponge sysV PV.bounds.toBounds 32
    ∃ (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) (nodeQueries PV sysV TV) vV)
      (vA : Digest × Digest → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ∀ p, ComputesByteVerifier (fixedCheckWeakOf (PA p) (kA p) (sysA p) (TA p))
        (nodeQueries (PA p) (sysA p) (TA p)) (vA p)),
      ∀ (idxA : ℕ)
        (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
        (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (A : Type) (adv : (Digest × Digest) × Digest → OracleComp ByteAns A) (Q WV WA : ℕ),
        (∀ p, (adv p).QueryBound Q) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (PV.bounds.shards + 1)) WV) →
        (∀ p, (adv p).QueryCost (transcriptLoad .v6Batch (SA + 1)) WA) →
        prob (fun (r : ((Digest × Digest) × Digest) × A) (l : Log ByteAns) =>
            let R := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak (PA r.1.1) PV (kA r.1.1) kV
              msgsOf idxA (hvA r.1.1) hvV (children r.1.1) (calls r.1.1)
            BadLog R.verifier R.Good l)
          (afterSetup (afterSetup (Ix.Cert.Aggr.PrefixSim.keygenRootAndPlainDigest kV sysV TV)
            fun p => keygenRoot (sysA p) (TA p)) adv) [] ≤
          prefixSimBound NTV SQV (NTV + 1 + NTA) Q WV +
            prefixSimBound NTA SQA (NTV + 1 + NTA) Q WA := by
  intro NTV SQV
  obtain ⟨vV, vA, hvV, hvA, hb⟩ :=
    Ix.Cert.Aggr.PrefixSim.dependentTwoKey_rootAndPlainDigest_sim_tight_weak
      hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinV hmainV hplainV
      hblA hqnA hqpowA hcpowA PA kA sysA TA SA SQA NTA rMaxA
      hSA hSQA hNTA hrMaxA hPA_fri hPA_ma hwA hckA hksA hTA hadmA hpinA hmainA hplainA s₀
  refine ⟨vV, hvV, vA, hvA, fun idxA children calls A adv Q WV WA hQ hWV hWA => ?_⟩
  refine (prob_mono (fun r l hbad => ?_) _ []).trans (hb A adv Q WV WA hQ hWV hWA)
  obtain ⟨n, hst, hng⟩ := badLog_of_gate (aggrEntryGate (kA r.1.1) kV idxA) hbad
  obtain ⟨i, hi, hg⟩ := exists_of_not_dispatchGood (idx := familyIdx (kA r.1.1) kV)
    (Good := twoKeyGoods (PA r.1.1) PV (kA r.1.1) kV (sysA r.1.1) sysV (TA r.1.1) TV) hng
  have hst' := RomVerifier.dispatch_verifyM
    (V := twoKeyVerifiersWeak (PA r.1.1) PV (kA r.1.1) kV msgsOf (hvA r.1.1) hvV)
    (Y := ByteAns) hi
  change Outcome ((RomVerifier.dispatch (familyIdx (kA r.1.1) kV)
    (twoKeyVerifiersWeak (PA r.1.1) PV (kA r.1.1) kV msgsOf (hvA r.1.1) hvV)).verifyM n)
    l true l at hst
  rw [hst'] at hst
  cases i
  · exact Or.inl (logInvalidAcceptedWeak_of_fixedNodeWeak hvV
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hwV) hckV)
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem hksV) hst hg)
  · exact Or.inr (logInvalidAcceptedWeak_of_fixedNodeWeak (hvA r.1.1)
      (VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec (hwA r.1.1)) (hckA r.1.1))
      (VerifyBytesPinnedKeyed.keyWith_toPinnedSystem (hksA r.1.1)) hst hg)

/-! ## Section 4: `OuterHopWireBridge` Strong Intermediate-Hop Connector -/

/-- Per-circuit quotient-domain bound `logDeg + Nat.log2 qd ≤ 32 - k.params.logBlowup` required by
`WireBridge.OuterHopWireBridge`'s strong `Profile.verifyBytesPinned` bridges (for `lb = 4`, RHS is
`28`). -/
def MidHopQuotientDomainOk (k : Key) (S : System Goldilocks Digest) (pb : ByteArray) : Prop :=
  ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
    decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
    ∀ ci pos, (Stark.activeIndices P'.active)[pos]? = some ci →
      P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
        32 - k.params.logBlowup

/-- Replay any `OracleComp` outcome `(b, t)` against a log `l` containing all resolved entries of
`t` (`CallsLogged t l`), yielding a zero-fresh-query run `Outcome c l b l`. -/
theorem outcome_stays_of_callsLogged {X : Type} {Y : X → Type} [DecidableEq X] {α : Type} :
    ∀ (c : OracleComp Y α) {s t l : Log Y} {b : α},
      Outcome c s b t → CallsLogged t l → Outcome c l b l
  | .pure _, _, _, _, _, h, _ => by
    obtain ⟨rfl, -⟩ := outcome_pure.mp h
    exact outcome_pure.mpr ⟨rfl, rfl⟩
  | .queryBind x k, s, t, l, b, h, hlog => by
    cases hx : s.dlookup x with
    | some y =>
      have hy := (outcome_queryBind_of_lookup hx k b t).mp h
      have hlx : l.dlookup x = some y := hlog x y (dlookup_of_prefix hx hy.prefix)
      exact (outcome_queryBind_of_lookup hlx k b l).mpr (outcome_stays_of_callsLogged (k y) hy hlog)
    | none =>
      obtain ⟨y, hy⟩ := (outcome_queryBind_of_fresh hx k b t).mp h
      have hsx : (s ++ [(⟨x, y⟩ : Sigma Y)]).dlookup x = some y := by
        rw [List.dlookup_append, hx, Option.none_or, List.dlookup_cons_eq]
      have hlx : l.dlookup x = some y := hlog x y (dlookup_of_prefix hsx hy.prefix)
      exact (outcome_queryBind_of_lookup hlx k b l).mpr (outcome_stays_of_callsLogged (k y) hy hlog)

/-- Deterministic trace of executing `c` against a concrete oracle `G` from initial log `s`. -/
def execLog {X : Type} {Y : X → Type} [DecidableEq X] {α : Type} :
    OracleComp Y α → (∀ x, Y x) → Log Y → Log Y
  | .pure _, _, s => s
  | .queryBind x k, G, s =>
    match s.dlookup x with
    | some y => execLog (k y) G s
    | none => execLog (k (G x)) G (s ++ [⟨x, G x⟩])

/-- `execLog` records a valid outcome returning `c.run G` whenever `s` agrees with `G`. -/
theorem outcome_execLog {X : Type} {Y : X → Type} [DecidableEq X] {α : Type} :
    ∀ (c : OracleComp Y α) (G : ∀ x, Y x) (s : Log Y),
      (∀ x y, s.dlookup x = some y → G x = y) →
      Outcome c s (c.run G) (execLog c G s)
  | .pure _, _, _, _ => ⟨rfl, rfl⟩
  | .queryBind x k, G, s, hG => by
    simp only [execLog, OracleComp.run]
    cases hx : s.dlookup x with
    | some y =>
      have hy : G x = y := hG x y hx
      rw [hy]
      exact (outcome_queryBind_of_lookup hx _ _ _).mpr (outcome_execLog (k y) G s hG)
    | none =>
      refine (outcome_queryBind_of_fresh hx _ _ _).mpr ⟨G x, outcome_execLog (k (G x)) G _ ?_⟩
      intro x' y' hxy
      rw [List.dlookup_append] at hxy
      cases hx' : s.dlookup x' with
      | some y₀ =>
        simp only [hx', Option.some_or, Option.some.injEq] at hxy
        exact hxy ▸ hG x' y₀ hx'
      | none =>
        simp only [hx', Option.none_or] at hxy
        by_cases he : x' = x
        · subst he
          simp only [List.dlookup_cons_eq, Option.some.injEq] at hxy
          exact hxy
        · simp [List.dlookup, Ne.symm he] at hxy

/-- **Oracle-parametric bridge from `Profile.verifyBytesPinnedOf` to `midHopNodeVerifier`:**
connects acceptance of `P.verifyBytesPinnedOf G kb cb (proofMessagesBytes pb) pb = true` (at
committed root `r = Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T)`) directly
to `midHopGate = true`, `verdict G = true`, and—whenever the verifier's `execLog` under `G` is
logged in `l`—the zero-fresh-query `Outcome ... l true l` required by `MultiHopRelativized`. -/
theorem midHopNodeVerifier_outcome_of_verifyBytesPinnedOf
    {P : Profile} {kb cb pb : ByteArray} {k : Key} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {r : Digest} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k sys T) N verifyM)
    (hdec : decodeKey kb = some k) (hsys : k.toPinnedSystem = some sys)
    (hw : k.wireOk = true) (hck : k.check = true)
    (hroot : k.preprocessedCommit = some #[r])
    {G : DomainSep.KeyedInput → Digest}
    (hrootG : Merkle.root (baseHasherOf .v6Batch G) (fixedMatsF starkModel sys T) = r)
    (hacc : P.verifyBytesPinnedOf G kb cb (proofMessagesBytes pb) pb = true) :
    midHopGate P k proofMessagesBytes (kb, cb, pb) = true ∧
      (midHopNodeVerifier P k proofMessagesBytes hv).verdict G (kb, cb, pb) = true ∧
      ∀ l : Log ByteAns,
        CallsLogged (execLog (verifyM (familyAttempt k (kb, cb, pb))) G []) l →
        Outcome ((midHopNodeVerifier P k proofMessagesBytes hv).verifyM (kb, cb, pb)) l true l := by
  have hkbEq : kb = encodeKey (keyWith k r) := by
    rw [VerifyBytesPinnedImported.keyWith_eq_self hroot, encodeKey_of_decodeKey hdec]
  have hfam : ∃ d, kb = encodeKey (keyWith k d) := ⟨r, hkbEq⟩
  have hgate : midHopGate P k proofMessagesBytes (kb, cb, pb) = true :=
    midHopGate_eq_true_iff.mpr ⟨hfam, ⟨G, hacc⟩⟩
  have hckDef : (keyWith k default).check = true := by
    have h1 : (keyWith k default).check = (keyWith k r).check := rfl
    rw [h1, VerifyBytesPinnedImported.keyWith_eq_self hroot]
    exact hck
  have hdecK := VerifyBytesPinnedKeyed.decodeKey_keyWith (Key.wireOk_spec hw) hckDef
  have hsysK := VerifyBytesPinnedImported.toPinnedSystem_keyWith hsys hroot
  have hfdEq : familyDigest k kb = r := by
    have h1 : encodeKey (keyWith k (familyDigest k kb)) = encodeKey (keyWith k r) :=
      (familyDigest_spec hfam).symm.trans hkbEq
    have h2 := Option.some.inj ((hdecK _).symm.trans ((congrArg decodeKey h1).trans (hdecK r)))
    have h3 := congrArg Key.preprocessedCommit h2
    simp only [keyWith, Option.some.injEq, Array.mk.injEq, List.cons.injEq, and_true] at h3
    exact h3
  have haccEnc : P.verifyBytesPinnedOf G (encodeKey (keyWith k r)) cb (proofMessagesBytes pb) pb = true :=
    hkbEq ▸ hacc
  have hfc : fixedCheckOf P k sys T G (familyAttempt k (kb, cb, pb)) = true := by
    simp only [familyAttempt, hfdEq]
    exact (fixedCheckOf_of_verifyBytesPinnedOf P k sys T hdecK hsysK hrootG haccEnc).1
  have hver : (midHopNodeVerifier P k proofMessagesBytes hv).verdict G (kb, cb, pb) = true := by
    simp only [midHopNodeVerifier, hfc, hgate, Bool.and_self]
  refine ⟨hgate, hver, fun l hlog => ?_⟩
  have hout0 := outcome_execLog (verifyM (familyAttempt k (kb, cb, pb))) G []
    (fun _ _ hx => by simp at hx)
  rw [hv.run_eq, hfc] at hout0
  have hstay := outcome_stays_of_callsLogged (verifyM (familyAttempt k (kb, cb, pb))) hout0 hlog
  exact outcome_bind.mpr ⟨true, l, hstay, by simp [hgate]⟩

/-- Selector over the four closed strong `lb = 4` `WireBridge.OuterHopWireBridge` profiles. -/
inductive MidHopWireBridgeKind where
  | seg
  | segBalanced
  | tiling2
  | tiling2Balanced

/-- `Profile` corresponding to each `MidHopWireBridgeKind`. -/
def MidHopWireBridgeKind.profile (k : Key) (S : System Goldilocks Digest) :
    MidHopWireBridgeKind → Profile
  | .seg => WireBridge.outerSegProfile k S
  | .segBalanced => WireBridge.outerSegProfileBalanced k S
  | .tiling2 => WireBridge.outerTiling2Profile k S
  | .tiling2Balanced => WireBridge.outerTiling2ProfileBalanced k S

/-- `Preset` (`lb = 4`) corresponding to each `MidHopWireBridgeKind`. -/
def MidHopWireBridgeKind.preset : MidHopWireBridgeKind → Preset
  | .seg => .ultraZk
  | .segBalanced => .balanced
  | .tiling2 => .ultraZk
  | .tiling2Balanced => .balanced

/-- Kind-specific mirror key checks matching `WireBridge.verifyBytesPinned_{seg,tiling2}*_of_outerRoot_multi`. -/
def MidHopWireBridgeKind.keyHyps (k : Key) : MidHopWireBridgeKind → Prop
  | .seg | .segBalanced =>
    Ix.Cert.MultiStark.Pinned.keyHasForbiddenMemseg k = false ∧
    WireBridge.keyUnsegmentedRomMirrorOk k = true ∧
    WireBridge.keyRowWeightsMirrorOk k = true
  | .tiling2 | .tiling2Balanced =>
    WireBridge.mirrorKeyHasUnsegmentedRom k = true ∧
    WireBridge.keyRomWidthsMirrorOk k = true ∧
    (Ix.Cert.MultiStark.Pinned.keyRomWidths k).isEmpty = true

/-- **`OuterHopWireBridge` → strong intermediate-hop verifier (`midHop_strong_of_outerHopWireBridge`):**
ties `WireBridge.verifyBytesPinned_{seg,segBalanced,tiling2,tiling2Balanced}_of_outerRoot_multi`,
`WireBridge.rootCanonicalScheduleOk kb pb = true`, and `MidHopQuotientDomainOk k S pb` directly to
`Profile.verifyBytesPinned = true`, `midHopGate = true`, acceptance by
`midHopNodeVerifier (kind.profile k S) k proofMessagesBytes hv` under `keyedDigest`, and the
zero-fresh-query `Outcome ... l true l` once the verifier's `execLog` is logged in `l`. -/
theorem midHop_strong_of_outerHopWireBridge (kind : MidHopWireBridgeKind)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf (kind.profile k S) k S T) N verifyM)
    (hacc : CompressWrapPure.verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hdec : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hkc : (kind.profile k S).keyChecksPinnedImported kind.preset kb T balance true = true)
    (hfriS : S.fri = (kind.profile k S).fri)
    (htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hkind : kind.keyHyps k)
    (hone : WireBridge.claimsAtMostOneOk
      (StarkWire.readSystem (WireBridge.ofBytes kb.data.toList)).val
      (StarkWire.readClaims (WireBridge.ofBytes cb.data.toList)).val = 1)
    (hqdom : MidHopQuotientDomainOk k S pb)
    (hcan : WireBridge.rootCanonicalScheduleOk kb pb = true) :
    let P := kind.profile k S
    P.verifyBytesPinned kb cb (proofMessagesBytes pb) pb = true ∧
      midHopGate P k proofMessagesBytes (kb, cb, pb) = true ∧
      (midHopNodeVerifier P k proofMessagesBytes hv).verdict keyedDigest (kb, cb, pb) = true ∧
      ∀ l : Log ByteAns,
        CallsLogged (execLog (verifyM (familyAttempt k (kb, cb, pb))) keyedDigest []) l →
        Outcome ((midHopNodeVerifier P k proofMessagesBytes hv).verifyM (kb, cb, pb)) l true l := by
  intro P
  obtain ⟨hw, hck, -, hroot, -, -⟩ := keyWith_check_of_imported hdec hS hkc
  obtain ⟨k', S', hdec', hS', -, -, -, -, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hS] at hS'; cases hS'
  obtain ⟨-, -, hadm, -, hmw, -, -⟩ := Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  have hvp : P.verifyBytesPinned kb cb (proofMessagesBytes pb) pb = true := by
    cases kind with
    | seg =>
      exact (WireBridge.verifyBytesPinned_seg_of_outerRoot_multi hacc hdec hS hfriS hadm hmw htb
        hkb hpb hkind.1 hkind.2.1 hkind.2.2 hone hqdom hcan).1
    | segBalanced =>
      exact (WireBridge.verifyBytesPinned_segBalanced_of_outerRoot_multi hacc hdec hS hfriS hadm hmw
        htb hkb hpb hkind.1 hkind.2.1 hkind.2.2 hone hqdom hcan).1
    | tiling2 =>
      exact (WireBridge.verifyBytesPinned_tiling2_of_outerRoot_multi hacc hdec hS hfriS hadm hmw htb
        hkb hpb hkind.1 hkind.2.1 hkind.2.2 hone hqdom hcan).2.1
    | tiling2Balanced =>
      exact (WireBridge.verifyBytesPinned_tiling2Balanced_of_outerRoot_multi hacc hdec hS hfriS hadm
        hmw htb hkb hpb hkind.1 hkind.2.1 hkind.2.2 hone hqdom hcan).2.1
  have hvpOf : P.verifyBytesPinnedOf keyedDigest kb cb (proofMessagesBytes pb) pb = true := by
    rwa [Profile.verifyBytesPinnedOf_keyedDigest]
  have hres := midHopNodeVerifier_outcome_of_verifyBytesPinnedOf hv hdec hS hw hck hroot
    (FixedKeygenEq.fixedRoot_eq S T).symm hvpOf
  exact ⟨hvp, hres⟩

/-- Companion bridge from `RecursionEntryPure.verifyMultiStarkProofPure = 1` (via
`WireBridge.verifyBytesPinned_of_outerRecursionEntry_multi`) to `midHopNodeVerifier`, preserving
the packed BLAKE3 digest equalities for `kb` and `cb`. -/
theorem midHop_strong_of_outerRecursionEntry
    {sd cd : StarkWire.Digest32Words} {kb cb pb : ByteArray} {k : Key}
    {P : Profile} {pre : Preset} {S : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {balance : Bool} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k S T) N verifyM)
    (hacc : RecursionEntryPure.verifyMultiStarkProofPure sd cd
      (WireBridge.ofBytes kb.data.toList) (WireBridge.ofBytes cb.data.toList)
      (WireBridge.ofBytes pb.data.toList) = 1)
    (hdec : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hkc : P.keyChecksPinnedImported pre kb T balance true = true)
    (hgateOk : KeyChecks.pinnedGateOk P S = true)
    (hstmt : P.statementChecks = false)
    (htb : Ix.Cert.MultiStark.KeyBounds.tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : CompressWrapPure.rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Ix.Cert.MultiStark.Pinned.lookupRowsBudget S
      (Ix.Cert.MultiStark.Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hcov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : MidHopQuotientDomainOk k S pb)
    (hcan : WireBridge.rootCanonicalScheduleOk kb pb = true) :
    P.verifyBytesPinned kb cb (proofMessagesBytes pb) pb = true ∧
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes kb.data.toList)) = sd ∧
      StarkWire.packDigest (StarkWire.blake3HashBytes (WireBridge.ofBytes cb.data.toList)) = cd ∧
      midHopGate P k proofMessagesBytes (kb, cb, pb) = true ∧
      (midHopNodeVerifier P k proofMessagesBytes hv).verdict keyedDigest (kb, cb, pb) = true ∧
      ∀ l : Log ByteAns,
        CallsLogged (execLog (verifyM (familyAttempt k (kb, cb, pb))) keyedDigest []) l →
        Outcome ((midHopNodeVerifier P k proofMessagesBytes hv).verifyM (kb, cb, pb)) l true l := by
  obtain ⟨hw, hck, -, hroot, -, -⟩ := keyWith_check_of_imported hdec hS hkc
  obtain ⟨k', S', hdec', hS', -, -, -, -, hsysOk⟩ :=
    Cryptix.CertiFRI.P3.KeyChecked.keyChecksPinnedImported_spec hkc
  rw [hdec] at hdec'; cases hdec'
  rw [hS] at hS'; cases hS'
  obtain ⟨-, -, hadm, -, hmw, -, -⟩ := Cryptix.CertiFRI.P3.KeyChecked.pinnedSysOk_spec hsysOk
  obtain ⟨hvp, hsd, hcd⟩ := WireBridge.verifyBytesPinned_of_outerRecursionEntry_multi hacc hdec hS
    hgateOk hstmt hadm hmw htb hkb hpb hBrows hBlookup hcov hqdom hcan
  have hvpOf : P.verifyBytesPinnedOf keyedDigest kb cb (proofMessagesBytes pb) pb = true := by
    rwa [Profile.verifyBytesPinnedOf_keyedDigest]
  have hres := midHopNodeVerifier_outcome_of_verifyBytesPinnedOf hv hdec hS hw hck hroot
    (FixedKeygenEq.fixedRoot_eq S T).symm hvpOf
  exact ⟨hvp, hsd, hcd, hres⟩

/-! ## Section 5: Pinned Multi-Hop Chain Event (Matching `MultiHopExtractedFails`) -/

/-- Each intermediate hop's verifying key bytes hash to the corresponding `OuterHopPin` digest. -/
def PinnedMidKeysBindPins {m : ℕ} (midVk : Fin m → ByteArray) (pins : Fin m → OuterHopPin) : Prop :=
  ∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = (pins i).vkDigest

/-- Target-scoped 256-bit BLAKE3 second-preimage event parameterized by intermediate key bytes
`midVk : Fin m → ByteArray` (matching `MultiHopExtractSecondPreimage`). -/
def PinnedMultiHopExtractSecondPreimage {m : ℕ} (midVk : Fin m → ByteArray) (kA : Key)
    (vkDig cb : Fin (m + 1) → ByteArray) : Prop :=
  (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) ∨
  (∃ x : ByteArray, x ≠ encodeKey kA ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (encodeKey kA)) ∨
  (∃ (j : Fin m) (x : ByteArray), x ≠ midVk j ∧
    _root_.AddressV05.blake3Pure x = _root_.AddressV05.blake3Pure (midVk j))

/-- Extracted `(m + 1)`-hop chain validity mirroring `MultiHopExtractedChainValid`, with
intermediate key bytes parameterized by `midVk : Fin m → ByteArray` so pinned (`stage1Pinning = true`)
intermediate hops are bound without asserting `stage1Pinning = false`. -/
def PinnedMultiHopExtractedChainValid {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (midVk : Fin m → ByteArray) (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (vkDig cb : Fin (m + 1) → ByteArray)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  PinnedMidKeysBindPins midVk pins ∧
  vkDig 0 = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash ∧
  (∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = vkDig i.succ) ∧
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
          (∀ j : Fin m, i = j.succ → kb = midVk j) ∧
          (i = 0 → kb = encodeKey kA) ∧
          WireBridge.digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
          WireBridge.digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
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
        preparedA.ObsFn ixAggrEntry (argsOf rootInner.2.1) value heap calls ∧
        execChildren calls (projectMultiHopInnerCh ch l rootInner))) ∨
    PinnedMultiHopExtractSecondPreimage midVk kA vkDig cb) ∧
    ¬ InnerFails (projectMultiHopInnerCh ch) rootInner d l

/-- Failure event matching `CompiledIxVMOuterExtract.MultiHopExtractedFails` with parameterized
intermediate key bytes `midVk : Fin m → ByteArray`. -/
def PinnedMultiHopExtractedFails {m : ℕ} {progA : Aiur.Modules.Program Fp}
    (midVk : Fin m → ByteArray) (hLast : ShippedNarrowHop) (pins : Fin m → OuterHopPin)
    (preparedA : Aiur.Modules.Prepared progA)
    (argsOf : ByteArray → List (Aiur.SourceValue Fp))
    (execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop)
    (kA kV : Key) (vkDig cb : Fin (m + 1) → ByteArray)
    (R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (Valid : Log ByteAns → MultiHopExtractNode m → Prop)
    (ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m))
    (n₀ : MultiHopExtractNode m) (d : ℕ) (l : Log ByteAns) : Prop :=
  match n₀ with
  | .finalHop _ finalCp =>
    ShippedFinalOnlyLiveClaimHolds kA hLast finalCp pins vkDig cb R ∧
    ¬ PinnedMultiHopExtractedChainValid midVk pins preparedA argsOf execChildren kA kV vkDig cb
        InnerFails Valid ch n₀ d l
  | .midHop _ _ => False
  | .inner _ => False

/-- `MultiHopExtractedFails` implies `PinnedMultiHopExtractedFails` at
`midVk i = (hops i.castSucc).vkBytes` whenever `ShippedHopsBindPins kA hops pins` holds. -/
theorem pinnedMultiHopExtractedFails_of_multiHopExtractedFails
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {hops : Fin (m + 1) → ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec (hops (Fin.last m)).toCompressWrapNarrowHop.base}
    {InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop}
    {Valid : Log ByteAns → MultiHopExtractNode m → Prop}
    {ch : Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)}
    {n₀ : MultiHopExtractNode m} {d : ℕ} {l : Log ByteAns}
    (hHopsPins : ShippedHopsBindPins kA hops pins)
    (hF : MultiHopExtractedFails hops pins preparedA argsOf execChildren kA kV vkDig cb R
      InnerFails Valid ch n₀ d l) :
    PinnedMultiHopExtractedFails (fun i => (hops i.castSucc).vkBytes) (hops (Fin.last m)) pins
      preparedA argsOf execChildren kA kV vkDig cb R InnerFails Valid ch n₀ d l := by
  cases n₀ with
  | finalHop ko finalCp =>
    obtain ⟨hLive, hNot⟩ := hF
    exact ⟨hLive, fun hV => hNot ⟨hHopsPins, hV.2⟩⟩
  | midHop _ _ => exact hF
  | inner _ => exact hF

private theorem addr_eq_of_hash_eq {a b : _root_.AddressV05} (h : a.hash = b.hash) : a = b := by
  cases a; cases b; exact congrArg _root_.AddressV05.mk h

private theorem nodeAt_append_local {X : Type} {Y : X → Type} {Node : Type}
    (ch : Log Y → Node → List Node) (l : Log Y) (n₀ n₁ : Node) (p q : List ℕ)
    (h1 : nodeAt ch l n₀ p = some n₁) :
    nodeAt ch l n₀ (p ++ q) = nodeAt ch l n₁ q := by
  induction p generalizing n₀ with
  | nil => simp only [nodeAt, Option.some.injEq] at h1; subst h1; rfl
  | cons i p ih =>
    simp only [List.cons_append, nodeAt] at h1 ⊢
    cases hget : (ch l n₀)[i]? with
    | none => simp [hget] at h1
    | some c => simp only [hget] at h1; exact ih c h1

private theorem mid_unwind_local {m : ℕ} {progA : Aiur.Modules.Program Fp}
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
              WireBridge.digest8OfWords sd = packDigest8V05 ⟨vkDig j⟩ ∧
              WireBridge.digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb j)) ∧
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
    have hw := hwit (.midHop ⟨0, hk⟩ bn) (hall [] _ (Nat.zero_le _) rfl) (by simp [MultiHopExtractLeaf])
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨rootInner, hch, hMid⟩ := hw
    refine ⟨rootInner, by simp [List.replicate, nodeAt, hch], ?_⟩
    rcases hbn with hcbEq | hCol
    · rcases hMid (vkDig 0) (cb 0) (hvkSz 0) (hcbSz 0) (hcbEq ▸ hcbStep ⟨0, hk⟩) with hCW | hCol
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
    have hw := hwit (.midHop ⟨k' + 1, hk⟩ bn) (hall [] _ (Nat.zero_le _) rfl)
      (by simp [MultiHopExtractLeaf])
    simp only [MultiHopWitnessedRel] at hw
    obtain ⟨childBn, hch, hMid⟩ := hw
    have hallChild : ∀ p n, p.length ≤ k' + 1 →
        nodeAt ch l (.midHop ⟨k', by omega⟩ childBn) p = some n → Valid l n := fun p n hp hn =>
      hall (0 :: p) n (by simp; omega) (by simp only [nodeAt, hch, List.getElem?_cons_zero]; exact hn)
    have hstepNext :
        (childBn.1.size < 2 ^ 64 ∧
          (_root_.AddressV05.blake3Pure childBn.1).hash = vkDig ⟨k' + 1, by omega⟩ ∧
          childBn.2.1 = cb ⟨k' + 1, by omega⟩ ∧
          ∃ (fuel : Nat) (sd cd : StarkWire.Digest32Words),
            WireBridge.digest8OfWords sd = packDigest8V05 ⟨vkDig ⟨k' + 1, by omega⟩⟩ ∧
            WireBridge.digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb ⟨k' + 1, by omega⟩)) ∧
            verifyMultiStarkProofPureF fuel sd cd
              (WireBridge.ofBytes childBn.1.data.toList)
              (WireBridge.ofBytes (cb ⟨k' + 1, by omega⟩).data.toList)
              (WireBridge.ofBytes childBn.2.2.data.toList) = 1) ∨
        (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i)) := by
      rcases hbn with hcbEq | hCol
      · rcases hMid (vkDig ⟨k' + 1, by omega⟩) (cb ⟨k' + 1, by omega⟩)
            (hvkSz _) (hcbSz _) (hcbEq ▸ hcbStep ⟨k' + 1, hk⟩) with hCW | hCol
        · exact (compressWrapNodeWitnesses_knownTarget (hvkSz _) (hcbSz _) hCW).imp
            id (fun hCol => ⟨⟨k' + 1, by omega⟩, hCol⟩)
        · exact Or.inr ⟨⟨k' + 1, by omega⟩, hCol⟩
      · exact Or.inr hCol
    obtain ⟨rootInner, hpath, hrest⟩ := ih (by omega) childBn hallChild (hstepNext.imp (fun h => h.2.2.1) id)
    refine ⟨rootInner, by rw [List.replicate_succ]; simp only [nodeAt, hch, List.getElem?_cons_zero]; exact hpath, ?_⟩
    rcases hstepNext with ⟨hkb, hdig, _, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
    · rcases hrest with ⟨hPrev, hrootVk, hrootCb⟩ | hCol
      · refine Or.inl ⟨fun j hj => ?_, hrootVk, hrootCb⟩
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact hPrev j (by omega)
        · have hjEq : j = ⟨k' + 1, by omega⟩ := Fin.ext heq
          rw [hjEq]
          exact ⟨childBn.1, childBn.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
      · exact Or.inr hCol
    · exact Or.inr hCol

/-- **Deterministic `(m + 1)`-hop unchaining for `PinnedMultiHopExtractedFails`:**
whenever every reachable node at depth `≤ (m + 1) + d` is valid, valid leaves satisfy
`CompiledIxVMLeafValidFullVSet hΩ`, non-leaves satisfy `MultiHopWitnessedRel`, and leaves are
pruned, `PinnedMultiHopExtractedFails` does not occur. -/
theorem not_pinnedMultiHopExtractedFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {m : ℕ} {progA : Aiur.Modules.Program Fp}
    {midVk : Fin m → ByteArray} {hLast : ShippedNarrowHop} {pins : Fin m → OuterHopPin}
    {vkDig cb : Fin (m + 1) → ByteArray}
    {R : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base}
    {preparedA : Aiur.Modules.Prepared progA}
    {argsOf : ByteArray → List (Aiur.SourceValue Fp)}
    {execChildren : List (Aiur.Generic.SourceSemantics.Call Fp) → List ByteNode → Prop}
    {kA kV : Key} {idxV : Nat}
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hBind : PinnedMidKeysBindPins midVk pins)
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
      MultiHopWitnessedRel hLast pins preparedA argsOf execChildren kA kV n (ch l' n))
    (hprune : ∀ l' n, MultiHopExtractLeaf m kA kV n → ch l' n = []) :
    ¬ PinnedMultiHopExtractedFails midVk hLast pins preparedA argsOf execChildren kA kV vkDig cb R
        InnerFails Valid ch (.finalHop ko finalCp) d l := by
  rintro ⟨hLive, hNotValid⟩
  obtain ⟨hvk0Eq, hpinSz, hvkStep, hcbStep, hcbSz, hRname, hRargs, hWitClaim⟩ := hLive
  have hvk0 : (vkDig 0).size = 32 := hvk0Eq ▸ addressV05_blake3Pure_size _
  have hvkSz : ∀ i : Fin (m + 1), (vkDig i).size = 32 :=
    fun i => Fin.cases hvk0 (fun j => (hvkStep j).symm ▸ hpinSz j) i
  have hHopVkBind : ∀ i : Fin m, (_root_.AddressV05.blake3Pure (midVk i)).hash = vkDig i.succ :=
    fun i => (hBind i).trans (hvkStep i).symm
  obtain ⟨hHopValid, hClaimsEq⟩ := hWitClaim.batchClaimsFp_eq hvkStep hcbStep
  have hChk := chainHopStatementsChecked_ofFn_eq pins vkDig cb hvkStep hcbStep
  have hExp := tiling2ExpectedArgs_ofFn_eq pins vkDig cb hvk0 hpinSz hvkStep hcbStep
  have hwRoot := hwit l (.finalHop ko finalCp) (hall [] _ (Nat.zero_le _) rfl)
    (by simp [MultiHopExtractLeaf])
  have hRawEx : ∃ rootInner : ByteNode,
      nodeAt ch l (.finalHop ko finalCp) (List.replicate (m + 1) 0) = some (.inner rootInner) ∧
      (((∀ i : Fin (m + 1),
          ∃ (kb pb : ByteArray) (fuel : Nat) (sd cd : StarkWire.Digest32Words),
            kb.size < 2 ^ 64 ∧
            (_root_.AddressV05.blake3Pure kb).hash = vkDig i ∧
            WireBridge.digest8OfWords sd = packDigest8V05 ⟨vkDig i⟩ ∧
            WireBridge.digest8OfWords cd = packDigest8V05 (_root_.AddressV05.blake3Pure (cb i)) ∧
            verifyMultiStarkProofPureF fuel sd cd
              (WireBridge.ofBytes kb.data.toList)
              (WireBridge.ofBytes (cb i).data.toList)
              (WireBridge.ofBytes pb.data.toList) = 1) ∧
        (_root_.AddressV05.blake3Pure rootInner.1).hash = vkDig 0 ∧
        rootInner.2.1 = cb 0) ∨
      (∃ i : Fin (m + 1), CompressWrapStatementSecondPreimage (vkDig i) (cb i))) := by
    cases m with
    | zero =>
      simp only [MultiHopWitnessedRel] at hwRoot
      obtain ⟨rootInner, hchRoot, hFinal⟩ := hwRoot
      have hCW := hFinal.2 _ R hRname hRargs hClaimsEq
      refine ⟨rootInner, by simp [List.replicate, nodeAt, hchRoot], ?_⟩
      rcases compressWrapNodeWitnesses_knownTarget (hvkSz 0) (hcbSz 0) hCW with
        ⟨hkb, hdig, hcbR, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
      · refine Or.inl ⟨fun i => ?_, hdig, hcbR⟩
        obtain rfl : i = 0 := Fin.ext (by omega)
        exact ⟨rootInner.1, rootInner.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
      · exact Or.inr ⟨0, hCol⟩
    | succ m' =>
      simp only [MultiHopWitnessedRel] at hwRoot
      obtain ⟨bnTop, hchRoot, hFinal⟩ := hwRoot
      have hTopStep := compressWrapNodeWitnesses_knownTarget
        (hvkSz (Fin.last (m' + 1))) (hcbSz (Fin.last (m' + 1)))
        (hFinal.2 _ R hRname hRargs hClaimsEq)
      have hallMid : ∀ p n, p.length ≤ m' + 1 →
          nodeAt ch l (.midHop ⟨m', by omega⟩ bnTop) p = some n → Valid l n := fun p n hp hn =>
        hall (0 :: p) n (by simp; omega)
          (by simp only [nodeAt, hchRoot, List.getElem?_cons_zero]; exact hn)
      obtain ⟨rootInner, hpathMid, hMidRes⟩ := mid_unwind_local hvkSz hcbStep hcbSz (hwit l)
        m' (Nat.lt_succ_self m') bnTop hallMid
        (hTopStep.imp (fun h => h.2.2.1) (fun hCol => ⟨Fin.last (m' + 1), hCol⟩))
      refine ⟨rootInner,
        by rw [List.replicate_succ]; simp only [nodeAt, hchRoot, List.getElem?_cons_zero]; exact hpathMid,
        ?_⟩
      rcases hTopStep with ⟨hkb, hdig, _, fuel, sd, cd, hsd, hcd, hp⟩ | hCol
      · rcases hMidRes with ⟨hPrev, hrootVk, hrootCb⟩ | hCol
        · refine Or.inl ⟨fun i => ?_, hrootVk, hrootCb⟩
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ i.isLt) with hlt | heq
          · exact hPrev i (by omega)
          · obtain rfl : i = Fin.last (m' + 1) := Fin.ext heq
            exact ⟨bnTop.1, bnTop.2.2, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩
        · exact Or.inr hCol
      · exact Or.inr ⟨Fin.last (m' + 1), hCol⟩
  obtain ⟨rootInner, hpath, hRaw⟩ := hRawEx
  have hallInner : ∀ p n, p.length ≤ d → nodeAt ch l (.inner rootInner) p = some n → Valid l n := by
    intro p n hp hn
    refine hall (List.replicate (m + 1) 0 ++ p) n (by simp; omega) ?_
    rwa [nodeAt_append_local ch l _ _ _ _ hpath]
  have hValInner : Valid l (.inner rootInner) := hallInner [] _ (Nat.zero_le _) rfl
  have hNotFull : ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
      (projectMultiHopInnerCh ch) rootInner d l :=
    not_compiledIxVMVSetFullConsumerFails_of_valid hΩ
      (Valid := fun l' bn => Valid l' (.inner bn))
      (fun p n hp hn => hallInner p (.inner n) hp
        (nodeAt_projectMultiHopInnerCh_lift hallInner (hwit l) (hprune l) hp hn))
      (fun l' n hv hVm => hleafV l' (.inner n) hv hVm)
  refine hNotValid ⟨hBind, hvk0Eq, hHopVkBind, hHopValid, hChk, hExp,
    rootInner, hpath, hValInner, ?_, hImp _ _ _ _ hNotFull⟩
  by_cases hCol : PinnedMultiHopExtractSecondPreimage midVk kA vkDig cb
  · exact Or.inr hCol
  · have hNoStmt : ∀ i : Fin (m + 1), ¬ CompressWrapStatementSecondPreimage (vkDig i) (cb i) :=
      fun i hi => hCol (Or.inl ⟨i, hi⟩)
    have hNoKa : ∀ x : ByteArray,
        (_root_.AddressV05.blake3Pure x).hash = (_root_.AddressV05.blake3Pure (encodeKey kA)).hash →
        x = encodeKey kA := by
      intro x hx; by_contra hne; exact hCol (Or.inr (Or.inl ⟨x, hne, addr_eq_of_hash_eq hx⟩))
    have hNoHop : ∀ (j : Fin m) (x : ByteArray),
        (_root_.AddressV05.blake3Pure x).hash = (_root_.AddressV05.blake3Pure (midVk j)).hash →
        x = midVk j := by
      intro j x hx; by_contra hne; exact hCol (Or.inr (Or.inr ⟨j, x, hne, addr_eq_of_hash_eq hx⟩))
    rcases hRaw with ⟨hAll, hrootDig, hrootCb⟩ | ⟨i, hColI⟩
    · have hrootEq : rootInner.1 = encodeKey kA := hNoKa _ (hrootDig.trans hvk0Eq)
      obtain ⟨hAggr, hNotVm⟩ := hAggrKey.isAggrNode_of_eq_encodeKey hrootEq
      obtain ⟨cs', hcs, hAggrWit⟩ := hwit l (.inner rootInner) hValInner hNotVm
      have hproj : projectMultiHopInnerCh ch l rootInner = cs' := by
        simp [projectMultiHopInnerCh, hcs]
      refine Or.inl ⟨fun i => ?_, hrootEq, hrootDig, hrootCb, hAggr, hNotVm, ?_⟩
      · obtain ⟨kb, pb, fuel, sd, cd, hkb, hdig, hsd, hcd, hp⟩ := hAll i
        refine ⟨kb, pb, fuel, sd, cd, hkb, hdig, ?_, ?_, hsd, hcd, hp⟩
        · intro j hij; subst hij; exact hNoHop j kb (hdig.trans (hHopVkBind j).symm)
        · intro hi0; subst hi0; exact hNoKa kb (hdig.trans hvk0Eq)
      · rw [hproj]; exact aggrWitnessedRelFor_active_of_isAggrNode hAggr hAggrWit
    · exact False.elim (hNoStmt i hColI)

/-! ## Section 6: Query-Bound Arithmetic & Headline Theorems -/

private theorem outerTiling2Profile_shards_eq_one {balance rejectInactive : Bool} {profile : String}
    {P : Profile} (hP : Ix.Cert.ProgramBridge.outerTiling2Profile balance rejectInactive profile = some P) :
    P.bounds.shards = 1 := by
  unfold Ix.Cert.ProgramBridge.outerTiling2Profile Ix.Cert.MultiStark.OuterCompact.outerProfile at hP
  split at hP <;> simp at hP <;> subst hP <;> rfl

private theorem shippedNarrowHop_queries_le_pow47 (hLast : ShippedNarrowHop) :
    hLast.toCompressWrapNarrowHop.setupQueries + hLast.toCompressWrapNarrowHop.verifyQueries ≤
      2 ^ 47 := by
  cases hLast with
  | singleTransparent h =>
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ :=
      Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hNT := fixedRootQueries_le_of_fixedTraceOk h.hT
    have hq := numQueries_lt_of_toSystem hw h.hsys
    have hS : h.Pf.bounds.shards = 1 := outerTiling2Profile_shards_eq_one h.hP
    change fixedRootQueries starkModel h.sys h.T +
      (fixedRootQueries starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) ≤ 2 ^ 47
    rw [hS, ByteQueries.byteBatchQueries_eq]
    omega
  | mixedStrictTransparent h =>
    obtain ⟨_, _, k', _, _, _, hdec', _, hw, -, -, -, -⟩ :=
      Ix.Cert.ProgramBridge.outerTiling2KeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    have hNT := fixedRootQueries_le_of_fixedTraceOk h.hT
    have hq := numQueries_lt_of_toSystem hw h.hsys
    have hP' := (Ix.Cert.ProgramBridge.outerProfileStrict_eq_outerTiling2Profile h.profile).symm.trans h.hP
    have hS : h.Pf.bounds.shards = 1 := outerTiling2Profile_shards_eq_one hP'
    change fixedRootQueries starkModel h.sys h.T +
      (fixedRootQueries starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries h.Pf.bounds.shards) ≤ 2 ^ 47
    rw [hS, ByteQueries.byteBatchQueries_eq]
    omega
  | singleZkPinnedVk h =>
    obtain ⟨_, _, k', sys', _, hdec', hsys', hw, -, -, -, -, -, -, -⟩ :=
      Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    rw [h.hsys] at hsys'; cases hsys'
    have hNT := Ix.Cert.MultiStark.OuterCompact.fixedRootQueriesZk_le_of_fixedTraceOkZk h.hT
    have hq : h.sys.fri.numQueries < 2 ^ 16 := by
      rw [(KeyChecksProfile.zkToSystem_params h.hsys).2.2]
      exact numQueries_lt_of_wireOk hw
    change fixedRootQueriesZk starkModel h.sys h.T +
      (fixedRootQueriesZk starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1) ≤ 2 ^ 47
    rw [ByteQueries.byteBatchQueries_eq]
    omega
  | mixedStrictZkPinnedVk h =>
    obtain ⟨_, _, k', sys', _, hdec', hsys', hw, -, -, -, -, -, -, -⟩ :=
      Ix.Cert.MultiStark.OuterCompact.outerZkKeyCheckPinnedVk_spec h.hk
    rw [h.hdec] at hdec'; cases hdec'
    rw [h.hsys] at hsys'; cases hsys'
    have hNT := Ix.Cert.MultiStark.OuterCompact.fixedRootQueriesZk_le_of_fixedTraceOkZk h.hT
    have hq : h.sys.fri.numQueries < 2 ^ 16 := by
      rw [(KeyChecksProfile.zkToSystem_params h.hsys).2.2]
      exact numQueries_lt_of_wireOk hw
    change fixedRootQueriesZk starkModel h.sys h.T +
      (fixedRootQueriesZk starkModel h.sys h.T +
        ByteQueries.byteBatchQueries h.sys.fri.numQueries 1) ≤ 2 ^ 47
    rw [ByteQueries.byteBatchQueries_eq]
    omega

private theorem midHop_queries_le_pow47 (h : MidHopPinnedSpec) :
    h.setupQueries + h.verifyQueries ≤ 2 ^ 47 := by
  obtain ⟨hw, -, hT, -, -, -⟩ := keyWith_check_of_imported h.hdec h.hsys h.hkc
  have hNT := fixedRootQueries_le_of_fixedTraceOk hT
  have hq := numQueries_lt_of_toPinnedSystem hw h.hsys
  change fixedRootQueries starkModel h.sys h.T +
    (fixedRootQueries starkModel h.sys h.T +
      ByteQueries.pinnedBatchQueries h.sys.fri.numQueries h.P.bounds.shards) ≤ 2 ^ 47
  rw [ByteQueries.pinnedBatchQueries_eq]
  have hmul : h.P.bounds.shards * (50721 + 6985 * h.sys.fri.numQueries) ≤
      2 ^ 16 * (50721 + 6985 * 2 ^ 16) := Nat.mul_le_mul h.hS (by omega)
  omega

private theorem aiurProfile_shards_le_local (k : Key) : (aiurProfile k).bounds.shards ≤ 2 ^ 16 := by
  unfold aiurProfile Ix.Cert.MultiStark.Pinned.aiurBounds
  cases Ix.Cert.MultiStark.Pinned.pinnedBuild k <;>
    simp [Ix.Cert.MultiStark.Pinned.aiurBoundsOf, Ix.Cert.MultiStark.Pinned.aiurSizeBounds,
      Ix.Cert.MultiStark.MAX_BATCH_SHARDS]

private theorem twoKey_queries_le_pow47
    {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Goldilocks} {sysA sysV : System Goldilocks Digest}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV) :
    (fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV) +
    max (nodeQueries (aiurProfile kA) (sysA.withFixedCommit default) TA)
        (nodeQueries (aiurProfile kV) (sysV.withFixedCommit default) TV) ≤ 2 ^ 47 := by
  obtain ⟨hwA, -, hTA, -, -, -⟩ := keyWith_check_of_imported hdecA hsA hchkA
  obtain ⟨hwV, -, hTV, -, -, -⟩ := keyWith_check_of_imported hdecV hsV hchkV
  have hSA := aiurProfile_shards_le_local kA
  have hSV := aiurProfile_shards_le_local kV
  have hNTA : fixedRootQueries starkModel (sysA.withFixedCommit default) TA ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTA
  have hNTV : fixedRootQueries starkModel (sysV.withFixedCommit default) TV ≤ 2 ^ 34 :=
    fixedRootQueries_le_of_fixedTraceOk hTV
  have hqA := numQueries_lt_of_toPinnedSystem hwA hsA
  have hqV := numQueries_lt_of_toPinnedSystem hwV hsV
  simp only [nodeQueries, ByteQueries.pinnedBatchQueries_eq]
  have hmulA : (aiurProfile kA).bounds.shards * (50721 + 6985 * sysA.fri.numQueries) ≤
      2 ^ 16 * (50721 + 6985 * 2 ^ 16) := Nat.mul_le_mul hSA (by omega)
  have hmulV : (aiurProfile kV).bounds.shards * (50721 + 6985 * sysV.fri.numQueries) ≤
      2 ^ 16 * (50721 + 6985 * 2 ^ 16) := Nat.mul_le_mul hSV (by omega)
  change _ + max (_ + (2304 + (aiurProfile kA).bounds.shards * (50721 + 6985 * sysA.fri.numQueries)))
                 (_ + (2304 + (aiurProfile kV).bounds.shards * (50721 + 6985 * sysV.fri.numQueries))) ≤ _
  omega

/-- Combined additive error bound of the `m` pinned intermediate hops and the inner two-key weak
aggregation subtree in `multiHop_relativized_extract_core` (zero `B ^ d`, `d`, or `N` factor). -/
noncomputable def multiHopMidInnerErr {m : ℕ}
    (NS_O NV_O : ℕ) (mid : Fin m → MidHopPinnedSpec) (NS_I ND_I Q : ℕ)
    (WM : Fin m → ℕ) (WI : Bool → ℕ) : ℝ :=
  (∑ i : Fin m,
    (((max NS_O (mid i).setupQueries + Q) + max NV_O (mid i).verifyQueries + WM i : ℕ) : ℝ) /
      2 ^ 124) +
  (((max NS_O NS_I + Q) + max NV_O ND_I + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123

/-- **Parametric `(m + 1)`-hop relativized-ROM extraction core (zero `ChildKnowledgeAfter`):**
given `m` checked `lb = 4` pinned intermediate hops `mid : Fin m → MidHopPinnedSpec`, a terminal
`ShippedNarrowHop` `hLast` (`lb = 4` or `lb = 5`, transparent or hiding `--stark-zk`), and two
deployed imported inner keys `(kA, kV)`, constructs the unified `RecSystem` on
`MultiHopExtractNode m` whose `.midHop i` runs the strong pinned verifier `midHopNodeVerifier` and
whose `.inner` runs `EntryGatedWeak.twoKeyEntryRecSystemWeak`, and proves—for every query- and
load-bounded adversary receiving ONLY the terminal verifying key and outputting ONLY the terminal
proof—both:
* the oracle-consistent `resolveTree` bound (`finalErr + multiHopMidInnerErr + 1 / 2 ^ 256`), and
* the logged-call `byteExperiment` bound (`finalErr + multiHopMidInnerErr`, zero unlogged loss),
with the named, adversary-independent extractor
`(RelativizedValid R, pruneLeaves (MultiHopExtractLeaf m kA kV) R.children)`. -/
theorem multiHop_relativized_extract_core
    {m : ℕ} (mid : Fin m → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin m → OuterHopPin)
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (idxA : ℕ) (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS_O := hLast.toCompressWrapNarrowHop.setupQueries
    let NV_O := hLast.toCompressWrapNarrowHop.verifyQueries
    let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    ∃ (pkg : ShippedFinalHopExtractPackage hLast)
      (vmMid : Fin m → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin m, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i))
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA' TA) (nodeQueries PA sysA' TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV' TV) (nodeQueries PV sysV' TV) vV),
      let vMid : Fin m → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin m → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
        (chInner : Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV
          proofMessagesBytes idxA hvA hvV chInner callsInner
        let R := multiHopUnifiedRecSystem pkg.spec pkg.hv vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf m kA kV) R.children
        MultiHopRelativized pkg.spec pkg.V vMid goodMid RInner chFinal chMid callsFinal callsMid →
        ∀ (HoldsInner : ByteNode → Prop) (WitnessedInner : ByteNode → List ByteNode → Prop),
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin m) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        AcceptedSound RInner (IsVmNode kA kV) HoldsInner WitnessedInner →
        ∀ (TreeFails : (Log ByteAns → MultiHopExtractNode m → Prop) →
            (Log ByteAns → MultiHopExtractNode m → List (MultiHopExtractNode m)) →
            MultiHopExtractNode m → ℕ → Log ByteAns → Prop) (D : ℕ),
        (∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode m),
          (∀ p n, p.length ≤ D → nodeAt ch l n₀ p = some n → RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → MultiHopExtractLeaf m kA kV n →
            MultiHopLiftHolds m HoldsInner n) →
          (∀ l' n, RelativizedValid R l' n → ¬ MultiHopExtractLeaf m kA kV n →
            MultiHopWitnessedRelOf hLast pins WitnessedInner n (ch l' n)) →
          (∀ l' n, MultiHopExtractLeaf m kA kV n → ch l' n = []) →
          ¬ TreeFails (RelativizedValid R) ch n₀ D l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ)
          (WM : Fin m → ℕ) (WI : Bool → ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          (∀ (i : Fin m) vk, (adv vk).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) vk, (adv vk).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray),
          let workFinal : ℝ := (((NS_O + Q) + NV_O + (if hLast.isTransparent then WO else 0) : ℕ) : ℝ)
          let tailErr : ℝ := multiHopMidInnerErr NS_O NV_O mid NS_I ND_I Q WM WI
          let root : Digest × A → MultiHopExtractNode m := fun p => .finalHop p.1 (output p.2)
          let E₀ := byteExperiment pkg.spec.verifyO
            (pkg.spec.setupO.bind fun ko => (adv (pkg.spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => pkg.spec.attemptO p.1 (output p.2))
          let pRes := prob (fun rl l' =>
              pkg.spec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) D G) ∧
              TreeFails (RelativizedValid R) ch (root rl.1.1) D rl.2)
            (resolveTree R D (fun r => root r.1) E₀) []
          let pLog := prob (fun r l =>
              pkg.spec.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (root r.1) D ∧
              TreeFails (RelativizedValid R) ch (root r.1) D l) E₀ []
          (hLast.isTransparent = true → pRes ≤ workFinal / 2 ^ 124 + tailErr + 1 / (2 : ℝ) ^ 256) ∧
          pRes ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          pRes ≤ workFinal / 2 ^ 123 + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          (hLast.isTransparent = true → pLog ≤ workFinal / 2 ^ 124 + tailErr) ∧
          pLog ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr ∧
          pLog ≤ workFinal / 2 ^ 123 + tailErr := by
  intro PA PV sysA' sysV' NS_O NV_O NS_I ND_I
  obtain ⟨pkg⟩ := shippedNarrowHop_toExtractPackage hLast
  choose _ _ vmMid hvMid _ hMidSetup using fun i : Fin m =>
    midHop_simKnowledgeSound_bits_124 (mid i) proofMessagesBytes s₀
  obtain ⟨-, vA, hvA, vV, hvV, -, hInnerSetup, hInnerLift⟩ :=
    Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak_sim_knowledge_bits_123
      hdecA hchkA hsA hdecV hchkV hsV s₀
  have hQ_O : NS_O + NV_O ≤ 2 ^ 47 := shippedNarrowHop_queries_le_pow47 hLast
  have hQ_I : NS_I + ND_I ≤ 2 ^ 47 := twoKey_queries_le_pow47 hdecA hchkA hsA hdecV hchkV hsV
  refine ⟨pkg, vmMid, hvMid, vA, hvA, vV, hvV, ?_⟩
  intro vMid goodMid chFinal chMid chInner callsFinal callsMid callsInner RInner R ch hRel
    HoldsInner WitnessedInner hFinalWit hMidWit hInnerAcc TreeFails D hNotFails
    A adv Q WO WM WI hQ hWO hWM hWI output workFinal tailErr root E₀ pRes pLog
  have hFinalOnlyEq :
      experiment (multiHopFinalOnlyRomVerifier m pkg.spec pkg.hv)
        (afterSetup pkg.spec.setupO (fun ko => adv (pkg.spec.vkBytesO ko))) root = E₀ := rfl
  have hQB_E₀ : E₀.QueryBound ((NS_O + Q) + NV_O) := by
    dsimp only [NS_O, NV_O]
    rw [← hFinalOnlyEq, ← pkg.setupQ_eq, ← pkg.verifyQ_eq]
    exact queryBound_experiment (multiHopFinalOnlyRomVerifier m pkg.spec pkg.hv)
      (queryBound_afterSetup pkg.spec.setupO_queryBound (fun ko => hQ (pkg.spec.vkBytesO ko))) root
  have hMidErr : ∀ i : Fin m,
      prob (fun _ l => BadLog (vMid i) (goodMid i) l) E₀ [] ≤
        (((max NS_O (mid i).setupQueries + Q) + max NV_O (mid i).verifyQueries + WM i : ℕ) : ℝ) /
          2 ^ 124 := by
    intro i
    have hQ_Mi := midHop_queries_le_pow47 (mid i)
    have hCost : E₀.QueryCost (mid i).load
        (NS_O * ((mid i).P.bounds.shards + 1) + WM i + NV_O * ((mid i).P.bounds.shards + 1)) := by
      dsimp only [NS_O, NV_O]
      rw [← hFinalOnlyEq, ← pkg.setupQ_eq, ← pkg.verifyQ_eq]
      exact queryCost_experiment_afterSetup (multiHopFinalOnlyRomVerifier m pkg.spec pkg.hv)
        pkg.spec.setupO_queryBound (mid i).load_le (fun ko => hWM i (pkg.spec.vkBytesO ko)) root
    exact hMidSetup i _ E₀ (max NS_O (mid i).setupQueries) (max NV_O (mid i).verifyQueries) Q (WM i)
      (by omega) (by omega) (hQB_E₀.mono (by omega))
      (hCost.mono (Nat.add_le_add
        (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left NS_O (mid i).setupQueries)) le_rfl)
        (Nat.mul_le_mul_right _ (le_max_left NV_O (mid i).verifyQueries))))
  have hInnerErr :
      prob (fun _ l => BadLog RInner.verifier RInner.Good l) E₀ [] ≤
        (((max NS_O NS_I + Q) + max NV_O ND_I + max (WI true) (WI false) : ℕ) : ℝ) / 2 ^ 123 := by
    refine (prob_mono (fun _ l ⟨n, hst, hng⟩ =>
      (hInnerLift idxA chInner callsInner).2 l n hst hng) E₀ []).trans ?_
    refine hInnerSetup _ E₀ (max NS_O NS_I) (max NV_O ND_I) Q WI
      (by exact Nat.add_le_add (le_max_right NS_O NS_I) (le_max_right NV_O ND_I))
      (by omega) (hQB_E₀.mono (by omega)) fun b => ?_
    have hCost : E₀.QueryCost (twoKeyLoad PA PV b)
        (NS_O * ((bif b then PA else PV).bounds.shards + 1) + WI b +
          NV_O * ((bif b then PA else PV).bounds.shards + 1)) := by
      dsimp only [NS_O, NV_O]
      rw [← hFinalOnlyEq, ← pkg.setupQ_eq, ← pkg.verifyQ_eq]
      exact queryCost_experiment_afterSetup (multiHopFinalOnlyRomVerifier m pkg.spec pkg.hv)
        pkg.spec.setupO_queryBound (fun x => transcriptLoad_le _ _ x)
        (fun ko => hWI b (pkg.spec.vkBytesO ko)) root
    exact hCost.mono (Nat.add_le_add
      (Nat.add_le_add (Nat.mul_le_mul_right _ (le_max_left NS_O NS_I)) le_rfl)
      (Nat.mul_le_mul_right _ (le_max_left NV_O ND_I)))
  have hOuterErr :
      prob (fun out l => pkg.spec.OuterAccepts out.1.1 (output out.1.2) l ∧
          ¬ pkg.spec.OuterStmt out.1.1 (output out.1.2)) E₀ [] ≤
        (if hLast.isTransparent then workFinal / 2 ^ 124
         else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte, workFinal]
      exact pkg.sound_124_of_transparent ht A adv Q WO hQ hWO output
    · have hf : hLast.isTransparent = false := Bool.eq_false_iff.mpr ht
      have h := pkg.sound_123_7 A adv Q WO hQ hWO output
      simp only [hf, Bool.false_eq_true, ↓reduceIte, workFinal] at h ⊢
      exact h
  obtain ⟨hbRes, hbLog⟩ := multiHop_relativized_extract_of_bounds pkg.hv hRel
    (multiHop_acceptedSound_of_layers pkg.hv hFinalWit hMidWit hInnerAcc)
    TreeFails D hNotFails id (fun ko => adv (pkg.spec.vkBytesO ko)) output
    (fun r l => pkg.spec.OuterAccepts r.1.1 (output r.1.2) l)
    (fun _ _ hout hOA => pkg.acc_implies_true adv output hout hOA)
    hOuterErr hMidErr hInnerErr
  have hbRes' : pRes ≤ (if hLast.isTransparent then workFinal / 2 ^ 124
      else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) + tailErr + 1 / (2 : ℝ) ^ 256 := by
    dsimp only [pRes, tailErr, multiHopMidInnerErr]
    exact hbRes.trans_eq (by ring)
  have hbLog' : pLog ≤ (if hLast.isTransparent then workFinal / 2 ^ 124
      else workFinal / (2 : ℝ) ^ (123.7 : ℝ)) + tailErr := by
    dsimp only [pLog, tailErr, multiHopMidInnerErr]
    exact hbLog.trans_eq (by ring)
  obtain ⟨h124_1237, h1237_123, -⟩ := outer_div_bits_chain (Nat.cast_nonneg _ : (0 : ℝ) ≤ workFinal)
  have hRes1237 : pRes ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte] at hbRes'; linarith
    · simp only [ht] at hbRes'; exact hbRes'
  have hLog1237 : pLog ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr := by
    by_cases ht : hLast.isTransparent = true
    · simp only [ht, ↓reduceIte] at hbLog'; linarith
    · simp only [ht] at hbLog'; exact hbLog'
  exact ⟨fun ht => by simpa [ht] using hbRes', hRes1237, by linarith,
         fun ht => by simpa [ht] using hbLog', hLog1237, by linarith⟩

/-- **4-hop (`compactFourHops = 3 + 1`) relativized-ROM extraction with `fixed_ixvm_aggr`
`AcceptedSound` discharged internally (zero `ChildKnowledgeAfter`):**
instantiates `multiHop_relativized_extract_core` at `m = 3` (matching hops 1–3 pinned `lb = 4` +
terminal hop 4 `hLast` at `lb = 4` or `lb = 5`), constructs the inner child selector via
`AcceptedSoundFixed.fixedWeakSelector`, discharges the inner `AcceptedSound` automatically via
`AcceptedSoundFixed.acceptedSound_aggrWitnessedRelFor_fixed_weak` (whose leaf clause is
`AcceptedSoundFixed.acceptedSound_fixed_weak.leaf`), and targets `PinnedMultiHopExtractedFails`
(matching `MultiHopExtractedFails` with `midVk i = (mid i).vkBytes`). -/
theorem fourHop_relativized_extract_fixed_ixvm_aggr
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin 3 → OuterHopPin)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Aiur.Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ bn, IsVmNode kA kV bn →
      Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV bn →
      CompiledIxVMLeafValidFullVSet hΩ kA kV idxV bn)
    (InnerFails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (hImp : ∀ chI n₀ d l,
      ¬ CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV chI n₀ d l →
      ¬ InnerFails chI n₀ d l)
    (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS_O := hLast.toCompressWrapNarrowHop.setupQueries
    let NV_O := hLast.toCompressWrapNarrowHop.verifyQueries
    let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    ∃ (pkg : ShippedFinalHopExtractPackage hLast)
      (vmMid : Fin 3 → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin 3, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i))
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA' TA) (nodeQueries PA sysA' TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV' TV) (nodeQueries PV sysV' TV) vV),
      let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
      let vMid : Fin 3 → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin 3 → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV
          proofMessagesBytes idxA hvA hvV sel.children callsInner
        let R := multiHopUnifiedRecSystem pkg.spec pkg.hv vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf 3 kA kV) R.children
        MultiHopRelativized pkg.spec pkg.V vMid goodMid RInner chFinal chMid callsFinal callsMid →
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin 3) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ)
          (WM : Fin 3 → ℕ) (WI : Bool → ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          (∀ (i : Fin 3) vk, (adv vk).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) vk, (adv vk).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray)
            (vkDig cb : Fin compactFourHops → ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) (d : ℕ),
          let workFinal : ℝ := (((NS_O + Q) + NV_O + (if hLast.isTransparent then WO else 0) : ℕ) : ℝ)
          let tailErr : ℝ := multiHopMidInnerErr NS_O NV_O mid NS_I ND_I Q WM WI
          let root : Digest × A → MultiHopExtractNode 3 := fun p => .finalHop p.1 (output p.2)
          let E₀ := byteExperiment pkg.spec.verifyO
            (pkg.spec.setupO.bind fun ko => (adv (pkg.spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => pkg.spec.attemptO p.1 (output p.2))
          let pRes := prob (fun rl l' =>
              pkg.spec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G) ∧
              PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
                claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
                InnerFails (RelativizedValid R) ch (root rl.1.1) d rl.2)
            (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) []
          let pLog := prob (fun r l =>
              pkg.spec.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (root r.1) (compactFourHops + d) ∧
              PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
                claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
                InnerFails (RelativizedValid R) ch (root r.1) d l) E₀ []
          (hLast.isTransparent = true → pRes ≤ workFinal / 2 ^ 124 + tailErr + 1 / (2 : ℝ) ^ 256) ∧
          pRes ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          pRes ≤ workFinal / 2 ^ 123 + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          (hLast.isTransparent = true → pLog ≤ workFinal / 2 ^ 124 + tailErr) ∧
          pLog ≤ workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr ∧
          pLog ≤ workFinal / 2 ^ 123 + tailErr := by
  obtain ⟨pkg, vmMid, hvMid, vA, hvA, vV, hvV, hcore⟩ :=
    multiHop_relativized_extract_core mid hLast pins P.decA hchkA hsA P.decV hchkV hsV idxA s₀
  refine ⟨pkg, vmMid, hvMid, vA, hvA, vV, hvV, ?_⟩
  intro sel vMid goodMid chFinal chMid callsFinal callsMid callsInner RInner R ch hRel
    hFinalWit hMidWit A adv Q WO WM WI hQ hWO hWM hWI output vkDig cb R_final d
  have hInnerAcc := acceptedSound_aggrWitnessedRelFor_fixed_weak preparedA hsrc hfind hvA hvV
    P hchkA hsA linkA hchkV hsV callsInner
  refine hcore chFinal chMid sel.children callsFinal callsMid callsInner hRel _ _
    hFinalWit hMidWit hInnerAcc
    (fun Valid' ch' n₀ _ l => PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins
      preparedA claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
      InnerFails Valid' ch' n₀ d l)
    ((3 + 1) + d) ?_ A adv Q WO WM WI hQ hWO hWM hWI output
  intro l n₀ hall hleaf hwit hprune
  cases n₀ with
  | finalHop ko cp =>
    refine not_pinnedMultiHopExtractedFails_of_valid hΩ hAggrKey hBindPins hImp hall ?_ ?_ hprune
    · intro l' n hv hL
      cases n with
      | finalHop _ _ => exact False.elim hL
      | midHop _ _ => exact False.elim hL
      | inner bn => exact hLeafSound bn hL (hleaf l' (.inner bn) hv hL)
    · intro l' n hv hnL
      exact (multiHopWitnessedRelOf_aggr_iff _ _ _ _ _ _ _ _ _).mp (hwit l' n hv hnL)
  | midHop _ _ => exact id
  | inner _ => exact id

/-- **4-hop (`compactFourHops = 3 + 1`) `FixedInnerWitnessed` variant:** calls
`AcceptedSoundFixed.acceptedSound_fixed_weak` directly on `fixedWeakSelector`, targeting any
`TreeFails` ruled out by `MultiHopWitnessedRelOf hLast pins (FixedInnerWitnessed …)`. -/
theorem fourHop_relativized_extract_fixed_ixvm_aggr_tree
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin 3 → OuterHopPin)
    {s : Aiur.Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : _root_.MultiStark.FixedIxvmKey.FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversal.StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let PA := aiurProfile kA
    let PV := aiurProfile kV
    let sysA' := sysA.withFixedCommit default
    let sysV' := sysV.withFixedCommit default
    let NS_O := hLast.toCompressWrapNarrowHop.setupQueries
    let NV_O := hLast.toCompressWrapNarrowHop.verifyQueries
    let NS_I := fixedRootQueries starkModel sysA' TA + fixedRootQueries starkModel sysV' TV
    let ND_I := max (nodeQueries PA sysA' TA) (nodeQueries PV sysV' TV)
    ∃ (pkg : ShippedFinalHopExtractPackage hLast)
      (vmMid : Fin 3 → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin 3, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i))
      (vA : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA' TA) (nodeQueries PA sysA' TA) vA)
      (vV : Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV' TV) (nodeQueries PV sysV' TV) vV),
      let sel := fixedWeakSelector hvA hvV P hchkA hsA linkA
      let vMid : Fin 3 → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin 3 → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV
          proofMessagesBytes idxA hvA hvV sel.children callsInner
        let R := multiHopUnifiedRecSystem pkg.spec pkg.hv vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf 3 kA kV) R.children
        MultiHopRelativized pkg.spec pkg.V vMid goodMid RInner chFinal chMid callsFinal callsMid →
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin 3) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        ∀ (TreeFails : (Log ByteAns → MultiHopExtractNode 3 → Prop) →
            (Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)) →
            MultiHopExtractNode 3 → ℕ → Log ByteAns → Prop) (d : ℕ),
        (∀ (l : Log ByteAns) (n₀ : MultiHopExtractNode 3),
          (∀ p n, p.length ≤ compactFourHops + d → nodeAt ch l n₀ p = some n →
            RelativizedValid R l n) →
          (∀ l' n, RelativizedValid R l' n → MultiHopExtractLeaf 3 kA kV n →
            MultiHopLiftHolds 3
              (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV) n) →
          (∀ l' n, RelativizedValid R l' n → ¬ MultiHopExtractLeaf 3 kA kV n →
            MultiHopWitnessedRelOf hLast pins (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) n
              (ch l' n)) →
          (∀ l' n, MultiHopExtractLeaf 3 kA kV n → ch l' n = []) →
          ¬ TreeFails (RelativizedValid R) ch n₀ (compactFourHops + d) l) →
        ∀ (A : Type) (adv : ByteArray → OracleComp ByteAns A) (Q WO : ℕ)
          (WM : Fin 3 → ℕ) (WI : Bool → ℕ),
          (∀ vk, (adv vk).QueryBound Q) →
          (∀ vk, (adv vk).QueryCost (transcriptLoad .v6Single 2) WO) →
          (∀ (i : Fin 3) vk, (adv vk).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) vk, (adv vk).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : A → ByteArray × ByteArray),
          let workFinal : ℝ := (((NS_O + Q) + NV_O + (if hLast.isTransparent then WO else 0) : ℕ) : ℝ)
          let tailErr : ℝ := multiHopMidInnerErr NS_O NV_O mid NS_I ND_I Q WM WI
          let root : Digest × A → MultiHopExtractNode 3 := fun p => .finalHop p.1 (output p.2)
          let E₀ := byteExperiment pkg.spec.verifyO
            (pkg.spec.setupO.bind fun ko => (adv (pkg.spec.vkBytesO ko)).bind fun a => .pure (ko, a))
            (fun p => pkg.spec.attemptO p.1 (output p.2))
          prob (fun rl l' =>
              pkg.spec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G) ∧
              TreeFails (RelativizedValid R) ch (root rl.1.1) (compactFourHops + d) rl.2)
            (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] ≤
            workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              pkg.spec.OuterAccepts r.1.1 (output r.1.2) l ∧
              ValidTreeCallsLogged R l (root r.1) (compactFourHops + d) ∧
              TreeFails (RelativizedValid R) ch (root r.1) (compactFourHops + d) l) E₀ [] ≤
            workFinal / (2 : ℝ) ^ (123.7 : ℝ) + tailErr := by
  obtain ⟨pkg, vmMid, hvMid, vA, hvA, vV, hvV, hcore⟩ :=
    multiHop_relativized_extract_core mid hLast pins P.decA hchkA hsA P.decV hchkV hsV idxA s₀
  refine ⟨pkg, vmMid, hvMid, vA, hvA, vV, hvV, ?_⟩
  intro sel vMid goodMid chFinal chMid callsFinal callsMid callsInner RInner R ch hRel
    hFinalWit hMidWit TreeFails d hNotFails A adv Q WO WM WI hQ hWO hWM hWI output
  have hres := hcore chFinal chMid sel.children callsFinal callsMid callsInner hRel _ _
    hFinalWit hMidWit
    (acceptedSound_fixed_weak hvA hvV P hchkA hsA linkA hchkV hsV callsInner)
    TreeFails (compactFourHops + d) hNotFails A adv Q WO WM WI hQ hWO hWM hWI output
  exact ⟨hres.2.1, hres.2.2.2.2.1⟩

/-! ## Section 7: Non-Vacuity Witnesses, Negative Controls, & Axiom Locks -/

/-- `multiHopFinalOnlyRomVerifier` unconditionally rejects every `.midHop` and `.inner` node. -/
theorem multiHopFinalOnly_rejects_midHop_and_inner (m : ℕ) {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (G : DomainSep.KeyedInput → Digest) (l : Log ByteAns) (i : Fin m) (bn : ByteNode) :
    (multiHopFinalOnlyRomVerifier m specFinal hvFinal).verdict G (.midHop i bn) = false ∧
      (multiHopFinalOnlyRomVerifier m specFinal hvFinal).verdict G (.inner bn) = false ∧
      ¬ Accepts (multiHopFinalOnlyRomVerifier m specFinal hvFinal) l (.midHop i bn) ∧
      ¬ Accepts (multiHopFinalOnlyRomVerifier m specFinal hvFinal) l (.inner bn) := by
  refine ⟨rfl, rfl, fun ⟨_, _, h⟩ => ?_, fun ⟨_, _, h⟩ => ?_⟩ <;> cases h

/-- `multiHopUnifiedRomVerifier` preserves exact acceptance on `.midHop i` and `.inner`. -/
theorem multiHopUnified_accepts_iff (m : ℕ) {AttO : Type}
    (specFinal : ThreeStageOuterSpec Digest AttO)
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    (hvFinal : ComputesByteVerifier VFinal specFinal.queryBoundVerifyO specFinal.verifyO)
    (vMid : Fin m → RomVerifier ByteAns ByteNode)
    (vInner : RomVerifier ByteAns ByteNode)
    (l : Log ByteAns) (i : Fin m) (bn : ByteNode) :
    (Accepts (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner) l (.midHop i bn) ↔
      Accepts (vMid i) l bn) ∧
    (Accepts (multiHopUnifiedRomVerifier m specFinal hvFinal vMid vInner) l (.inner bn) ↔
      Accepts vInner l bn) :=
  ⟨Iff.rfl, Iff.rfl⟩

/-- Negative control: `midHopNodeVerifier` rejects any node whose verifying key is outside the
`k₀` commitment family. -/
theorem midHopNodeVerifier_rejects_wrong_key {P : Profile} {k₀ : Key}
    {msgsOf : ByteArray → ByteArray} {sys : System Goldilocks Digest}
    {T : FixedTrace Goldilocks} {N : ℕ}
    {verifyM : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hv : ComputesByteVerifier (fixedCheckOf P k₀ sys T) N verifyM)
    {l : Log ByteAns} {bn : ByteNode} (hno : ∀ d : Digest, bn.1 ≠ encodeKey (keyWith k₀ d)) :
    ¬ Accepts (midHopNodeVerifier P k₀ msgsOf hv) l bn := by
  rintro ⟨G, -, hacc⟩
  have hgate : midHopGate P k₀ msgsOf bn = true :=
    (Bool.and_eq_true_iff.mp (show (fixedCheckOf P k₀ sys T G (familyAttempt k₀ bn) &&
      midHopGate P k₀ msgsOf bn) = true from hacc)).2
  obtain ⟨⟨d, hd⟩, -⟩ := midHopGate_eq_true_iff.mp hgate
  exact hno d hd

/-- Negative control: `twoKeyEntryRecSystemWeak` rejects any node outside both key families
(`familyIdx kA kV bn = none`). -/
theorem twoKeyEntryWeak_rejects_unknown_family {PA PV : Profile} {kA kV : Key}
    {msgsOf : ByteArray → ByteArray} {idxA : ℕ}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {NA NV : ℕ}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    (hvA : ComputesByteVerifier (fixedCheckWeakOf PA kA sysA TA) NA vA)
    (hvV : ComputesByteVerifier (fixedCheckWeakOf PV kV sysV TV) NV vV)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {l : Log ByteAns} {bn : ByteNode} (hnone : familyIdx kA kV bn = none) :
    ¬ Accepts (Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA
      hvA hvV children calls).verifier l bn := by
  intro hacc
  obtain ⟨G, -, hv⟩ := (accepts_recSystem_gate.mp hacc).1
  simp only [twoKeyRecSystemWeak, twoKeyVerifierWeak, RomVerifier.dispatch, hnone] at hv
  cases hv

private def toyQuery : DomainSep.KeyedInput := DomainSep.plainInput ByteArray.empty

private def toyValidTag : ByteArray := ByteArray.mk #[1]
private def toyLeafTag : ByteArray := ByteArray.mk #[2]
private def toyBadTag : ByteArray := ByteArray.empty

private noncomputable def toyFinalVerdict (G : DomainSep.KeyedInput → Digest)
    (cp : ByteArray × ByteArray) : Bool :=
  @decide (cp.1 = toyValidTag ∧ cp.2 = (G toyQuery).toBytes) (Classical.propDecidable _)

private noncomputable def toyFinalVerifyM (cp : ByteArray × ByteArray) : OracleComp ByteAns Bool :=
  (query toyQuery).bind fun d =>
    .pure (@decide (cp.1 = toyValidTag ∧ cp.2 = d.toBytes) (Classical.propDecidable _))

private noncomputable def toyFinalSpec : ThreeStageOuterSpec Digest (ByteArray × ByteArray) where
  setupO := .pure default
  queryBoundSetupO := 0
  setupO_queryBound := trivial
  vkBytesO _ := ByteArray.empty
  attemptO _ cp := cp
  verifyO := toyFinalVerifyM
  queryBoundVerifyO := 1
  verifyO_queryBound _ := fun _ => trivial
  OuterAccepts _ cp l :=
    ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
      toyFinalVerdict G cp = true
  outerAccepts_dlookup _ _ _ _ _ hEq := by
    constructor <;> rintro ⟨G, hG, hv⟩ <;> refine ⟨G, fun x y hxy => hG x y ?_, hv⟩
    · exact (hEq x).trans hxy
    · exact (hEq x).symm.trans hxy
  outerAccepts_prefix_anti hpre := fun ⟨G, hG, hv⟩ =>
    ⟨G, fun x y hxy => hG x y (dlookup_of_prefix hxy hpre), hv⟩
  OuterStmt _ cp := cp.1 = toyValidTag

private theorem toyFinalHV : ComputesByteVerifier toyFinalVerdict 1 toyFinalVerifyM where
  run_eq _ _ := rfl
  queryBound _ := fun _ => trivial

private noncomputable def toyMidVerifier : RomVerifier ByteAns ByteNode where
  verdict G bn :=
    @decide (bn.1 = toyValidTag ∧ bn.2.1 = (G toyQuery).toBytes) (Classical.propDecidable _)
  verifyM bn :=
    (query toyQuery).bind fun d =>
      .pure (@decide (bn.1 = toyValidTag ∧ bn.2.1 = d.toBytes) (Classical.propDecidable _))
  queries := 1
  run_eq _ _ := rfl
  queryBound _ := fun _ => trivial

private noncomputable def toyInnerVerifier : RomVerifier ByteAns ByteNode where
  verdict G bn :=
    @decide ((bn.1 = toyValidTag ∨ bn.1 = toyLeafTag) ∧ bn.2.1 = (G toyQuery).toBytes)
      (Classical.propDecidable _)
  verifyM bn :=
    (query toyQuery).bind fun d =>
      .pure (@decide ((bn.1 = toyValidTag ∨ bn.1 = toyLeafTag) ∧ bn.2.1 = d.toBytes)
        (Classical.propDecidable _))
  queries := 1
  run_eq _ _ := rfl
  queryBound _ := fun _ => trivial

private theorem toyDigest_toBytes_inj {a b : Digest} (h : a.toBytes = b.toBytes) : a = b :=
  DomainSep.digest_toBytes_injective h

private noncomputable def toyDigestOf (b : ByteArray) : Digest :=
  @dite _ (∃ d : Digest, b = d.toBytes) (Classical.propDecidable _)
    (fun h => h.choose) (fun _ => default)

private theorem toyDigestOf_toBytes (d : Digest) : toyDigestOf d.toBytes = d := by
  unfold toyDigestOf
  have hex : ∃ d' : Digest, d.toBytes = d'.toBytes := ⟨d, rfl⟩
  rw [dite_eq_left hex]
  exact toyDigest_toBytes_inj hex.choose_spec.symm

private noncomputable def toyInnerSystem : RecSystem ByteAns ByteNode where
  verifier := toyInnerVerifier
  Good l bn := (bn.1 = toyValidTag ∨ bn.1 = toyLeafTag) ∧
    ∃ d : Digest, l.dlookup toyQuery = some d ∧ bn.2.1 = d.toBytes
  children _ bn := if bn.1 = toyValidTag then [(toyLeafTag, bn.2.1, ByteArray.empty)] else []
  calls _ bn _ := [⟨toyQuery, toyDigestOf bn.2.1⟩]

private theorem toyQuery_lookup_true {l : Log ByteAns} {d : Digest} {P : Digest → Prop}
    (hx : l.dlookup toyQuery = some d) (hP : P d) :
    Outcome ((query toyQuery).bind fun d' => .pure (@decide (P d') (Classical.propDecidable _)))
      l true l := by
  refine outcome_bind.mpr ⟨d, l, ?_, ?_⟩
  · exact (outcome_queryBind_of_lookup hx _ _ _).mpr ⟨rfl, rfl⟩
  · exact ⟨(@decide_eq_true _ (Classical.propDecidable _) hP).symm, rfl⟩

private theorem toyQuery_lookup_elim {l : Log ByteAns} {d : Digest} {P : Digest → Prop}
    (hx : l.dlookup toyQuery = some d)
    (h : Outcome ((query toyQuery).bind fun d' => .pure (@decide (P d') (Classical.propDecidable _)))
      l true l) : P d := by
  obtain ⟨d', l₁, hq, hp⟩ := outcome_bind.mp h
  have hq' := (outcome_queryBind_of_lookup hx _ _ _).mp hq
  obtain ⟨rfl, rfl⟩ := outcome_pure.mp hq'
  obtain ⟨hdec, -⟩ := outcome_pure.mp hp
  exact @of_decide_eq_true _ (Classical.propDecidable _) hdec.symm

private theorem toyQuery_lookup_singleton {d₀ : Digest} {x : DomainSep.KeyedInput} {y : ByteAns x}
    (hxy : ([(⟨toyQuery, d₀⟩ : Sigma ByteAns)]).dlookup x = some y) :
    x = toyQuery ∧ y = d₀ := by
  simp [List.dlookup] at hxy
  exact ⟨hxy.1.symm, hxy.2.symm⟩

private theorem toyQuery_fresh_absurd {l : Log ByteAns} {P : Digest → Prop}
    (hx : l.dlookup toyQuery = none)
    (h : Outcome ((query toyQuery).bind fun d => .pure (@decide (P d) (Classical.propDecidable _)))
      l true l) : False := by
  obtain ⟨_, hy⟩ := (outcome_queryBind_of_fresh hx _ _ _).mp h
  have hlen := hy.prefix.length_le
  simp at hlen

/-- **Concrete 4-hop (`compactFourHops = 4`, `m = 3`) non-vacuity witness & negative control:**
constructs an oracle-querying 4-hop system over `ByteAns` and proves that:
1. `multiHopUnifiedRomVerifier` accepts every valid `.midHop i` (`i : Fin 3`) and valid `.inner`
   node (with zero-fresh-query `Outcome`), whereas `multiHopFinalOnlyRomVerifier` rejects all of
   them (`verdict = false` and `¬ Accepts`);
2. `multiHopUnifiedRomVerifier` rejects invalid `.midHop i` and `.inner` nodes (`verdict = false`
   and `¬ Accepts`);
3. all hypotheses of `multiHop_relativized_extract_of_bounds` hold with an honest 1-query adversary
   achieving `prob (OuterAccepts ∧ ValidTreeOracleConsistent) = 1`, oracle-consistent failure bound
   `≤ 1 / 2 ^ 256 < 1`, and logged failure bound `≤ 0`. -/
theorem fourHopUnified_nonvacuous_and_negative_control (d : ℕ) :
    let vUni := multiHopUnifiedRomVerifier 3 toyFinalSpec toyFinalHV
      (fun _ => toyMidVerifier) toyInnerVerifier
    let vOnly := multiHopFinalOnlyRomVerifier 3 toyFinalSpec toyFinalHV
    let chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode :=
      fun _ _ cp => [(toyValidTag, cp.2, ByteArray.empty)]
    let chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode :=
      fun _ _ bn => [(toyValidTag, bn.2.1, ByteArray.empty)]
    let callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns :=
      fun _ _ cp _ => [⟨toyQuery, toyDigestOf cp.2⟩]
    let callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns :=
      fun _ _ bn _ => [⟨toyQuery, toyDigestOf bn.2.1⟩]
    let R := multiHopUnifiedRecSystem toyFinalSpec toyFinalHV (fun _ => toyMidVerifier)
      (fun _ l bn => bn.1 = toyValidTag ∧ ∃ d₀ : Digest, l.dlookup toyQuery = some d₀ ∧
        bn.2.1 = d₀.toBytes)
      toyInnerSystem chFinal chMid callsFinal callsMid
    let Leaf : MultiHopExtractNode 3 → Prop := fun n =>
      match n with | .inner bn => bn.1 = toyLeafTag | _ => False
    let ch := pruneLeaves Leaf R.children
    let TreeFails : (Log ByteAns → MultiHopExtractNode 3 → Prop) →
        (Log ByteAns → MultiHopExtractNode 3 → List (MultiHopExtractNode 3)) →
        MultiHopExtractNode 3 → ℕ → Log ByteAns → Prop :=
      fun _ ch' n₀ D' l => ∃ p m, p.length ≤ D' ∧ nodeAt ch' l n₀ p = some m ∧ Leaf m ∧
        match m with | .inner bn => bn.1 ≠ toyLeafTag | _ => True
    let adv : Digest → OracleComp ByteAns Digest := fun _ => query toyQuery
    let output : Digest → ByteArray × ByteArray := fun d₀ => (toyValidTag, d₀.toBytes)
    let root : Digest × Digest → MultiHopExtractNode 3 := fun p => .finalHop p.1 (output p.2)
    let E₀ := experiment R.verifier (afterSetup toyFinalSpec.setupO adv) root
    (∀ (i : Fin 3) (G : DomainSep.KeyedInput → Digest),
      let bnOk : ByteNode := (toyValidTag, (G toyQuery).toBytes, ByteArray.empty)
      let bnBad : ByteNode := (toyBadTag, ByteArray.empty, ByteArray.empty)
      let l : Log ByteAns := [⟨toyQuery, G toyQuery⟩]
      vUni.verdict G (.midHop i bnOk) = true ∧
      Outcome (vUni.verifyM (.midHop i bnOk)) l true l ∧
      vUni.verdict G (.inner bnOk) = true ∧
      Outcome (vUni.verifyM (.inner bnOk)) l true l ∧
      vOnly.verdict G (.midHop i bnOk) = false ∧
      ¬ Accepts vOnly l (.midHop i bnOk) ∧
      vOnly.verdict G (.inner bnOk) = false ∧
      ¬ Accepts vOnly l (.inner bnOk) ∧
      vUni.verdict G (.midHop i bnBad) = false ∧
      ¬ Accepts vUni l (.midHop i bnBad) ∧
      vUni.verdict G (.inner bnBad) = false ∧
      ¬ Accepts vUni l (.inner bnBad)) ∧
    prob (fun rl l' =>
        toyFinalSpec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G)
      (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] = 1 ∧
    prob (fun rl l' =>
        toyFinalSpec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G) ∧
        TreeFails (RelativizedValid R) ch (root rl.1.1) (compactFourHops + d) rl.2)
      (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] ≤ 1 / (2 : ℝ) ^ 256 ∧
    (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
    prob (fun r l =>
        toyFinalSpec.OuterAccepts r.1.1 (output r.1.2) l ∧
        ValidTreeCallsLogged R l (root r.1) (compactFourHops + d) ∧
        TreeFails (RelativizedValid R) ch (root r.1) (compactFourHops + d) l) E₀ [] ≤ 0 := by
  intro vUni vOnly chFinal chMid callsFinal callsMid R Leaf ch TreeFails adv output root E₀
  have hNe : toyBadTag ≠ toyValidTag := by decide
  have hNeLeaf : toyBadTag ≠ toyLeafTag := by decide
  have hSep : ∀ (i : Fin 3) (G : DomainSep.KeyedInput → Digest),
      let bnOk : ByteNode := (toyValidTag, (G toyQuery).toBytes, ByteArray.empty)
      let bnBad : ByteNode := (toyBadTag, ByteArray.empty, ByteArray.empty)
      let l : Log ByteAns := [⟨toyQuery, G toyQuery⟩]
      vUni.verdict G (.midHop i bnOk) = true ∧
      Outcome (vUni.verifyM (.midHop i bnOk)) l true l ∧
      vUni.verdict G (.inner bnOk) = true ∧
      Outcome (vUni.verifyM (.inner bnOk)) l true l ∧
      vOnly.verdict G (.midHop i bnOk) = false ∧
      ¬ Accepts vOnly l (.midHop i bnOk) ∧
      vOnly.verdict G (.inner bnOk) = false ∧
      ¬ Accepts vOnly l (.inner bnOk) ∧
      vUni.verdict G (.midHop i bnBad) = false ∧
      ¬ Accepts vUni l (.midHop i bnBad) ∧
      vUni.verdict G (.inner bnBad) = false ∧
      ¬ Accepts vUni l (.inner bnBad) := by
    intro i G bnOk bnBad l
    have hdl : l.dlookup toyQuery = some (G toyQuery) := by simp [l]
    have hMidOk : Outcome (toyMidVerifier.verifyM bnOk) l true l :=
      toyQuery_lookup_true hdl ⟨rfl, rfl⟩
    have hInOk : Outcome (toyInnerVerifier.verifyM bnOk) l true l :=
      toyQuery_lookup_true hdl ⟨Or.inl rfl, rfl⟩
    have hMidBad : ∀ G', toyMidVerifier.verdict G' bnBad = false := fun _ =>
      @decide_eq_false _ (Classical.propDecidable _) (fun h => hNe h.1)
    have hInBad : ∀ G', toyInnerVerifier.verdict G' bnBad = false := fun _ =>
      @decide_eq_false _ (Classical.propDecidable _)
        (fun h => h.1.elim hNe hNeLeaf)
    refine ⟨@decide_eq_true _ (Classical.propDecidable _) ⟨rfl, rfl⟩,
      hMidOk,
      @decide_eq_true _ (Classical.propDecidable _) ⟨Or.inl rfl, rfl⟩,
      hInOk, rfl, ?_, rfl, ?_, hMidBad G, ?_, hInBad G, ?_⟩
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨_, _, h⟩; cases h
    · rintro ⟨G', _, h⟩
      change toyMidVerifier.verdict G' bnBad = true at h
      rw [hMidBad G'] at h; cases h
    · rintro ⟨G', _, h⟩
      change toyInnerVerifier.verdict G' bnBad = true at h
      rw [hInBad G'] at h; cases h
  have hRel : MultiHopRelativized toyFinalSpec toyFinalVerdict (fun _ => toyMidVerifier)
      (fun _ l bn => bn.1 = toyValidTag ∧ ∃ d₀ : Digest, l.dlookup toyQuery = some d₀ ∧
        bn.2.1 = d₀.toBytes)
      toyInnerSystem chFinal chMid callsFinal callsMid := by
    refine ⟨?_, ?_, ⟨?_⟩⟩
    · intro l _ cp hAcc _ c hc hlog
      obtain ⟨G, -, hv⟩ := hAcc
      have hcp := @of_decide_eq_true _ (Classical.propDecidable _) hv
      change cp.1 = toyValidTag ∧ cp.2 = (G toyQuery).toBytes at hcp
      obtain rfl := List.mem_singleton.mp hc
      have hx : l.dlookup toyQuery = some (G toyQuery) := by
        have h1 := hlog toyQuery (toyDigestOf cp.2) (by simp [callsFinal])
        rwa [hcp.2, toyDigestOf_toBytes] at h1
      exact toyQuery_lookup_true hx ⟨rfl, hcp.2⟩
    · intro i l bn _ ⟨_, d₀, hx, hcb⟩ c hc _
      obtain rfl := List.mem_singleton.mp hc
      rcases i with ⟨iv, hlt⟩
      cases iv with
      | zero => exact toyQuery_lookup_true hx ⟨Or.inl rfl, hcb⟩
      | succ j => exact toyQuery_lookup_true hx ⟨rfl, hcb⟩
    · intro l bn _ ⟨_, d₀, hx, hcb⟩ c hc _
      simp only [toyInnerSystem] at hc
      split at hc
      · obtain rfl := List.mem_singleton.mp hc
        exact toyQuery_lookup_true hx ⟨Or.inr rfl, hcb⟩
      · cases hc
  have hAcc : AcceptedSound R Leaf (fun _ => True) (fun _ _ => True) :=
    ⟨fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => trivial⟩
  have hNodeDigest : ∀ (d₀ : Digest) (l : Log ByteAns) (p : List ℕ) (n : MultiHopExtractNode 3),
      nodeAt R.children l (.finalHop default (toyValidTag, d₀.toBytes)) p = some n →
      match n with
      | .finalHop _ cp => cp.2 = d₀.toBytes
      | .midHop _ bn => bn.2.1 = d₀.toBytes
      | .inner bn => bn.2.1 = d₀.toBytes := by
    intro d₀ l p
    induction p using List.reverseRecOn with
    | nil =>
      intro n hn
      simp only [nodeAt, Option.some.injEq] at hn
      subst hn
      rfl
    | append_singleton q j ih =>
      intro n hn
      obtain ⟨u, hu, hmem⟩ := nodeAt_snoc hn
      have hiu := ih u hu
      cases u with
      | finalHop ko cp =>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
        obtain rfl := List.mem_singleton.mp hc'
        exact hiu
      | midHop i bn =>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
        obtain rfl := List.mem_singleton.mp hc'
        rcases i with ⟨iv, hlt⟩
        cases iv <;> exact hiu
      | inner bn =>
        obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hmem
        simp only [toyInnerSystem] at hc'
        split at hc'
        · obtain rfl := List.mem_singleton.mp hc'; exact hiu
        · cases hc'
  have hProb1 : prob (fun rl l' =>
        toyFinalSpec.OuterAccepts rl.1.1.1 (output rl.1.1.2) rl.2 ∧
        ∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G)
      (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) [] = 1 := by
    refine prob_eq_one_of_outcome fun ⟨r, l⟩ l' hout => ?_
    obtain ⟨hr, ⟨_, hpost⟩⟩ := outcome_resolveWith hout
    obtain ⟨⟨ko, d₀⟩, l₁, hAdv, hRest⟩ := outcome_bind.mp hr
    obtain ⟨ko', l₀, hSet, hA2⟩ := outcome_bind.mp hAdv
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hSet
    obtain ⟨d₁, l₂, hQ, hAp⟩ := outcome_bind.mp hA2
    obtain ⟨hpair, rfl⟩ := outcome_pure.mp hAp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    obtain ⟨b, l₃, hV, hVp⟩ := outcome_bind.mp hRest
    obtain ⟨rfl, rfl⟩ := outcome_pure.mp hVp
    have hdl₁ : l₁.dlookup toyQuery = some d₀ := hQ.dlookup_query
    have hdl : l.dlookup toyQuery = some d₀ := dlookup_of_prefix hdl₁ hV.prefix
    have hdl' : l'.dlookup toyQuery = some d₀ := dlookup_of_prefix hdl hpost.prefix
    refine ⟨⟨l.toFun fun _ => default, fun _ _ hx => Log.toFun_of_dlookup _ hx, ?_⟩,
      l'.toFun fun _ => default, fun _ _ hx => Log.toFun_of_dlookup _ hx, ?_⟩
    · refine @decide_eq_true _ (Classical.propDecidable _) ⟨rfl, ?_⟩
      simp [output, Log.toFun_of_dlookup _ hdl]
    · intro p u _ hu _ c hc x y hxy
      have hdu := hNodeDigest d₀ l p u hu
      cases u with
      | finalHop ko cp =>
        obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
        dsimp only [R, multiHopUnifiedRecSystem] at hxy
        rw [unified_calls_finalChildNode] at hxy
        simp only [callsFinal, hdu, toyDigestOf_toBytes] at hxy
        obtain ⟨rfl, rfl⟩ := toyQuery_lookup_singleton hxy
        exact Log.toFun_of_dlookup _ hdl'
      | midHop i bn =>
        obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
        dsimp only [R, multiHopUnifiedRecSystem] at hxy
        rw [unified_calls_midChildNode] at hxy
        simp only [callsMid, hdu, toyDigestOf_toBytes] at hxy
        obtain ⟨rfl, rfl⟩ := toyQuery_lookup_singleton hxy
        exact Log.toFun_of_dlookup _ hdl'
      | inner bn =>
        obtain ⟨c', -, rfl⟩ := List.mem_map.mp hc
        dsimp only [R, multiHopUnifiedRecSystem, multiHopUnifiedCalls, toyInnerSystem] at hxy
        rw [hdu, toyDigestOf_toBytes] at hxy
        obtain ⟨rfl, rfl⟩ := toyQuery_lookup_singleton hxy
        exact Log.toFun_of_dlookup _ hdl'
  obtain ⟨hbRes, hbLog⟩ := multiHop_relativized_extract_of_bounds (m := 3)
    (specFinal := toyFinalSpec) toyFinalHV (vMid := fun _ => toyMidVerifier)
    (goodMid := fun _ l bn => bn.1 = toyValidTag ∧ ∃ d₀ : Digest, l.dlookup toyQuery = some d₀ ∧
      bn.2.1 = d₀.toBytes)
    (RInner := toyInnerSystem) (chFinal := chFinal) (chMid := chMid)
    (callsFinal := callsFinal) (callsMid := callsMid)
    hRel hAcc TreeFails (compactFourHops + d)
    (by
      intro _ _ _ _ _ _ _ _ hF
      obtain ⟨_, m', _, _, hL, hBad⟩ := hF
      cases m' with
      | finalHop _ _ => exact hL
      | midHop _ _ => exact hL
      | inner bn => exact hBad hL)
    id adv output
    (fun r l => toyFinalSpec.OuterAccepts r.1.1 (output r.1.2) l)
    (finalErr := 0) (midErr := fun _ => 0) (innerErr := 0)
    (fun r l hout ⟨G, hG, hv⟩ => by
      obtain ⟨a, _, -, h1⟩ := outcome_bind.mp hout
      obtain ⟨b, _, hV, h2⟩ := outcome_bind.mp h1
      obtain ⟨rfl, rfl⟩ := outcome_pure.mp h2
      have hrun := hV.run_eq hG
      exact hrun.symm.trans hv)
    ((prob_eq_zero_of_outcome fun _ _ _ ⟨_, hng⟩ => hng rfl).le)
    (fun _ => (prob_eq_zero_of_outcome fun _ l _ ⟨bn, hst, hng⟩ => by
      cases hx : l.dlookup toyQuery with
      | none => exact toyQuery_fresh_absurd hx hst
      | some d₀ =>
        have hok := toyQuery_lookup_elim hx hst
        exact hng ⟨hok.1, d₀, hx, hok.2⟩).le)
    ((prob_eq_zero_of_outcome fun _ l _ ⟨bn, hst, hng⟩ => by
      cases hx : l.dlookup toyQuery with
      | none => exact toyQuery_fresh_absurd hx hst
      | some d₀ =>
        have hok := toyQuery_lookup_elim hx hst
        exact hng ⟨hok.1, d₀, hx, hok.2⟩).le)
  simp only [Finset.sum_const_zero, add_zero, zero_add] at hbRes hbLog
  exact ⟨hSep, hProb1, hbRes, by norm_num, hbLog⟩

/-! ## Axiom locks -/

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.multiHop_relativized_extract_of_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHop_relativized_extract_of_bounds

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.midHop_strong_of_outerHopWireBridge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms midHop_strong_of_outerHopWireBridge

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.stagedMidHops_badLog_le_ep1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms stagedMidHops_badLog_le_ep1

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.dependentTwoKeyWeak_badLog_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms dependentTwoKeyWeak_badLog_le

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.multiHop_relativized_extract_core' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms multiHop_relativized_extract_core

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.fourHop_relativized_extract_fixed_ixvm_aggr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourHop_relativized_extract_fixed_ixvm_aggr

/-- info: 'Refine.EndToEnd.MultiHopRelExtract.fourHopUnified_nonvacuous_and_negative_control' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fourHopUnified_nonvacuous_and_negative_control

end Refine.EndToEnd.MultiHopRelExtract
