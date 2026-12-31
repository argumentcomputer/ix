import Ix.Cert.Aggr.FixedCheckM
import Ix.Cert.Aggr.RelativizedRomSetup
import Ix.Cert.Aggr.ClaimMeaning
import Ix.Cert.Aggr.EntryGatedWeak
import IxCCAiur.Compression.Refine.EndToEnd.AcceptedSoundFixed
import IxCCAiur.Compression.Refine.EndToEnd.AcceptedSoundGeneric
import IxCCAiur.Compression.Refine.EndToEnd.CompiledIxVMAggrE2E
import IxCCAiur.Compression.Refine.Aggr.FixedTraversalRel
import IxCCAiur.Compression.Refine.AggrFidelity
import IxCCAiur.Compression.WireBridge.FixedAggrLink

/-! # Post-Setup Relativized-ROM Aggregation Capstone (`Refine.EndToEnd.RelativizedAggrCapstone`)

Assembles the `ChildKnowledgeAfter`-free, 123-bit, depth-independent post-setup relativized-ROM
aggregation capstones over the concrete sequential oracle verifier
`Ix.Cert.Aggr.FixedCheckM.twoKeyEntryRecSystemWeakM` (backed directly by
`computesByteVerifier_fixedCheckWeakM`, with no existential `Classical.choose` verifier witness
and no depth, branching-factor, or tree-size loss in the soundness error).

## Main components

1. **Concrete `twoKeyEntryRecSystemWeakM` alignment & `AcceptedSound` adapters:**
   - Definitional-equality lemmas aligning `Ix.Cert.Aggr.FixedCheckM.twoKeyEntryRecSystemWeakM`
     with `(Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyRecSystemWeak ...).gate (aggrEntryGate kA kV idxA)`,
     `Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak`, and
     `Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak`.
   - Concrete weak selectors `fixedWeakSelectorM` and `genericWeakSelectorM` and their
     `AcceptedSound` adapters (`acceptedSound_fixed_weakM`, `acceptedSound_fixed_weakM_retained`,
     `acceptedSound_fixed_weakM_vmChildStatement`, `acceptedSound_fixed_weakM_compiledCap`,
     `acceptedSound_generic_weakM`, `acceptedSound_generic_weakM_vmChildStatement`,
     `acceptedSound_generic_weakM_compiledCap`).
   - `fixedWeakReadRel`: lifts `fixedWeakSelectorM`'s `StepMap` into
     `Refine.Aggr.FixedTraversalRel.StepMapRel` under `StaticPolicyRel`.
2. **`RelativizedAggrObligation` & 123-bit relativized-ROM PCD capstones:**
   - `RelativizedAggrObligation`: bundles the `RelativizedAfter` premise, setup-indexed (or
     constant via `.ofConst`) edge call tables, and pinned key-check proofs so downstream
     relativized-oracle proofs instantiate the full capstone in one step.
   - `fixed_aggr_relativizedAfter_pcd_bits_123` / `fixed_aggr_relativizedAfter_pcd_logged_bits_123`
     and `generic_aggr_relativizedAfter_pcd_bits_123` /
     `generic_aggr_relativizedAfter_pcd_logged_bits_123` (plus `_of_obligation` wrappers).
   - `fixed_aggr_relativizedAfter_rootChecks_adapter` and
     `fixed_aggr_relativizedAfter_fromCompiled_adapter`: connect
     `WireBridge.FixedAggrLink.fixedAggrLink_of_rootChecks` (the 8-conjunct `root-checks`
     Boolean) and `fixedAggrLink_fromCompiled` directly into the fixed-key capstone.
3. **144-byte `allowed` blob alignment, `ClaimMeaning` bridge, & backend non-mixing:**
   - `allowedParamsOfStatic` and `staticPolicy_encodeAllowed`: prove that every 144-byte
     `StaticPolicy` blob equals `Ix.Cert.Aggr.encodeAllowed rootAllowed` byte-for-byte and
     round-trips through `Ix.Cert.Aggr.decodeAllowed`.
   - `allowedTreeOfTreeRel` and `allowedTree_of_fixedNodeAt`: lift extracted `TreeRel` and
     depth-bounded `sel.children` trees into valid `Ix.Cert.Aggr.AllowedAggrTree`s.
   - `fixed_aggr_relativizedAfter_no_mixed_backends` (and `_logged` twin) and
     `fixed_aggr_no_mixed_distinct_backends`: invoke
     `Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed` and
     `Ix.Cert.Aggr.aggr_no_mixed_backends_of_distinct_leaves` to show that every `kind = 1` node
     carries `encodeAllowed rootAllowed` and every `kind = 0` leaf is pinned to
     `rootAllowed.ixvmVkDigest` (ruling out mixed IxVM-A / IxVM-C trees), or return a concrete
     `Address.b2m16Pure` collision.
   - `fixedTraversal_aggrClaimMeaning_of_joinTree` and
     `fixedTraversal_condExtension_of_joinTree{,_closed}`: lift `FixedTraversalRel` join trees
     into `Ix.Cert.Aggr.AggrClaimMeaning` across all 11 `Aggr.ValidatorMode`s.
4. **19-shape `TreeRel` / `AggrDerivation19` & `VSet.{u}` / `no-False` PCD capstones:**
   - `fixed_aggr_relativizedAfter_tree19_sound_bits_123`,
     `fixed_aggr_relativizedAfter_tree19_sound_logged_bits_123`,
     `fixed_aggr_relativizedAfter_tree19_linked_sound_bits_123`, and
     `fixed_aggr_relativizedAfter_tree19_linked_sound_logged_bits_123`: combine `twoKeyEntryWeakM_relativized_pcd_afterSetup{,_logged}_bits_123`
     with `FixedTraversalRel.extract_tree_rel`,
     `fixedTraversal_aggrDerivation19_sound_deterministic` (and `_linked`), and
     `Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`, keeping `Collision64` and `NoZeroMerkleOn`
     escapes explicit.
   - `fixed_aggr_relativizedAfter_vset_no_False_bits_123`,
     `fixed_aggr_relativizedAfter_sharded_topoOrdered_vset_bits_123` (and `_logged` twins), and
     `generic_aggr_relativizedAfter_vset_no_False_bits_123`: take a named
     `hLeafSound` hypothesis directly matching `CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_*`
     (including `CompiledIxVMOuterExtractAuto.compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto`)
     with explicit `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}`.
5. **Non-vacuity witnesses, negative controls, & axiom guards:**
   - `relativizedAfter_and_nonMixing_nonvacuous`, `not_mixed_ixvmA_ixvmC_without_collision`,
     `not_mixed_ixvmA_ixvmC_concrete`, `not_accepts_twoKeyEntryWeakM_of_checkEntry_false`, and inline
     `#guard_msgs (whitespace := lax) in #print axioms` locks.

## Matching circuit loosenesses mirrored from `MultiStark::Aggregation`

Inherited unchanged from `MultiStark/MultiStark/Modules/Aggregation.lean`, `AggregatePure`, and
`Refine.Aggr.FixedTraversalRel`; callers discharging `FixedTraversalRel.FixedLeafProps` must
account for these four unchecked edge cases in the deployed circuit:

1. **`aggr_binding_class` and `aggr_binding_eq_addr`:** both read `_version` without checking
   its value and discard the remaining stream without asserting `Nil` (trailing bytes are
   unchecked; `aggr_binding_eq_addr` also leaves `count` unconstrained and stops at role `8`).
2. **`aggr_verify_eq_check_record`:** checks `safety = fbits[0] + 2 * fbits[1] = 1` and
   `kind = fbits[2] + 2 * fbits[3] ∈ {0, 2}`, leaving `flags` bits `4..7` unconstrained.
3. **`aggr_assert_codec_arity`:** enforces `(8, 8)` words for `codec = 1` and `(8, 0)` words
   for `codec = 2`, and accepts any `codec ∉ {1, 2}` without arity checks (Shape 18 Mode 3a
   separately enforces `codec = 1`).
4. **`aggr_verify_bridge_cert` (`tag = 228` disjunct):** for `tag = 228` (`Claim.check`),
   accepts `cert_claim_addr = cert_const ∨ checked_const = cert_const` (either the claim-byte
   digest or `pC.root` equals `cert_const`), whereas for `tag = 229` (`Claim.checkEnv`) it
   accepts only `cert_claim_addr = cert_const`.

All declarations carry explicit binders (zero `section variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false
set_option maxRecDepth 4000
set_option exponentiation.threshold 300

namespace Refine.EndToEnd.RelativizedAggrCapstone

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark.FixedIxvmKey (FlatIxvmTables aggregateProgramWithIxvmKey aggregateProgramWithIxvmKeyPure)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec.Stark (FixedTrace fixedRootQueries)
open Cryptix.CertiFRI.Stark (Profile System BatchPreamble)
open Cryptix.CertiFRI.P3 (Digest DomainSep)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLink (ComputesByteVerifier)
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open Cryptix.CertiFRI.P3.VerifyBytesPinnedWeak (fixedCheckWeakOf)
open Cryptix.CertiFRI.P3.Wire (Key PinnedBatch decodeKey encodeKey encodeKey_of_decodeKey)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.FormalKey (fixedSourceOf)
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes keyOk keyHasUnsegmentedRom)
open Ix.Cert.MultiStarkRefinement (packDigest8 packDigest8_inj)
open Ix.Cert.IxVMBridge (Digest8 ClaimsFor callableIndexFast)
open Ix.Cert.ProgramBridge
  (CompiledCertOf buildFromCompiled formalKeyOfCertOf rootChecksOfB certBytecodeOf retainedOkB)
open Ix.Cert.Aggr.Recursion
  (ByteNode RomVerifier RecSystem AcceptedSound Accepts accepts_of_outcome
   accepts_recSystem_gate experiment nodeAt afterSetup LoadBounded)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup)
open Ix.Cert.Aggr.RecursionIx (IsAggrNode IsVmNode)
open Ix.Cert.Aggr.RecursionPcdIx (VmChildStatement)
open Ix.Cert.Aggr.RecursionPcdDepth
  (aggrEntryGate pruneLeaves pruneLeaves_of_leaf pruneLeaves_of_not_leaf)
open Ix.Cert.Aggr.RecursionPinnedTight (twoKeyLoad)
open Ix.Cert.Aggr.RelativizedRom
  (RelativizedValid ValidTreeOracleConsistent ValidTreeCallsLogged)
open Ix.Cert.Aggr.FixedCheckM
  (computesByteVerifier_fixedCheckWeakM twoKeyVerifierWeakM twoKeyRecSystemWeakM
   twoKeyEntryRecSystemWeakM)
open Ix.Cert.Aggr.RelativizedRomSetup
  (RelativizedAfter resolveTreeAfter
   twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
   twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open StarkWire (ByteList Digest32Words)
open WireBridge (ofBytes digest8OfWords)
open Refine.Range (Collision64)
open Refine.Lenient (SampleBound)
open Refine.Aggr (wordsV)
open Refine.Aggr.B2M16
  (Addr64 RepAddr64 AllowedParams64 allowedV64 allowedA64 b2m16Addr b2m16KeyDigest
   b2m16Prefix32_of_addr_eq b2m16Addr_eq_b2m16Pure addr64OfList_toList_eq_take)
open Refine.Aggr.FixedAllowed (params indexAt)
open Refine.Aggr.FixedChildBridge (LeafChildGates)
open Refine.Aggr.FixedTraversal (StaticPolicy)
open Refine.Aggr.FixedPairRel
  (baOf NoZeroMerkleOn canonicalAggrDecodersOn64 canonicalAggrDecodersOn64_commitments
   canonicalAggrDecodersOn64_wireStmts)
open Refine.Aggr.FixedTraversalRel
  (StaticPolicyRel NodeStepRel StepMapRel TreeClosedRel TreeRel TreeRelValid
   TreeSummaryRel TreeSummaryValidRel IsCheckEnvJoinTree AggrSem BatchClaimTy FixedLeafProps
   stmtSubjects stmtAssumptions extract_tree_rel fixedTraversal_checkEnv_joinTree
   fixedTraversal_cut_compose_of_joinTree fixedTraversal_cut_compose_of_joinTree_closed
   fixedTraversal_aggrDerivation19_sound_deterministic
   fixedTraversal_aggrDerivation19_linked_sound_deterministic)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrExecution (checkEntry)
open Refine.EndToEnd.CompiledIxVMAggrChecks (aggr_of_key)
open Refine.EndToEnd.CompiledIxVMAggrExecutionWeak
  (VerifiedNodeWeak verifiedNodeWeak_of_entry_accepted isAggrNode_of_twoKeyWeak_accepts_of_not_isVmNode)
open Refine.EndToEnd.AcceptedSoundFixed
  (SlotChildSpec FixedObservedChildren FixedInnerWitnessed FixedInnerWitnessedRetained
   FixedWeakSelector fixedWeakSelector acceptedSound_fixed_weak
   acceptedSound_fixed_weak_retained acceptedSound_fixed_weak_vmChildStatement
   acceptedSound_fixed_weak_compiledCap not_accepts_entryWeak_of_checkEntry_false)
open Refine.EndToEnd.AcceptedSoundGeneric
  (GenericInnerWitnessed GenericWeakSelector genericWeakSelector
   acceptedSound_generic_weak acceptedSound_generic_weak_vmChildStatement
   acceptedSound_generic_weak_compiledCap)

universe u

/-! ## Section 1: Concrete `twoKeyEntryRecSystemWeakM` Alignment & `AcceptedSound` Adapters -/

/-- `FixedCheckM.twoKeyEntryRecSystemWeakM` is definitionally the `aggrEntryGate`-gated
`MultiStarkAggrPcd.twoKeyRecSystemWeak` backed by `computesByteVerifier_fixedCheckWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_eq_gate (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest)
    (TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls =
    (Ix.Cert.Aggr.MultiStarkAggrPcd.twoKeyRecSystemWeak PA PV kA kV msgsOf
      (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
      (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
      children calls).gate (aggrEntryGate kA kV idxA) :=
  rfl

/-- `FixedCheckM.twoKeyEntryRecSystemWeakM` is definitionally equal to
`Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak` instantiated with
`computesByteVerifier_fixedCheckWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_eq_entryGated (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest)
    (TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls =
    Ix.Cert.Aggr.EntryGatedWeak.twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA
      (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
      (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
      children calls :=
  rfl

/-- `FixedCheckM.twoKeyEntryRecSystemWeakM` is definitionally equal to
`Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak` instantiated with
`computesByteVerifier_fixedCheckWeakM`. -/
theorem twoKeyEntryRecSystemWeakM_eq_relativizedRom (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest)
    (TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls =
    Ix.Cert.Aggr.RelativizedRom.twoKeyEntryRecSystemWeak PA PV kA kV msgsOf idxA
      (computesByteVerifier_fixedCheckWeakM PA kA sysA TA)
      (computesByteVerifier_fixedCheckWeakM PV kV sysV TV)
      children calls :=
  rfl

private theorem pruneLeaves_eq_of_not_aggr {kA kV : Key}
    {children : Log ByteAns → ByteNode → List ByteNode}
    (h : ∀ l n, ¬ IsAggrNode kA kV n → children l n = []) :
    pruneLeaves (IsVmNode kA kV) children = children := by
  funext l n
  by_cases hV : IsVmNode kA kV n
  · rw [pruneLeaves_of_leaf hV, h l n (fun hA => by cases hA.symm.trans hV)]
  · exact pruneLeaves_of_not_leaf hV

/-- Concrete fixed-key weak selector backed by `computesByteVerifier_fixedCheckWeakM`
(no existential verifier witness). -/
noncomputable def fixedWeakSelectorM {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA) :
    FixedWeakSelector kb tbl vkA idxV blob
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      linkA :=
  fixedWeakSelector
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    P hchkA hsA linkA

/-- `pruneLeaves` at `IsVmNode` leaves `FixedWeakSelector.children` unchanged because every
non-aggregation node maps to `[]`. -/
theorem fixedWeakSelector_pruneLeaves {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {NA NV : Nat}
    {vA vV : Digest × PinnedBatch → OracleComp ByteAns Bool}
    {hvA : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kA) kA (sysA.withFixedCommit default) TA) NA vA}
    {hvV : ComputesByteVerifier
      (fixedCheckWeakOf (aiurProfile kV) kV (sysV.withFixedCommit default) TV) NV vV}
    {idxA idxV : Nat} {blob : List UInt8}
    {linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA}
    (sel : FixedWeakSelector kb tbl vkA idxV blob hvA hvV linkA) :
    pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
  pruneLeaves_eq_of_not_aggr sel.children_of_not_aggr

/-- `AcceptedSound` for the concrete fixed-key `twoKeyEntryRecSystemWeakM` (at `MAX_BATCH_ROWS`). -/
theorem acceptedSound_fixed_weakM {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) :=
  acceptedSound_fixed_weak
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    P hchkA hsA linkA hchkV hsV calls

/-- `AcceptedSound` for the concrete fixed-key `twoKeyEntryRecSystemWeakM` with static retention
discharged (`FixedInnerWitnessedRetained`). -/
theorem acceptedSound_fixed_weakM_retained {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hret : retainedOkB Refine.retainedNames linkA.cert = true)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (FixedInnerWitnessedRetained s kb tbl kA kV idxA) :=
  acceptedSound_fixed_weak_retained
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    P hchkA hsA linkA hret hchkV hsV calls

/-- `AcceptedSound` for the concrete fixed-key `twoKeyEntryRecSystemWeakM` targeting
`RecursionPcdIx.VmChildStatement`. -/
theorem acceptedSound_fixed_weakM_vmChildStatement {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) :=
  acceptedSound_fixed_weak_vmChildStatement
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    P hchkA hsA linkA hchkV hsV calls

/-- `AcceptedSound` for the concrete fixed-key `twoKeyEntryRecSystemWeakM` targeting
`CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)`. -/
theorem acceptedSound_fixed_weakM_compiledCap {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV)
      (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV)
      (FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA) :=
  acceptedSound_fixed_weak_compiledCap
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    P hchkA hsA linkA hchkV hsV calls

/-- Concrete generic (envelope-based / dynamic-key) weak selector backed by
`computesByteVerifier_fixedCheckWeakM` (no existential verifier witness). -/
noncomputable def genericWeakSelectorM {source : Generic.Source Fp} {entry : String}
    {vkA : ByteArray} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry) :
    GenericWeakSelector
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
      linkA :=
  genericWeakSelector
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    hdecA hchkA hsA linkA unitA hEntry

/-- `AcceptedSound` for the concrete generic `twoKeyEntryRecSystemWeakM` (at `MAX_BATCH_ROWS`). -/
theorem acceptedSound_generic_weakM {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV)
      (Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) :=
  acceptedSound_generic_weak
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    hdecA hchkA hsA linkA unitA hEntry hdecV hchkV hsV calls

/-- `AcceptedSound` for the concrete generic `twoKeyEntryRecSystemWeakM` targeting
`RecursionPcdIx.VmChildStatement`. -/
theorem acceptedSound_generic_weakM_vmChildStatement {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV) (VmChildStatement kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) :=
  acceptedSound_generic_weak_vmChildStatement
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    hdecA hchkA hsA linkA unitA hEntry hdecV hchkV hsV calls

/-- `AcceptedSound` for the concrete generic `twoKeyEntryRecSystemWeakM` targeting
`CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)`. -/
theorem acceptedSound_generic_weakM_compiledCap {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : Nat}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children calls)
      (IsVmNode kA kV)
      (Refine.EndToEnd.CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV)
      (GenericInnerWitnessed source entry kA kV idxA) :=
  acceptedSound_generic_weak_compiledCap
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    hdecA hchkA hsA linkA unitA hEntry hdecV hchkV hsV calls

private theorem exists_nodeStepRel_of_fixedWeak {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) (m : ByteNode) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    ∃ o : Option (NodeStepRel s kb tbl idxA m),
      (o.isSome = true ↔ (sel.read l m).isSome = true) ∧
      (∀ sr, o = some sr →
        ∃ st, sel.read l m = some st ∧
          sr.ad = st.ad ∧ sr.od = st.od ∧ sr.cs = st.cs) := by
  intro sel
  cases hr : sel.read l m with
  | none =>
    exact ⟨none, by simp, fun _ h => by cases h⟩
  | some st =>
    have hver := sel.read_sound l m (by rw [hr]; rfl)
    obtain ⟨ad, od, r, t, cs, _, hclaim, _, _, hcase⟩ := sel.verified_spec l m hver
    rcases hcase with ⟨_, hexec, ⟨hsamp, st', hst', had, hod, _, _, hcs, _⟩ | ⟨_, hnone, _⟩⟩ |
      ⟨_, hnone, _⟩
    · cases Option.some.inj (hr.symm.trans hst')
      refine ⟨some (NodeStepRel.ofExecution P.specCode hclaim hexec hsamp), by simp, fun sr h => ?_⟩
      cases Option.some.inj h
      exact ⟨st, rfl, had.symm, hod.symm, hcs.symm⟩
    · rw [hr] at hnone; cases hnone
    · rw [hr] at hnone; cases hnone

/-- Relation-preserving `StepMapRel` extracted directly from `fixedWeakSelectorM` under
`StaticPolicyRel`, sharing exact domain and `(ad, od, cs)` fields with `sel.read`. -/
noncomputable def fixedWeakReadRel {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA) :
    Log ByteAns → StepMapRel s kb tbl idxA :=
  fun l m => Classical.choose
    (exists_nodeStepRel_of_fixedWeak (sysV := sysV) (TV := TV) P hchkA hsA linkA l m)

/-- Every `some sr` entry in `fixedWeakReadRel` matches `fixedWeakSelectorM.read` on `(ad, od, cs)`
and witnesses `VerifiedNodeWeak` in the concrete `FixedCheckM` verifier at the same log `l`. -/
theorem fixedWeakReadRel_eq_some {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    {l : Log ByteAns} {m : ByteNode} {sr : NodeStepRel s kb tbl idxA m}
    (h : fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l m = some sr) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    VerifiedNodeWeak idxA l m
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
      (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV) ∧
    ∃ st, sel.read l m = some st ∧ sr.ad = st.ad ∧ sr.od = st.od ∧ sr.cs = st.cs := by
  have hspec := Classical.choose_spec
    (exists_nodeStepRel_of_fixedWeak (sysV := sysV) (TV := TV) P hchkA hsA linkA l m)
  obtain ⟨st, hst, had, hod, hcs⟩ := hspec.2 sr h
  exact ⟨(fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).read_sound
    l m (by rw [hst]; rfl), st, hst, had, hod, hcs⟩

/-- Domain equivalence between `fixedWeakReadRel` and `fixedWeakSelectorM.read`. -/
theorem fixedWeakReadRel_isSome_iff {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) (m : ByteNode) :
    (fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l m).isSome = true ↔
    ((fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).read l m).isSome = true :=
  (Classical.choose_spec
    (exists_nodeStepRel_of_fixedWeak (sysV := sysV) (TV := TV) P hchkA hsA linkA l m)).1

/-! ## Section 2: `RelativizedAggrObligation` & 123-Bit Relativized-ROM PCD Capstones -/

/-- Bundled post-setup relativized-ROM proof obligation for `twoKeyEntryRecSystemWeakM`.
A downstream oracle-relativization module (such as `Oracle/RelativizedAggr.lean`) constructs one
value of this type and instantiates any fixed-key or generic capstone in a single call. -/
structure RelativizedAggrObligation
    (vkA vkV : ByteArray) (kA kV : Key)
    (TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks)
    (sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest)
    (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode) : Type where
  /-- Arbitrary anchor digest passed to CertiFRI's tight simultaneous extractor. -/
  s₀ : Digest
  /-- Setup-indexed per-edge oracle-gate call table `(k, l, parent, child) ↦ log`. -/
  calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns
  /-- Wire decoding of the aggregation verifying key. -/
  decA : decodeKey vkA = some kA
  /-- CertiFRI pinned imported key check for the aggregation key and fixed trace `TA`. -/
  chkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true
  /-- Pinned AIR system built from `kA`. -/
  sysA_eq : kA.toPinnedSystem = some sysA
  /-- Wire decoding of the IxVM leaf verifying key. -/
  decV : decodeKey vkV = some kV
  /-- CertiFRI pinned imported key check for the IxVM key and fixed trace `TV`. -/
  chkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true
  /-- Pinned AIR system built from `kV`. -/
  sysV_eq : kV.toPinnedSystem = some sysV
  /-- Post-setup relativized child-verification soundness (`RelativizedAfter`). -/
  relativized : RelativizedAfter
    (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
    fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
      (children k) (calls k)

/-- Two-key fixed-trace root setup computation of `ob`. -/
noncomputable abbrev RelativizedAggrObligation.setup {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    (_ob : RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children) :
    OracleComp ByteAns (Digest × Digest) :=
  twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV

/-- Total fixed-trace root-hashing query count `NS` of `ob.setup`. -/
noncomputable abbrev RelativizedAggrObligation.setupQueries {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    (_ob : RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children) : ℕ :=
  fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
    fixedRootQueries starkModel (sysV.withFixedCommit default) TV

/-- Entry-gated concrete `RomVerifier` of `ob` (independent of the setup output `k`). -/
noncomputable abbrev RelativizedAggrObligation.verifier {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    (_ob : RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children) :
    RomVerifier ByteAns ByteNode :=
  (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
    (aggrEntryGate kA kV idxA)

/-- Setup-indexed concrete `RecSystem` family of `ob`. -/
noncomputable abbrev RelativizedAggrObligation.recSystem {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    (ob : RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children)
    (k : Digest × Digest) : RecSystem ByteAns ByteNode :=
  twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
    (children k) (ob.calls k)

/-- Build a `RelativizedAggrObligation` from setup-independent `children` and `calls`. -/
def RelativizedAggrObligation.ofConst {vkA vkV : ByteArray} {kA kV : Key}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {idxA : ℕ}
    {children : Log ByteAns → ByteNode → List ByteNode}
    (s₀ : Digest) (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (decA : decodeKey vkA = some kA)
    (chkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (sysA_eq : kA.toPinnedSystem = some sysA)
    (decV : decodeKey vkV = some kV)
    (chkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (sysV_eq : kV.toPinnedSystem = some sysV)
    (relativized : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun _ => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA (fun _ => children) where
  s₀ := s₀
  calls := fun _ => calls
  decA := decA
  chkA := chkA
  sysA_eq := sysA_eq
  decV := decV
  chkV := chkV
  sysV_eq := sysV_eq
  relativized := relativized

/-- **Fixed-key 123-bit post-setup relativized-ROM PCD capstone** (oracle-consistent form in
`resolveTreeAfter`, zero `ChildKnowledgeAfter`, zero existential `verifyM`, zero depth or
branching-factor loss). -/
theorem fixed_aggr_relativizedAfter_pcd_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n → RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  have hprune : pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
    fixedWeakSelector_pruneLeaves sel
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
    P.decA hchkA hsA P.decV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_fixed_weakM P hchkA hsA linkA hchkV hsV (calls k))
    TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ∀ l' n, _ → _ →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
          (pruneLeaves (IsVmNode kA kV) sel.children l' n) at hinner
      change ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-- **Fixed-key 123-bit post-setup relativized-ROM PCD capstone (logged form, no `+ 1 / 2 ^ 256`).** -/
theorem fixed_aggr_relativizedAfter_pcd_logged_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n → RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  have hprune : pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
    fixedWeakSelector_pruneLeaves sel
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123
    P.decA hchkA hsA P.decV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_fixed_weakM P hchkA hsA linkA hchkV hsV (calls k))
    TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ∀ l' n, _ → _ →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
          (pruneLeaves (IsVmNode kA kV) sel.children l' n) at hinner
      change ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-- One-line instantiation of `fixed_aggr_relativizedAfter_pcd_bits_123` from a
`RelativizedAggrObligation`. -/
theorem fixed_aggr_relativizedAfter_of_obligation
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (ob : RelativizedAggrObligation vkA kb kA kV TA TV sysA sysV idxA
      (fun _ => (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_pcd_bits_123 P hchkA hsA linkA ob.chkV ob.sysV_eq ob.s₀ ob.calls
    ob.relativized TreeFails d hNotFails adv hQ root hW

/-- One-line logged instantiation of `fixed_aggr_relativizedAfter_pcd_logged_bits_123` from a
`RelativizedAggrObligation`. -/
theorem fixed_aggr_relativizedAfter_logged_of_obligation
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (ob : RelativizedAggrObligation vkA kb kA kV TA TV sysA sysV idxA
      (fun _ => (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (ob.recSystem r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 sel.children (root r.1) d l)
      (experiment ob.verifier (afterSetup ob.setup adv) root) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_pcd_logged_bits_123 P hchkA hsA linkA ob.chkV ob.sysV_eq ob.s₀
    ob.calls ob.relativized TreeFails d hNotFails adv hQ root hW

/-- **Generic (envelope-based / dynamic-key) 123-bit post-setup relativized-ROM PCD capstone**
(oracle-consistent form in `resolveTreeAfter`, covering all 19 aggregation shapes `0..18` via
`GenericInnerWitnessed`, zero `ChildKnowledgeAfter`, zero existential `verifyM`). -/
theorem generic_aggr_relativizedAfter_pcd_bits_123
    {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
          hdecA hchkA hsA linkA unitA hEntry).children (calls k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hdecA hchkA hsA linkA unitA hEntry
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n → RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        GenericInnerWitnessed source entry kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
    hdecA hchkA hsA linkA unitA hEntry
  have hprune : pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
    sel.pruneLeaves_children
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
    hdecA hchkA hsA hdecV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_generic_weakM (idxV := idxV) hdecA hchkA hsA linkA unitA hEntry
      hdecV hchkV hsV (calls k))
    TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ∀ l' n, _ → _ →
        GenericInnerWitnessed source entry kA kV idxA n
          (pruneLeaves (IsVmNode kA kV) sel.children l' n) at hinner
      change ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-- **Generic 123-bit post-setup relativized-ROM PCD capstone (logged form, no `+ 1 / 2 ^ 256`).** -/
theorem generic_aggr_relativizedAfter_pcd_logged_bits_123
    {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
          hdecA hchkA hsA linkA unitA hEntry).children (calls k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hdecA hchkA hsA linkA unitA hEntry
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n → RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        GenericInnerWitnessed source entry kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
    hdecA hchkA hsA linkA unitA hEntry
  have hprune : pruneLeaves (IsVmNode kA kV) sel.children = sel.children :=
    sel.pruneLeaves_children
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123
    hdecA hchkA hsA hdecV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_generic_weakM (idxV := idxV) hdecA hchkA hsA linkA unitA hEntry
      hdecV hchkV hsV (calls k))
    TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ∀ l' n, _ → _ →
        GenericInnerWitnessed source entry kA kV idxA n
          (pruneLeaves (IsVmNode kA kV) sel.children l' n) at hinner
      change ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-- One-line instantiation of `generic_aggr_relativizedAfter_pcd_bits_123` from a
`RelativizedAggrObligation`. -/
theorem generic_aggr_relativizedAfter_of_obligation
    {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (ob : RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA
      (fun _ => (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hdecA hchkA hsA linkA unitA hEntry).children))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hdecA hchkA hsA linkA unitA hEntry
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
          idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        GenericInnerWitnessed source entry kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  generic_aggr_relativizedAfter_pcd_bits_123 (idxV := idxV) hdecA hchkA hsA linkA unitA hEntry
    ob.decV ob.chkV ob.sysV_eq ob.s₀ ob.calls ob.relativized TreeFails d hNotFails adv hQ root hW

/-- **`root-checks` 8-conjunct adapter:** feeds `WireBridge.FixedAggrLink.fixedAggrLink_of_rootChecks`
directly into `fixed_aggr_relativizedAfter_pcd_bits_123`, avoiding any manual `DigestLink`
unpacking. -/
theorem fixed_aggr_relativizedAfter_rootChecks_adapter
    {kb vkA : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Aiur.Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {tbl : FlatIxvmTables} {kA kV : Key}
    {sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {rootA rootV : Digest} {idxA idxV : ℕ} {blob : List UInt8}
    (hprog : aggregateProgramWithIxvmKey kb = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex idxA = .ok kA)
    (hall :
      (let bc := certBytecodeOf cert ex
      rootChecksOfB cert [8, 8] (callableIndexFast bc) idxA &&
        kA.toPinnedSystem.isSome &&
        keyOk kA &&
        !keyHasUnsegmentedRom kA &&
        Ix.Cert.MultiStark.FixedTables.programKeyBoundsOk vkA &&
        Ix.Cert.MultiStark.KeyBounds.claimLenOk kA
          Ix.Cert.MultiStark.ConsumerKeyCheck.aggregationClaimLength &&
        (match kA.toPinnedSystem with
        | some pinnedSys =>
          let T := Ix.Cert.MultiStark.FixedTables.fixedTrace pinnedSys (fixedSourceOf ZMod.val bc).fixedTables
          (aiurProfile kA).keyChecksPinnedImported .binary vkA T false true
        | none => false) &&
        (encodeKey kA == vkA)) = true)
    (P : StaticPolicy prep.environment.source kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    ∃ (sysA : System Cryptix.CertiFRI.P3.Goldilocks Digest)
      (hsA : kA.toPinnedSystem = some sysA),
      let TA := Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
        (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
      aggregateProgramWithIxvmKeyPure kb = .ok prog ∧
      encodeKey kA = vkA ∧
      keyOk kA = true ∧
      keyHasUnsegmentedRom kA = false ∧
      ∃ (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
        (linkA : DigestLink prep.environment.source "MultiStark::ix_aggr" kA sysA TA idxA),
        linkA.result = .tuple [] ∧
        (⟨linkA.id, linkA.cert⟩ :
          Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) = ⟨id, cert⟩ ∧
        let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
        ∀ (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns),
          let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
            (aggrEntryGate kA kV idxA)
          let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
            twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
              (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
              sel.children (calls k)
          RelativizedAfter
            (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R →
          ∀ (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode →
              ℕ → Log ByteAns → Prop) (d : ℕ),
            (∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
              (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
                RelativizedValid (R k) l n) →
              (∀ l' n, RelativizedValid (R k) l' n → IsVmNode kA kV n →
                Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
                  idxV n) →
              (∀ l' n, RelativizedValid (R k) l' n → ¬ IsVmNode kA kV n →
                FixedInnerWitnessed prep.environment.source kb tbl linkA.cert kA kV idxA n
                  (sel.children l' n)) →
              ¬ TreeFails k sel.children n₀ d l) →
            ∀ {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ},
              (∀ k, (adv k).QueryBound Q) →
              ∀ (root : (Digest × Digest) × A → ByteNode) {W : Bool → ℕ},
              LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
              let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
                fixedRootQueries starkModel (sysV.withFixedCommit default) TV
              prob (fun rl l' => rl.1.2 = true ∧
                  (∃ G : DomainSep.KeyedInput → Digest,
                    (∀ x y, l'.dlookup x = some y → G x = y) ∧
                    ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
                  TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
                (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
                  (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                    (sysV.withFixedCommit default) TV) adv) root)) [] ≤
                (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                  1 / (2 : ℝ) ^ 256 := by
  obtain ⟨sysA, hsA, hprogP, -, henc, -, hkOk, hnoUnseg, -, -, hchkA, -, linkA, hunit, hcert⟩ :=
    WireBridge.FixedAggrLink.fixedAggrLink_of_rootChecks hprog hprep hb hk hall
  exact ⟨sysA, hsA, hprogP, henc, hkOk, hnoUnseg, hchkA, linkA, hunit, hcert,
    fun calls hRel TreeFails d hNF _ adv _ hQ root _ hW =>
      fixed_aggr_relativizedAfter_pcd_bits_123 P hchkA hsA linkA hchkV hsV s₀ calls hRel
        TreeFails d hNF adv hQ root hW⟩

/-- `buildFromCompiled` adapter feeding `WireBridge.FixedAggrLink.fixedAggrLink_fromCompiled`
directly into `fixed_aggr_relativizedAfter_pcd_bits_123`. -/
theorem fixed_aggr_relativizedAfter_fromCompiled_adapter
    {kb vkA : ByteArray} {prog : Aiur.Modules.Program MultiStark.F}
    {prep : Aiur.Modules.Prepared prog}
    {specialized : Generic.Specialized prep.environment.source ["MultiStark::ix_aggr"]}
    {compiled : Aiur.Optimized.GenericArtifact specialized}
    {groups : List (String × List String)} {ex : Aiur.Execution.Export Fp}
    {id : String → Except String Nat}
    {cert : CompiledCertOf prep.environment.source "MultiStark::ix_aggr" id}
    {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest} {TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks}
    {rootA rootV : Digest} {idxA idxV : ℕ} {blob : List UInt8}
    (hprog : aggregateProgramWithIxvmKey kb = .ok prog)
    (hprep : Aiur.Modules.prepareWithKey ZMod.val prog ["MultiStark::ix_aggr"] = .ok prep)
    (hb : buildFromCompiled specialized compiled groups ex = .ok ⟨id, cert⟩)
    (hk : formalKeyOfCertOf cert ex idxA = .ok kA)
    (hsA : kA.toPinnedSystem = some sysA)
    (hroot : rootChecksOfB cert [8, 8] (callableIndexFast (certBytecodeOf cert ex)) idxA = true)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA
      (Ix.Cert.MultiStark.FixedTables.fixedTrace sysA (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables)
      false true = true)
    (P : StaticPolicy prep.environment.source kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest) :
    let TA := Ix.Cert.MultiStark.FixedTables.fixedTrace sysA
      (fixedSourceOf ZMod.val (certBytecodeOf cert ex)).fixedTables
    ∃ linkA : DigestLink prep.environment.source "MultiStark::ix_aggr" kA sysA TA idxA,
      linkA.result = .tuple [] ∧
      (⟨linkA.id, linkA.cert⟩ :
        Σ i, CompiledCertOf prep.environment.source "MultiStark::ix_aggr" i) = ⟨id, cert⟩ ∧
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
      ∀ (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
          (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
          (aggrEntryGate kA kV idxA)
        let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
          twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
            (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
            sel.children (calls k)
        RelativizedAfter
          (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV) R →
        ∀ (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode →
            ℕ → Log ByteAns → Prop) (d : ℕ),
          (∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
            (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
              RelativizedValid (R k) l n) →
            (∀ l' n, RelativizedValid (R k) l' n → IsVmNode kA kV n →
              Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
                idxV n) →
            (∀ l' n, RelativizedValid (R k) l' n → ¬ IsVmNode kA kV n →
              FixedInnerWitnessed prep.environment.source kb tbl linkA.cert kA kV idxA n
                (sel.children l' n)) →
            ¬ TreeFails k sel.children n₀ d l) →
          ∀ {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ},
            (∀ k, (adv k).QueryBound Q) →
            ∀ (root : (Digest × Digest) × A → ByteNode) {W : Bool → ℕ},
            LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root →
            let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
              fixedRootQueries starkModel (sysV.withFixedCommit default) TV
            prob (fun rl l' => rl.1.2 = true ∧
                (∃ G : DomainSep.KeyedInput → Digest,
                  (∀ x y, l'.dlookup x = some y → G x = y) ∧
                  ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
                TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
              (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
                (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
                  (sysV.withFixedCommit default) TV) adv) root)) [] ≤
              (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
                1 / (2 : ℝ) ^ 256 := by
  obtain ⟨-, -, -, linkA, hunit, hcert⟩ :=
    WireBridge.FixedAggrLink.fixedAggrLink_fromCompiled hprog hprep hb hk hsA hroot
  exact ⟨linkA, hunit, hcert, fun calls hRel TreeFails d hNF _ adv _ hQ root _ hW =>
    fixed_aggr_relativizedAfter_pcd_bits_123 P hchkA hsA linkA hchkV hsV s₀ calls hRel
      TreeFails d hNF adv hQ root hW⟩

/-! ## Section 3: 144-Byte `allowed` Alignment, `ClaimMeaning` Bridge, & Backend Non-Mixing -/

private theorem address_b2m16Pure_size (b : ByteArray) :
    (_root_.Address.b2m16Pure b).hash.size = 64 := by
  have h := congrArg List.length (b2m16Addr_eq_b2m16Pure b)
  rw [Vector.length_toList, Array.length_toList] at h
  exact h.symm

/-- Canonical `Ix.Cert.Aggr.AllowedParams` record associated with pinned leaf and aggregator
verifying-key bytes `(kb, vkA)` and entrypoint indices `(idxV, idxA)`. -/
def allowedParamsOfStatic (kb vkA : ByteArray) (idxV idxA : Nat) : Ix.Cert.Aggr.AllowedParams where
  ixvmVkDigest := _root_.Address.b2m16Pure kb
  verifyIdx := UInt64.ofNat idxV
  selfVkDigest := _root_.Address.b2m16Pure vkA
  aggrIdx := UInt64.ofNat idxA

/-- Every `allowedParamsOfStatic` record is well-formed (both `B2M16` digests have size 64). -/
theorem allowedParamsOfStatic_wellFormed (kb vkA : ByteArray) (idxV idxA : Nat) :
    (allowedParamsOfStatic kb vkA idxV idxA).WellFormed :=
  ⟨address_b2m16Pure_size kb, address_b2m16Pure_size vkA⟩

private theorem baOf_size (bs : List UInt8) : (baOf bs).size = bs.length := by
  simp [baOf, ByteArray.size]

private theorem baOf_extract_eq (bs : List UInt8) (lo hi : Nat) :
    (baOf bs).extract lo hi = baOf ((bs.drop lo).take (hi - lo)) := by
  apply ByteArray.ext
  apply Array.ext
  · change ((baOf bs).extract lo hi).size = ((bs.drop lo).take (hi - lo)).toArray.size
    rw [ByteArray.size_extract, baOf_size, List.size_toArray, List.length_take, List.length_drop]
    omega
  · intro i hi1 hi2
    have hi' : i < min hi (baOf bs).size - lo := by
      have hse : ((baOf bs).extract lo hi).size = min hi (baOf bs).size - lo :=
        ByteArray.size_extract
      change i < ((baOf bs).extract lo hi).size at hi1
      omega
    have hget : ((baOf bs).extract lo hi)[i]'hi1 = (baOf bs)[lo + i]'(by omega) :=
      ByteArray.getElem_extract ..
    exact hget.trans (by
      change bs[lo + i]'(by rw [← baOf_size]; omega) = ((bs.drop lo).take (hi - lo))[i]'(by
        rw [List.length_take, List.length_drop, ← baOf_size]; omega)
      rw [List.getElem_take, List.getElem_drop])

private theorem baOf_eq_b2m16Pure_of_addr64 {xs : List UInt8} {b : ByteArray}
    (hlen : xs.length = 64)
    (heq : Refine.Aggr.B2M16.addr64OfList xs = b2m16Addr b.data.toList) :
    baOf xs = (_root_.Address.b2m16Pure b).hash := by
  have hlist : xs = (_root_.Address.b2m16Pure b).hash.data.toList := by
    have ht := addr64OfList_toList_eq_take (l := xs) (by omega)
    rw [List.take_of_length_le (by omega)] at ht
    rw [← ht, heq, b2m16Addr_eq_b2m16Pure]
  apply ByteArray.ext
  apply Array.ext'
  simpa [baOf] using hlist

private theorem list_drop_eq_cons8 {bs : List UInt8} {off : Nat} (h : off + 8 ≤ bs.length) :
    bs.drop off =
      bs[off]'(by omega) :: bs[off + 1]'(by omega) :: bs[off + 2]'(by omega) ::
      bs[off + 3]'(by omega) :: bs[off + 4]'(by omega) :: bs[off + 5]'(by omega) ::
      bs[off + 6]'(by omega) :: bs[off + 7]'(by omega) :: bs.drop (off + 8) := by
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega),
    List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons (by omega)]

private theorem readU64LE_baOf_eq_indexAt {bs : List UInt8} {off : Nat}
    (h : off + 8 ≤ bs.length) :
    indexAt bs off < 2 ^ 64 ∧
    Ix.Cert.Aggr.readU64LE (baOf bs) off = UInt64.ofNat (indexAt bs off) := by
  have hd := list_drop_eq_cons8 h
  have hlt0 := (bs[off]'(by omega)).toNat_lt
  have hlt1 := (bs[off + 1]'(by omega)).toNat_lt
  have hlt2 := (bs[off + 2]'(by omega)).toNat_lt
  have hlt3 := (bs[off + 3]'(by omega)).toNat_lt
  have hlt4 := (bs[off + 4]'(by omega)).toNat_lt
  have hlt5 := (bs[off + 5]'(by omega)).toNat_lt
  have hlt6 := (bs[off + 6]'(by omega)).toNat_lt
  have hlt7 := (bs[off + 7]'(by omega)).toNat_lt
  have hdiv :
      (bs[off]'(by omega)).toNat / 256 + (bs[off + 1]'(by omega)).toNat / 256 +
      (bs[off + 2]'(by omega)).toNat / 256 + (bs[off + 3]'(by omega)).toNat / 256 +
      (bs[off + 4]'(by omega)).toNat / 256 + (bs[off + 5]'(by omega)).toNat / 256 +
      (bs[off + 6]'(by omega)).toNat / 256 + (bs[off + 7]'(by omega)).toNat / 256 = 0 := by
    omega
  have hidx : indexAt bs off =
      ((bs[off]'(by omega)).toNat + 256 * (bs[off + 1]'(by omega)).toNat +
        65536 * (bs[off + 2]'(by omega)).toNat + 16777216 * (bs[off + 3]'(by omega)).toNat) +
      4294967296 * ((bs[off + 4]'(by omega)).toNat + 256 * (bs[off + 5]'(by omega)).toNat +
        65536 * (bs[off + 6]'(by omega)).toNat + 16777216 * (bs[off + 7]'(by omega)).toNat) := by
    unfold indexAt
    rw [hd]
    simp only [ofBytes, StarkWire.readU64LE, hdiv, beq_self_eq_true, ↓reduceIte,
      CompressWrapSpec.u64BytesToNat]
  refine ⟨by rw [hidx]; omega, ?_⟩
  have hget : ∀ k (hk : k < 8), (baOf bs).data.getD (off + k) 0 = bs[off + k]'(by omega) := by
    intro k hk
    simp only [baOf, Array.getD, List.size_toArray, show off + k < bs.length by omega, ↓reduceDIte]
    rfl
  unfold Ix.Cert.Aggr.readU64LE
  dsimp only
  rw [hget 0 (by omega), hget 1 (by omega), hget 2 (by omega), hget 3 (by omega),
    hget 4 (by omega), hget 5 (by omega), hget 6 (by omega), hget 7 (by omega), hidx]
  apply congrArg UInt64.ofNat
  simp only [Nat.add_zero]
  omega

/-- Every 144-byte `StaticPolicy` allowed blob decodes to `allowedParamsOfStatic kb vkA idxV idxA`
and equals `Ix.Cert.Aggr.encodeAllowed (allowedParamsOfStatic kb vkA idxV idxA)` byte-for-byte. -/
theorem staticPolicy_encodeAllowed {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob) :
    let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
    Ix.Cert.Aggr.decodeAllowed (baOf blob) = some rootAllowed ∧
    Ix.Cert.Aggr.encodeAllowed rootAllowed = baOf blob ∧
    rootAllowed.WellFormed ∧
    idxV < 2 ^ 64 ∧ idxA < 2 ^ 64 := by
  intro rootAllowed
  have hlen := P.blobLen
  have hsz : (baOf blob).size = 144 := by rw [baOf_size, hlen]
  have hpinV' : Refine.Aggr.B2M16.addr64OfList (blob.take 64) = b2m16Addr kb.data.toList :=
    P.pinV
  have hpinA' : Refine.Aggr.B2M16.addr64OfList ((blob.drop 72).take 64) = b2m16Addr vkA.data.toList :=
    P.pinA
  have hix : (baOf blob).extract 0 64 = (_root_.Address.b2m16Pure kb).hash := by
    rw [baOf_extract_eq, List.drop_zero]
    exact baOf_eq_b2m16Pure_of_addr64 (by rw [List.length_take]; omega) hpinV'
  have hself : (baOf blob).extract 72 136 = (_root_.Address.b2m16Pure vkA).hash := by
    rw [baOf_extract_eq]
    exact baOf_eq_b2m16Pure_of_addr64 (by rw [List.length_take, List.length_drop]; omega) hpinA'
  obtain ⟨hvLt, hvEq⟩ := readU64LE_baOf_eq_indexAt (bs := blob) (off := 64) (by omega)
  obtain ⟨haLt, haEq⟩ := readU64LE_baOf_eq_indexAt (bs := blob) (off := 136) (by omega)
  have hidxV' : indexAt blob 64 = idxV := by simpa only [params] using P.idxV_eq
  have hidxA' : indexAt blob 136 = idxA := by simpa only [params] using P.idxA_eq
  rw [hidxV'] at hvLt hvEq
  rw [hidxA'] at haLt haEq
  have hdec : Ix.Cert.Aggr.decodeAllowed (baOf blob) = some rootAllowed := by
    unfold Ix.Cert.Aggr.decodeAllowed
    simp only [hsz, beq_self_eq_true, ↓reduceIte, Option.some.injEq]
    unfold rootAllowed allowedParamsOfStatic
    simp only [hix, hself, hvEq, haEq]
  obtain ⟨henc, hwf⟩ := Ix.Cert.Aggr.encodeAllowed_decodeAllowed hdec
  exact ⟨hdec, henc, hwf, hvLt, haLt⟩

/-- Lift a collision-free `FixedTraversalRel.TreeRel` into an `Ix.Cert.Aggr.AllowedAggrTree`,
recording each leaf's actual `Address.b2m16Pure node.1` and stamping every recursive node with
`encodeAllowed rootAllowed`. -/
def allowedTreeOfTreeRel (rootAllowed : Ix.Cert.Aggr.AllowedParams) :
    ∀ {od : Digest32Words}, TreeRel od → Ix.Cert.Aggr.AllowedAggrTree
  | _, .ixvmLeaf _ node => .leaf (_root_.Address.b2m16Pure node.1)
  | _, .rangeRoot _ node => .leaf (_root_.Address.b2m16Pure node.1)
  | _, .wrap _ sub =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b [allowedTreeOfTreeRel rootAllowed sub]
  | _, .pairFlat _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .pairStructural _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .dischargeBinding _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .dynamicLinkNoBridge _ _ _ =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b []
  | _, .dynamicLinkBridge _ _ _ _ _ tB =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b [allowedTreeOfTreeRel rootAllowed tB]
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR =>
    let b := Ix.Cert.Aggr.encodeAllowed rootAllowed
    .node (_root_.Address.b2m16Pure b) b
      [allowedTreeOfTreeRel rootAllowed tL, allowedTreeOfTreeRel rootAllowed tR]

/-- `allowedTreeOfTreeRel` preserves the exact left-to-right leaf VK digest list of `t.leaves`. -/
theorem allowedTreeOfTreeRel_leafVkDigests (rootAllowed : Ix.Cert.Aggr.AllowedParams) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      (allowedTreeOfTreeRel rootAllowed t).leafVkDigests =
        t.leaves.map (fun lf => _root_.Address.b2m16Pure lf.2.1)
  | _, .ixvmLeaf _ _ => rfl
  | _, .rangeRoot _ _ => rfl
  | _, .wrap _ sub => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed sub]
  | _, .pairFlat _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .pairStructural _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .dischargeBinding _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .dynamicLinkNoBridge _ _ _ => rfl
  | _, .dynamicLinkBridge _ _ _ _ _ tB => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tB]
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.AllowedAggrTree.leafVkDigests,
      Ix.Cert.Aggr.AllowedAggrTree.leafVkDigestsList, TreeRel.leaves,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tL,
      allowedTreeOfTreeRel_leafVkDigests rootAllowed tR]

private theorem allowedTreeOfTreeRel_find_none (rootAllowed : Ix.Cert.Aggr.AllowedParams) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed)
        (allowedTreeOfTreeRel rootAllowed t) = none
  | _, .ixvmLeaf _ _ => rfl
  | _, .rangeRoot _ _ => rfl
  | _, .wrap _ sub => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed sub]
  | _, .pairFlat _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .pairStructural _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .dischargeBinding _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .dynamicLinkNoBridge _ _ _ => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList]
  | _, .dynamicLinkBridge _ _ _ _ _ tB => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tB]
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR => by
    simp [allowedTreeOfTreeRel, Ix.Cert.Aggr.findAllowedCollision,
      Ix.Cert.Aggr.findAllowedCollisionList, allowedTreeOfTreeRel_find_none rootAllowed tL,
      allowedTreeOfTreeRel_find_none rootAllowed tR]

private theorem validChildren_pair {d ix : _root_.Address} {a b : Ix.Cert.Aggr.AllowedAggrTree}
    (ha : Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d ix [a])
    (hb : Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d ix [b]) :
    Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d ix [a, b] := by
  rw [Ix.Cert.Aggr.validChildren_iff_forall] at ha hb ⊢
  intro c hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ha _ List.mem_cons_self
  · exact hb _ List.mem_cons_self

private theorem validChild_leaf {d ix vk : _root_.Address} (h : vk = ix) :
    Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d ix [.leaf vk] := by
  unfold Ix.Cert.Aggr.AllowedAggrTree.ValidChildren
  exact ⟨h, trivial⟩

private theorem validChild_node {rootAllowed : Ix.Cert.Aggr.AllowedParams}
    {b : ByteArray} {d : _root_.Address}
    (hdec : Ix.Cert.Aggr.decodeAllowed b = some rootAllowed)
    (hbd : _root_.Address.b2m16Pure b = d)
    {cs : List Ix.Cert.Aggr.AllowedAggrTree}
    (hcs : Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d rootAllowed.ixvmVkDigest cs) :
    Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d rootAllowed.ixvmVkDigest [.node d b cs] := by
  unfold Ix.Cert.Aggr.AllowedAggrTree.ValidChildren Ix.Cert.Aggr.AllowedAggrTree.Valid
  exact ⟨rfl, ⟨rootAllowed, hdec, hbd, hcs⟩, trivial⟩

private theorem validChild_node_pair {rootAllowed : Ix.Cert.Aggr.AllowedParams}
    {b : ByteArray} {d : _root_.Address}
    (hdec : Ix.Cert.Aggr.decodeAllowed b = some rootAllowed)
    (hbd : _root_.Address.b2m16Pure b = d)
    {a c : Ix.Cert.Aggr.AllowedAggrTree}
    (ha : Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d rootAllowed.ixvmVkDigest [a])
    (hc : Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d rootAllowed.ixvmVkDigest [c]) :
    Ix.Cert.Aggr.AllowedAggrTree.ValidChildren d rootAllowed.ixvmVkDigest [.node d b [a, c]] :=
  validChild_node hdec hbd (validChildren_pair ha hc)

private theorem allowedTreeOfTreeRel_validChild {rootAllowed : Ix.Cert.Aggr.AllowedParams}
    (hdec : Ix.Cert.Aggr.decodeAllowed (Ix.Cert.Aggr.encodeAllowed rootAllowed) = some rootAllowed) :
    ∀ {od : Digest32Words} (t : TreeRel od),
      (∀ lf ∈ t.leaves, _root_.Address.b2m16Pure lf.2.1 = rootAllowed.ixvmVkDigest) →
      Ix.Cert.Aggr.AllowedAggrTree.ValidChildren
        (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
        rootAllowed.ixvmVkDigest [allowedTreeOfTreeRel rootAllowed t]
  | _, .ixvmLeaf od node, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_leaf (h (od, node) List.mem_cons_self)
  | _, .rangeRoot od node, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_leaf (h (od, node) List.mem_cons_self)
  | _, .wrap _ sub, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node hdec rfl (allowedTreeOfTreeRel_validChild hdec sub h)
  | _, .dynamicLinkNoBridge _ _ _, _ => by
    simp only [allowedTreeOfTreeRel]
    exact validChild_node hdec rfl trivial
  | _, .dynamicLinkBridge _ _ _ _ _ tB, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node hdec rfl (allowedTreeOfTreeRel_validChild hdec tB h)
  | _, .pairFlat _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .pairStructural _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .dischargeBinding _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .crossBinding _ _ _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .catalogJoin _ _ _ _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .dischargeEvalMode2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))
  | _, .dischargeEvalMode3a _ _ _ _ _ _ _ _ _ _ _ tL tR, h => by
    simp only [allowedTreeOfTreeRel]
    rw [TreeRel.leaves] at h
    exact validChild_node_pair hdec rfl
      (allowedTreeOfTreeRel_validChild hdec tL fun lf x => h lf (List.mem_append_left _ x))
      (allowedTreeOfTreeRel_validChild hdec tR fun lf x => h lf (List.mem_append_right _ x))

/-- Non-mixing guarantee for any collision-free `TreeRel` whose leaves satisfy `LeafChildGates`,
discharged via `Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`. -/
theorem allowedTreeOfTreeRel_nonMixing {kb vkA : ByteArray} {kA kV : Key} {idxV idxA : Nat}
    {od : Digest32Words} (t : TreeRel od)
    (hlf : ∀ lf ∈ t.leaves, LeafChildGates kA kV idxV kb lf.1 lf.2) :
    let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
    let tA := allowedTreeOfTreeRel rootAllowed t
    let wrapped := Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
      (Ix.Cert.Aggr.encodeAllowed rootAllowed) [tA]
    wrapped.Valid ∧
    tA.leafVkDigests = t.leaves.map (fun lf => _root_.Address.b2m16Pure lf.2.1) ∧
    (∀ b ∈ wrapped.allowedBlobs, b = Ix.Cert.Aggr.encodeAllowed rootAllowed) ∧
    (∀ vk ∈ wrapped.leafVkDigests, vk = rootAllowed.ixvmVkDigest) ∧
    Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed wrapped := by
  intro rootAllowed tA wrapped
  have hwf := allowedParamsOfStatic_wellFormed kb vkA idxV idxA
  have hdec := Ix.Cert.Aggr.decodeAllowed_encodeAllowed hwf
  have hvalid : wrapped.Valid :=
    ⟨rootAllowed, hdec, rfl,
      allowedTreeOfTreeRel_validChild hdec t (fun lf h => by rw [(hlf lf h).1]; rfl)⟩
  have hout := Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl hvalid
  have hfind : Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed) wrapped =
      none := by
    simp [wrapped, Ix.Cert.Aggr.findAllowedCollision, Ix.Cert.Aggr.findAllowedCollisionList,
      tA, allowedTreeOfTreeRel_find_none rootAllowed t]
  have hout' := hout
  unfold Ix.Cert.Aggr.AllowedNonMixingOutcome at hout'
  rw [hfind] at hout'
  exact ⟨hvalid, allowedTreeOfTreeRel_leafVkDigests rootAllowed t, hout'.1, hout'.2, hout⟩

private theorem decodeAllowed_of_len144 {bs : List UInt8} (h : bs.length = 144) :
    ∃ p : Ix.Cert.Aggr.AllowedParams, Ix.Cert.Aggr.decodeAllowed (baOf bs) = some p := by
  unfold Ix.Cert.Aggr.decodeAllowed
  simp [baOf_size, h]

private theorem fixedWeakSelector_read_obs {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    {l : Log ByteAns} {m : ByteNode} {ad od : Digest32Words}
    {step : Refine.Aggr.FixedTraversal.NodeStep s kb tbl idxA m}
    (hread : (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).read l m = some step)
    (hclaim : BoundClaim idxA m ad od) :
    step.ad = ad ∧ step.od = od ∧
    ∃ (blob' : List UInt8) (slots : List (Bool × Digest32Words)),
      blob'.length = 144 ∧ ad = b2m16KeyDigest blob' ∧
      List.Forall₂ (fun sl c => SlotChildSpec kb (params blob') ad sl.1 sl.2 c)
        slots ((fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children l m) := by
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  have hver := sel.read_sound l m (by rw [hread]; rfl)
  obtain ⟨ad', od', r, t, cs, _, hcl', _, _, hcase⟩ := sel.verified_spec l m hver
  obtain ⟨rfl, rfl⟩ := BoundClaim.unique hcl' hclaim
  rcases hcase with ⟨_, _, ⟨_, st', hst', had, hod, _, _, _, hch⟩ | ⟨_, hnone, _⟩⟩ | ⟨_, hnone, _⟩
  · cases Option.some.inj (hread.symm.trans hst')
    obtain ⟨_, blob', _, _, _, _, _, slots, hlen, hdig, _, _, _, _, _, _, _, _, _, _, hrel⟩ := hch
    exact ⟨had, hod, blob', slots, hlen, hdig, hrel⟩
  · rw [hread] at hnone; cases hnone
  · rw [hread] at hnone; cases hnone

private theorem findAllowedCollision_node_eq {b : ByteArray} {d : _root_.Address}
    {ts : List Ix.Cert.Aggr.AllowedAggrTree} :
    Ix.Cert.Aggr.findAllowedCollision b (.node d b ts) =
      Ix.Cert.Aggr.findAllowedCollisionList b ts := by
  rw [Ix.Cert.Aggr.findAllowedCollision]
  split
  · next h => exact absurd rfl h.1
  · rfl

private theorem findAllowedCollision_node_collision {b₁ b₂ : ByteArray} {d : _root_.Address}
    {ts : List Ix.Cert.Aggr.AllowedAggrTree}
    (hne : b₂ ≠ b₁)
    (hhash : _root_.Address.b2m16Pure b₂ = _root_.Address.b2m16Pure b₁) :
    Ix.Cert.Aggr.findAllowedCollision b₁ (.node d b₂ ts) = some (b₁, b₂) := by
  rw [Ix.Cert.Aggr.findAllowedCollision]
  split
  · rfl
  · next h => exact absurd ⟨hne, hhash⟩ h

private theorem nodeAt_cons_eq_some {X : Type} {Y : X → Type} {Node : Type}
    {ch : Log Y → Node → List Node} {l : Log Y} {n m : Node} {i : ℕ} {p : List ℕ}
    (h : nodeAt ch l n (i :: p) = some m) :
    ∃ c, (ch l n)[i]? = some c ∧ nodeAt ch l c p = some m := by
  simp only [nodeAt] at h
  cases hc : (ch l n)[i]? with
  | none => simp [hc] at h
  | some c => simp only [hc] at h; exact ⟨c, rfl, h⟩

/-- Concrete `AllowedAggrTree` built directly from the `fixedWeakSelectorM.children` tree up to
depth `d` under a root carrying `BoundClaim idxA n₀ (b2m16KeyDigest blob) od₀`. Whenever
`findAllowedCollision (encodeAllowed rootAllowed)` returns `none`, either a 144-byte allowed blob
exhibits a 2-element 32-byte-prefix `B2M16` collision (`Collision64`), or every expanded
`kind = 1` node uses `encodeAllowed rootAllowed` and every non-root reachable node at depth `≤ d`
is either a `kind = 0` leaf with `m.1 = kb` (so `Address.b2m16Pure m.1 = rootAllowed.ixvmVkDigest`),
or a `kind = 1` recursive node with `b2m16Addr m.1.data.toList = b2m16Addr vkA.data.toList` (so
`m.1 = vkA` up to a 2-element `B2M16` collision) and `BoundClaim idxA m (b2m16KeyDigest blob) _`. -/
theorem allowedTree_of_fixedNodeAt {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
    let rootDig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
    ∀ (d : ℕ) (n₀ : ByteNode) (od₀ : Digest32Words),
      BoundClaim idxA n₀ (b2m16KeyDigest blob) od₀ →
      ∃ (rootBlob : ByteArray) (kids : List Ix.Cert.Aggr.AllowedAggrTree),
        let tA := Ix.Cert.Aggr.AllowedAggrTree.node rootDig rootBlob kids
        tA.Valid ∧
        Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed tA ∧
        (Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed) tA = none →
          (∃ blob' : List UInt8, blob'.length = 144 ∧
            Collision64 [ofBytes blob', ofBytes blob]) ∨
          ∀ (p : List ℕ) (m : ByteNode), 0 < p.length → p.length ≤ d →
            nodeAt sel.children l n₀ p = some m →
            (m.1 = kb ∧ _root_.Address.b2m16Pure m.1 = rootAllowed.ixvmVkDigest) ∨
            (∃ cd, BoundClaim idxA m (b2m16KeyDigest blob) cd ∧
              (m.1 = vkA ∨ Collision64 [ofBytes m.1.data.toList, ofBytes vkA.data.toList]))) := by
  intro sel rootAllowed rootDig
  have hpol := staticPolicy_encodeAllowed P
  have hwf := hpol.2.2.1
  have henc := hpol.2.1
  have hdec := hpol.1
  have hdigEq : _root_.Address.b2m16Pure (baOf blob) = rootDig := by rw [← henc]
  intro d
  induction d with
  | zero =>
    intro n₀ _ _
    refine ⟨baOf blob, [], ⟨rootAllowed, hdec, hdigEq, trivial⟩,
      Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl
        ⟨rootAllowed, hdec, hdigEq, trivial⟩,
      fun _ => .inr fun _ _ hpos hle _ => by omega⟩
  | succ d ih =>
    intro n₀ od₀ hcl₀
    cases hread : sel.read l n₀ with
    | none =>
      have hnil : sel.children l n₀ = [] := by rw [sel.children_eq, hread]
      refine ⟨baOf blob, [], ⟨rootAllowed, hdec, hdigEq, trivial⟩,
        Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl
          ⟨rootAllowed, hdec, hdigEq, trivial⟩, ?_⟩
      intro _
      refine .inr fun p m hpos _ hnat => ?_
      cases p with
      | nil => simp at hpos
      | cons i rest =>
        obtain ⟨_, hc, _⟩ := nodeAt_cons_eq_some hnat
        simp [hnil] at hc
    | some step =>
      obtain ⟨_, _, blob', slots, hlen', hdig', hrel⟩ :=
        fixedWeakSelector_read_obs P hchkA hsA linkA hread hcl₀
      by_cases hbeq : blob' = blob
      · subst blob'
        have buildList : ∀ (sls : List (Bool × Digest32Words)) (cs : List ByteNode),
            List.Forall₂ (fun sl c => SlotChildSpec kb (params blob) (b2m16KeyDigest blob) sl.1 sl.2 c)
              sls cs →
            ∃ ts : List Ix.Cert.Aggr.AllowedAggrTree,
              Ix.Cert.Aggr.AllowedAggrTree.ValidChildren rootDig rootAllowed.ixvmVkDigest ts ∧
              (Ix.Cert.Aggr.findAllowedCollisionList (Ix.Cert.Aggr.encodeAllowed rootAllowed) ts =
                  none →
                (∃ b' : List UInt8, b'.length = 144 ∧ Collision64 [ofBytes b', ofBytes blob]) ∨
                ∀ c ∈ cs,
                  (c.1 = kb ∧ _root_.Address.b2m16Pure c.1 = rootAllowed.ixvmVkDigest ∧
                    ∀ p m, nodeAt sel.children l c p = some m → m = c) ∨
                  (∃ cd, BoundClaim idxA c (b2m16KeyDigest blob) cd ∧
                    (c.1 = vkA ∨ Collision64 [ofBytes c.1.data.toList, ofBytes vkA.data.toList]) ∧
                    ∀ p m, 0 < p.length → p.length ≤ d → nodeAt sel.children l c p = some m →
                      (m.1 = kb ∧ _root_.Address.b2m16Pure m.1 = rootAllowed.ixvmVkDigest) ∨
                      (∃ cd', BoundClaim idxA m (b2m16KeyDigest blob) cd' ∧
                        (m.1 = vkA ∨
                          Collision64 [ofBytes m.1.data.toList, ofBytes vkA.data.toList])))) := by
          intro sls cs hfa
          induction hfa with
          | nil => exact ⟨[], trivial, fun _ => .inr fun _ h => by cases h⟩
          | @cons sl c sls cs hsl _ ihr =>
            obtain ⟨ts, htsV, htsNone⟩ := ihr
            cases hrec : sl.1 with
            | false =>
              have hbody := hsl.2
              simp only [hrec, Bool.false_eq_true, ↓reduceIte] at hbody
              have hkb : c.1 = kb := hbody.2.1
              have hvm : IsVmNode kA kV c :=
                Refine.EndToEnd.CompiledIxVMAggrChecks.vm_of_key P.pins
                  (hkb.trans (encodeKey_of_decodeKey P.decV).symm)
              have hleafNil : sel.children l c = [] :=
                sel.children_of_not_aggr l c (fun hA => by cases hA.symm.trans hvm)
              refine ⟨.leaf (_root_.Address.b2m16Pure c.1) :: ts,
                ⟨by rw [hkb]; rfl, htsV⟩, ?_⟩
              intro hf
              simp only [Ix.Cert.Aggr.findAllowedCollisionList,
                Ix.Cert.Aggr.findAllowedCollision] at hf
              rcases htsNone hf with hcol | hrestAll
              · exact .inl hcol
              · refine .inr fun c' hc' => ?_
                rcases List.mem_cons.mp hc' with rfl | hrest
                · refine .inl ⟨hkb, by rw [hkb]; rfl, fun p m hp => ?_⟩
                  cases p with
                  | nil => simp only [nodeAt, Option.some.injEq] at hp; exact hp.symm
                  | cons i _ =>
                    obtain ⟨_, hc0, _⟩ := nodeAt_cons_eq_some hp
                    simp [hleafNil] at hc0
                · exact hrestAll c' hrest
            | true =>
              have hbody := hsl.2
              simp only [hrec, ↓reduceIte] at hbody
              have hclC : BoundClaim idxA c (b2m16KeyDigest blob) sl.2 := P.idxA_eq ▸ hbody.2.2.1
              have hkdC : b2m16KeyDigest c.1.data.toList = b2m16KeyDigest vkA.data.toList :=
                congrArg StarkWire.packDigest (b2m16Prefix32_of_addr_eq (hbody.1.trans P.pinA))
              have hkeyC : c.1 = vkA ∨
                  Collision64 [ofBytes c.1.data.toList, ofBytes vkA.data.toList] := by
                rcases Refine.Aggr.FixedTraversal.align_bytes hkdC with hcol | he
                · exact .inr hcol
                · exact .inl (ByteArray.ext (Array.ext' he))
              obtain ⟨cb, ckids, hcv, _, hcNone⟩ := ih c sl.2 hclC
              refine ⟨.node rootDig cb ckids :: ts, ⟨rfl, hcv, htsV⟩, ?_⟩
              intro hf
              unfold Ix.Cert.Aggr.findAllowedCollisionList at hf
              cases hf1 : Ix.Cert.Aggr.findAllowedCollision
                  (Ix.Cert.Aggr.encodeAllowed rootAllowed) (.node rootDig cb ckids) with
              | some _ => rw [hf1] at hf; cases hf
              | none =>
                rw [hf1] at hf
                rcases hcNone hf1 with hcol | hsubC
                · exact .inl hcol
                · rcases htsNone hf with hcol | hrestAll
                  · exact .inl hcol
                  · refine .inr fun c' hc' => ?_
                    rcases List.mem_cons.mp hc' with rfl | hrest
                    · exact .inr ⟨sl.2, hclC, hkeyC, hsubC⟩
                    · exact hrestAll c' hrest
        obtain ⟨ts, htsV, htsNone⟩ := buildList slots (sel.children l n₀) hrel
        have hvalid : (Ix.Cert.Aggr.AllowedAggrTree.node rootDig (baOf blob) ts).Valid :=
          ⟨rootAllowed, hdec, hdigEq, htsV⟩
        refine ⟨baOf blob, ts, hvalid,
          Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl hvalid, ?_⟩
        intro hf
        have henc' : Ix.Cert.Aggr.encodeAllowed rootAllowed = baOf blob := henc
        have hfList : Ix.Cert.Aggr.findAllowedCollisionList
            (Ix.Cert.Aggr.encodeAllowed rootAllowed) ts = none := by
          change Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed)
            (.node rootDig (baOf blob) ts) = none at hf
          rw [henc'] at hf
          rw [findAllowedCollision_node_eq] at hf
          rwa [henc']
        rcases htsNone hfList with hcol | hcsAll
        · exact .inl hcol
        · refine .inr fun p m hpos hle hnat => ?_
          cases p with
          | nil => simp at hpos
          | cons i rest =>
            obtain ⟨c, hcGet, hrest⟩ := nodeAt_cons_eq_some hnat
            have hcMem : c ∈ sel.children l n₀ := List.mem_of_getElem? hcGet
            rcases hcsAll c hcMem with
              ⟨hkb, hdigV, honly⟩ | ⟨cd, hclC, hkeyC, hsub⟩
            · obtain rfl := honly rest m hrest
              exact .inl ⟨hkb, hdigV⟩
            · cases rest with
              | nil =>
                simp only [nodeAt, Option.some.injEq] at hrest
                subst hrest
                exact .inr ⟨cd, hclC, hkeyC⟩
              | cons j rest' =>
                exact hsub (j :: rest') m (by simp)
                  (by simp only [List.length_cons] at hle ⊢; omega) hrest
      · by_cases hfull : _root_.Address.b2m16Pure (baOf blob') = rootDig
        · obtain ⟨p', hp'⟩ := decodeAllowed_of_len144 hlen'
          have hvalid : (Ix.Cert.Aggr.AllowedAggrTree.node rootDig (baOf blob') []).Valid :=
            ⟨p', hp', hfull, trivial⟩
          have hneBA : baOf blob' ≠ Ix.Cert.Aggr.encodeAllowed rootAllowed := by
            intro h
            rw [henc] at h
            exact hbeq (by simpa [baOf] using congrArg (fun x => x.data.toList) h)
          refine ⟨baOf blob', [], hvalid,
            Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl hvalid, ?_⟩
          intro hf
          change Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed)
            (.node rootDig (baOf blob') []) = none at hf
          rw [findAllowedCollision_node_collision hneBA hfull] at hf
          cases hf
        · have hcol : Collision64 [ofBytes blob', ofBytes blob] := by
            rcases Refine.Aggr.FixedTraversal.align_bytes hdig'.symm with hc | he
            · exact hc
            · exact absurd he hbeq
          refine ⟨baOf blob, [], ⟨rootAllowed, hdec, hdigEq, trivial⟩,
            Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed hwf rfl
              ⟨rootAllowed, hdec, hdigEq, trivial⟩,
            fun _ => .inl ⟨blob', hlen', hcol⟩⟩

/-- **Backend non-mixing from distinct leaves** (reusing
`Ix.Cert.Aggr.aggr_no_mixed_backends_of_distinct_leaves`): in any valid `AllowedAggrTree` rooted at
`encodeAllowed rootAllowed` containing two distinct leaf verifying-key digests `vk₁ ≠ vk₂`
(e.g. an IxVM-A leaf and an IxVM-C leaf), `findAllowedCollision` returns a concrete
`Address.b2m16Pure` collision pair. -/
theorem fixed_aggr_no_mixed_distinct_backends
    {kb vkA : ByteArray} {idxV idxA : Nat}
    {rootBlob : ByteArray} {children : List Ix.Cert.Aggr.AllowedAggrTree}
    (hValid : (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed
        (allowedParamsOfStatic kb vkA idxV idxA)))
      rootBlob children).Valid)
    {vk₁ vk₂ : _root_.Address}
    (hMem₁ : vk₁ ∈ (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed
        (allowedParamsOfStatic kb vkA idxV idxA)))
      rootBlob children).leafVkDigests)
    (hMem₂ : vk₂ ∈ (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed
        (allowedParamsOfStatic kb vkA idxV idxA)))
      rootBlob children).leafVkDigests)
    (hNe : vk₁ ≠ vk₂) :
    match Ix.Cert.Aggr.findAllowedCollision
        (Ix.Cert.Aggr.encodeAllowed (allowedParamsOfStatic kb vkA idxV idxA))
        (.node (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed
          (allowedParamsOfStatic kb vkA idxV idxA))) rootBlob children) with
    | none => False
    | some (b₁, b₂) =>
        Ix.Cert.Aggr.IsBlake3Collision b₁ b₂ ∧
        b₁ = Ix.Cert.Aggr.encodeAllowed (allowedParamsOfStatic kb vkA idxV idxA) ∧
        b₂ ∈ (Ix.Cert.Aggr.AllowedAggrTree.node
          (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed
            (allowedParamsOfStatic kb vkA idxV idxA))) rootBlob children).allowedBlobs :=
  Ix.Cert.Aggr.aggr_no_mixed_backends_of_distinct_leaves
    (allowedParamsOfStatic_wellFormed kb vkA idxV idxA) rfl hValid hMem₁ hMem₂ hNe

/-- Failure event for `fixed_aggr_relativizedAfter_no_mixed_backends`: either some node reachable
at depth `≤ d` in `sel.children` fails `RelativizedValid` (or leaf/inner `AcceptedSound`), or
the root carries `BoundClaim idxA n₀ (b2m16KeyDigest blob) od₀` yet fails to yield a valid
`AllowedAggrTree` satisfying `Ix.Cert.Aggr.AllowedNonMixingOutcome` (and leaf/recursive key
homogeneity at depth `≤ d` whenever `findAllowedCollision = none`). -/
def FixedNonMixingFails {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children (calls k)
  let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
  let rootDig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
  (∃ p n, p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧ ¬ RelativizedValid Rk l n) ∨
  (∃ od₀, BoundClaim idxA n₀ (b2m16KeyDigest blob) od₀ ∧
    ¬ ∃ (rootBlob : ByteArray) (kids : List Ix.Cert.Aggr.AllowedAggrTree),
      let tA := Ix.Cert.Aggr.AllowedAggrTree.node rootDig rootBlob kids
      tA.Valid ∧
      Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed tA ∧
      (Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed) tA = none →
        (∀ b ∈ tA.allowedBlobs, b = Ix.Cert.Aggr.encodeAllowed rootAllowed) ∧
        (∀ vk ∈ tA.leafVkDigests, vk = rootAllowed.ixvmVkDigest) ∧
        (∀ vk₁ vk₂, vk₁ ∈ tA.leafVkDigests → vk₂ ∈ tA.leafVkDigests → vk₁ = vk₂) ∧
        ((∃ blob' : List UInt8, blob'.length = 144 ∧
            Collision64 [ofBytes blob', ofBytes blob]) ∨
          ∀ (p : List ℕ) (m : ByteNode), 0 < p.length → p.length ≤ d →
            nodeAt sel.children l n₀ p = some m →
            (m.1 = kb ∧ _root_.Address.b2m16Pure m.1 = rootAllowed.ixvmVkDigest) ∨
            (∃ cd, BoundClaim idxA m (b2m16KeyDigest blob) cd ∧
              (m.1 = vkA ∨ Collision64 [ofBytes m.1.data.toList, ofBytes vkA.data.toList])))))

private theorem not_fixedNonMixingFails_of_valid {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ)
    (hall : ∀ p n, p.length ≤ d →
      nodeAt (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children l n₀ p =
        some n →
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
        l n) :
    ¬ FixedNonMixingFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls k
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children n₀ d l := by
  rintro (⟨p, n, hp, hn, hnv⟩ | ⟨od₀, hcl₀, hno⟩)
  · exact hnv (hall p n hp hn)
  · obtain ⟨rootBlob, kids, hval, hout, hnone⟩ :=
      allowedTree_of_fixedNodeAt (sysV := sysV) (TV := TV) P hchkA hsA linkA l d n₀ od₀ hcl₀
    refine hno ⟨rootBlob, kids, hval, hout, fun hf => ?_⟩
    have hout' := hout
    unfold Ix.Cert.Aggr.AllowedNonMixingOutcome at hout'
    rw [hf] at hout'
    refine ⟨hout'.1, hout'.2, fun vk₁ vk₂ h1 h2 => (hout'.2 vk₁ h1).trans (hout'.2 vk₂ h2).symm,
      hnone hf⟩

/-- **123-bit post-setup relativized-ROM backend non-mixing capstone** (oracle-consistent form):
outside probability `((NS + Q) + V.queries + max (W true) (W false)) / 2^123 + 1 / 2^256`, every
reachable node up to depth `d` is `RelativizedValid` and every root carrying `b2m16KeyDigest blob`
determines a valid `AllowedAggrTree` satisfying `Ix.Cert.Aggr.AllowedNonMixingOutcome` (so either
every `kind = 1` node uses `encodeAllowed rootAllowed`, every `kind = 0` leaf uses
`rootAllowed.ixvmVkDigest`, and no two leaves carry distinct backend VK digests such as IxVM-A
and IxVM-C, or `findAllowedCollision` returns a concrete `Address.b2m16Pure` collision). -/
theorem fixed_aggr_relativizedAfter_no_mixed_backends
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        FixedNonMixingFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_pcd_bits_123 P hchkA hsA linkA hchkV hsV s₀ calls hRel
    (FixedNonMixingFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls) d
    (fun k l n₀ hall _ _ => not_fixedNonMixingFails_of_valid P hchkA hsA linkA calls k l n₀ d hall)
    adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_no_mixed_backends` (no `+ 1 / 2 ^ 256`). -/
theorem fixed_aggr_relativizedAfter_no_mixed_backends_logged
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        FixedNonMixingFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_pcd_logged_bits_123 P hchkA hsA linkA hchkV hsV s₀ calls hRel
    (FixedNonMixingFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls) d
    (fun k l n₀ hall _ _ => not_fixedNonMixingFails_of_valid P hchkA hsA linkA calls k l n₀ d hall)
    adv hQ root hW

private theorem aggrClaimMeaning_of_joinTree {Env : Type u} {α β γ δ ι leaf : Type}
    {sem : Ix.Cert.Aggr.ClaimSemantics Env α β γ δ ι}
    {mode : _root_.Aggr.ValidatorMode δ} {Ax : β → Prop}
    {EvalA : γ → Prop} {Linked : ι → Prop}
    {subj asm : leaf → α → Prop} {S A : α → Prop}
    (jt : _root_.Aggr.JoinTree subj asm S A)
    (hLeaves : ∀ lf ∈ jt.leaves,
      Ix.Cert.Aggr.AggrClaimMeaning sem mode Ax (subj lf) (asm lf) EvalA Linked) :
    Ix.Cert.Aggr.AggrClaimMeaning sem mode Ax S A EvalA Linked := by
  induction jt with
  | leaf lf => exact hLeaves lf List.mem_cons_self
  | wrap hS hA _ ih =>
    have hSeq : _ = _ := funext fun x => propext (hS x)
    have hAeq : _ = _ := funext fun x => propext (hA x)
    rw [← hSeq, ← hAeq]
    exact ih hLeaves
  | join _ _ hJoin ihL ihR =>
    exact Ix.Cert.Aggr.aggrClaimMeaning_pair_compose_of_subsets
      hJoin.subjects_iff hJoin.left_preserved
      (fun x hx => hJoin.right_sub hx) hJoin.assumptions_sub
      (fun _ h => h) (fun _ h => h)
      (ihL fun lf h => hLeaves lf (List.mem_append_left _ h))
      (ihR fun lf h => hLeaves lf (List.mem_append_right _ h))

/-- Lift a valid `CheckEnv`-joinable `TreeRel` into `Ix.Cert.Aggr.AggrClaimMeaning` across all 11
`Aggr.ValidatorMode`s via `fixedTraversal_checkEnv_joinTree` and
`Ix.Cert.Aggr.aggrClaimMeaning_pair_compose_of_subsets` (no global `WellFounded` dependency
hypothesis). -/
theorem fixedTraversal_aggrClaimMeaning_of_joinTree {Env : Type u}
    {sem : Ix.Cert.Aggr.IxClaimSemantics Env}
    {mode : _root_.Aggr.ValidatorMode _root_.Address} {Ax : _root_.Address → Prop}
    {EvalA : Ix.DynamicLink.EvalAssumption → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {s : Generic.Source Fp} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : AggregateSpec.PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Ix.Cert.Aggr.AggrClaimMeaning sem mode Ax (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)
        EvalA Linked) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    Ix.Cert.Aggr.AggrClaimMeaning sem mode Ax (stmtSubjects dec od) (stmtAssumptions dec od)
      EvalA Linked := by
  have hB := hvSum.b2m16BindingOn nc hnoZero
  let dec := canonicalAggrDecodersOn64 sum.preimages
  let jt := fixedTraversal_checkEnv_joinTree hvSum t hvt hpre hce nc hnoZero
  have hlf : jt.leaves = t.checkEnvLeaves :=
    t.toJoinTree_leaves dec (canonicalAggrDecodersOn64_commitments hB)
      (canonicalAggrDecodersOn64_wireStmts hB) hvt hpre hce
  exact aggrClaimMeaning_of_joinTree jt (fun lf h => hLeaves lf (hlf ▸ h))

/-- Tree-order cut composition for `Ix.Cert.Aggr.CondExtension` via
`fixedTraversal_cut_compose_of_joinTree`. -/
theorem fixedTraversal_condExtension_of_joinTree {Env : Type u}
    {sem : Ix.Cert.Aggr.IxClaimSemantics Env}
    {b : _root_.Address} {Ax : _root_.Address → Prop}
    {EvalA : Ix.DynamicLink.EvalAssumption → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {s : Generic.Source Fp} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : AggregateSpec.PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Ix.Cert.Aggr.CondExtension sem b Ax (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)
        EvalA Linked) :
    let dec := canonicalAggrDecodersOn64 sum.preimages
    Ix.Cert.Aggr.CondExtension sem b Ax (stmtSubjects dec od) (stmtAssumptions dec od)
      EvalA Linked :=
  fixedTraversal_cut_compose_of_joinTree
    (Holds := fun S A => Ix.Cert.Aggr.CondExtension sem b Ax S A EvalA Linked)
    (fun hS hA h X₀ hM hAx hA' hE hL =>
      let ⟨X, hExt, hMX, hCon, hCont⟩ := h X₀ hM hAx (fun x hx => hA' x (hA x hx)) hE hL
      ⟨X, hExt, hMX, hCon, fun x hx => hCont x (hS x hx)⟩)
    (fun hAR hL hR =>
      Ix.Cert.Aggr.CondExtension.pair_compose (fun _ h => h) (fun _ h => h) hAR
        (fun _ h => h) (fun _ h => h) hL hR)
    hvSum t hvt hpre hce nc hnoZero hLeaves

/-- Closed-root specialization of `fixedTraversal_condExtension_of_joinTree` via
`fixedTraversal_cut_compose_of_joinTree_closed`. -/
theorem fixedTraversal_condExtension_of_joinTree_closed {Env : Type u}
    {sem : Ix.Cert.Aggr.IxClaimSemantics Env}
    {b : _root_.Address} {Ax : _root_.Address → Prop}
    {EvalA : Ix.DynamicLink.EvalAssumption → Prop}
    {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop}
    {s : Generic.Source Fp} {kb vkA : ByteArray} {ixvmTbl : FlatIxvmTables}
    {kA kV : Key} {idxA idxV : Nat} {blob : List UInt8}
    {sum : TreeSummaryRel s} {od : Digest32Words}
    (hvSum : TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum)
    (t : TreeRel od)
    (hvt : TreeRelValid kb ixvmTbl (params blob) (b2m16KeyDigest blob) t)
    (hpre : AggregateSpec.PreimagesIn t.preimages sum.preimages)
    (hce : IsCheckEnvJoinTree t)
    (nc : ¬ Collision64 sum.hashed)
    (hnoZero : NoZeroMerkleOn sum.preimages)
    (hEmpty : ∀ x, ¬ stmtAssumptions (canonicalAggrDecodersOn64 sum.preimages) od x)
    (hLeaves : ∀ lf ∈ t.checkEnvLeaves,
      let dec := canonicalAggrDecodersOn64 sum.preimages
      Ix.Cert.Aggr.CondExtension sem b Ax (stmtSubjects dec lf.1) (stmtAssumptions dec lf.1)
        EvalA Linked) :
    Ix.Cert.Aggr.CondExtension sem b Ax
      (stmtSubjects (canonicalAggrDecodersOn64 sum.preimages) od)
      (fun _ => False) EvalA Linked :=
  fixedTraversal_cut_compose_of_joinTree_closed
    (Holds := fun S A => Ix.Cert.Aggr.CondExtension sem b Ax S A EvalA Linked)
    (fun hS hA h X₀ hM hAx hA' hE hL =>
      let ⟨X, hExt, hMX, hCon, hCont⟩ := h X₀ hM hAx (fun x hx => hA' x (hA x hx)) hE hL
      ⟨X, hExt, hMX, hCon, fun x hx => hCont x (hS x hx)⟩)
    (fun hAR hL hR =>
      Ix.Cert.Aggr.CondExtension.pair_compose (fun _ h => h) (fun _ h => h) hAR
        (fun _ h => h) (fun _ h => h) hL hR)
    hvSum t hvt hpre hce nc hnoZero hEmpty hLeaves

/-! ## Section 4: 19-Shape `TreeRel` / `AggrDerivation19` & `VSet.{u}` / `no-False` Capstones -/

/-- Rooted unlinked 19-shape summary outcome combining `extract_tree_rel`,
`fixedTraversal_aggrDerivation19_sound_deterministic`, and
`Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`, with explicit `Collision` and `NoZeroMerkleOn`
escapes and explicit linkage of every trace to `VerifiedNodeWeak` in log `l`. -/
def FixedTree19Outcome {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (sem : AggrSem)
    (Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (l : Log ByteAns) (n₀ : ByteNode) (od : Digest32Words) : Prop :=
  let readRel := fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l
  let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
  let rootDig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
  (∃ (rootBlob : ByteArray) (kids : List Ix.Cert.Aggr.AllowedAggrTree),
    let tA := Ix.Cert.Aggr.AllowedAggrTree.node rootDig rootBlob kids
    tA.Valid ∧ Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed tA) ∧
  ∃ sum : TreeSummaryRel s,
    (∀ cs ∈ sum.traces, ∃ m step, readRel m = some step ∧ step.cs = cs ∧
      VerifiedNodeWeak idxA l m
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)) ∧
    (∃ st, readRel n₀ = some st ∧ st.cs ∈ sum.traces) ∧
    (Collision64 sum.hashed ∨
      ¬ NoZeroMerkleOn sum.preimages ∨
      (TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum ∧
        ∃ t : TreeRel od,
          TreeRelValid kb tbl (params blob) (b2m16KeyDigest blob) t ∧
          t.preimages = sum.preimages ∧
          t.leaves = sum.leaves ∧
          (let tA := allowedTreeOfTreeRel rootAllowed t
           let wrapped := Ix.Cert.Aggr.AllowedAggrTree.node rootDig
             (Ix.Cert.Aggr.encodeAllowed rootAllowed) [tA]
           tA.leafVkDigests = t.leaves.map (fun lf => _root_.Address.b2m16Pure lf.2.1) ∧
           (∀ b ∈ wrapped.allowedBlobs, b = Ix.Cert.Aggr.encodeAllowed rootAllowed) ∧
           (∀ vk ∈ wrapped.leafVkDigests, vk = rootAllowed.ixvmVkDigest) ∧
           Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed wrapped) ∧
          (FixedLeafProps sem kb kA kV idxV sum.preimages
                (canonicalAggrDecodersOn64 sum.preimages) →
            t.EvalPreimagesIn sum.preimages →
            ∀ {mode : _root_.Aggr.ValidatorMode _root_.Address}
              {S Ax : _root_.Address → Prop},
              mode.isBindingDischarged = true →
              (canonicalAggrDecodersOn64 sum.preimages).stmtOfDigest od =
                .checkEnv mode S (fun _ => False) Ax (fun _ => False) (fun _ => False) →
              ∀ x, S x → Valid mode.bindingOf Ax x)))

/-- Failure event for `fixed_aggr_relativizedAfter_tree19_sound_bits_123`. -/
def FixedTree19Fails {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (sem : AggrSem)
    (Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop)
    (k : Digest × Digest) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
  let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children (calls k)
  (∃ p n, p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧
    (¬ RelativizedValid Rk l n ∨
     (IsVmNode kA kV n ∧
       ¬ Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
           idxV n) ∨
     (¬ IsVmNode kA kV n ∧ ¬ FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (ch l n)))) ∨
  (∃ od, TreeClosedRel (fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l)
      vkA blob d n₀ od ∧
    ¬ FixedTree19Outcome (sysV := sysV) (TV := TV) P hchkA hsA linkA sem Valid l n₀ od)

private theorem not_fixedTree19Fails_of_valid {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ)
    (hall : ∀ p n, p.length ≤ d →
      nodeAt (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        l n₀ p = some n →
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l n)
    (hleaf : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      IsVmNode kA kV n →
      Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV n)
    (hinner : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      ¬ IsVmNode kA kV n →
      FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
        ((fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children l' n)) :
    ¬ FixedTree19Fails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid k
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        n₀ d l := by
  rintro (⟨p, n, hp, hn, hbad | ⟨hV, hnv⟩ | ⟨hnV, hni⟩⟩ | ⟨od, hclosed, hno⟩)
  · exact hbad (hall p n hp hn)
  · exact hnv (hleaf l n (hall p n hp hn) hV)
  · exact hni (hinner l n (hall p n hp hn) hnV)
  · obtain ⟨sum, htr, hroot, hres⟩ := extract_tree_rel P hclosed
    have hcl₀ : BoundClaim idxA n₀ (b2m16KeyDigest blob) od := by
      cases d with
      | zero => exact False.elim hclosed
      | succ _ =>
        obtain ⟨_, step, _, had, hod, _⟩ := hclosed
        rw [← had, ← hod]
        exact step.claim
    obtain ⟨rootBlob, kids, hvalA, houtA, _⟩ :=
      allowedTree_of_fixedNodeAt (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
        l d n₀ od hcl₀
    refine hno ⟨⟨rootBlob, kids, hvalA, houtA⟩, sum, fun cs hcs => ?_, hroot, ?_⟩
    · obtain ⟨m, st, hm, he⟩ := htr cs hcs
      exact ⟨m, st, hm, he,
        (fixedWeakReadRel_eq_some (sysV := sysV) (TV := TV) P hchkA hsA linkA hm).1⟩
    · rcases hres with hcol | ⟨hvSum, t, hvt, hpre, hlfEq⟩
      · exact .inl hcol
      · by_cases hnz : NoZeroMerkleOn sum.preimages
        · by_cases nc : Collision64 sum.hashed
          · exact .inl nc
          · refine .inr (.inr ⟨hvSum, t, hvt, hpre, hlfEq, ?_, ?_⟩)
            · have hnm := allowedTreeOfTreeRel_nonMixing (kb := kb) (vkA := vkA) (idxA := idxA) t
                (fun lf h => hvSum.leavesValid lf (hlfEq ▸ h))
              exact ⟨hnm.2.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2⟩
            · intro props hev _ _ _ hDis hRootStmt
              exact fixedTraversal_aggrDerivation19_sound_deterministic hLeafWf hBatchWf hStep
                hvSum t hvt (by rw [hpre]; exact AggregateSpec.preimagesIn_refl _)
                (by rw [hlfEq]) hev nc hnz props hDis hRootStmt
        · exact .inr (.inl hnz)

/-- **19-shape unlinked relativized-ROM aggregation capstone (123 bits, oracle-consistent form).**
Combines `twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123` with
`FixedTraversalRel.extract_tree_rel`, `fixedTraversal_aggrDerivation19_sound_deterministic`, and
`Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`, with explicit `Collision` and `NoZeroMerkleOn`
escapes and zero `ChildKnowledgeAfter`. -/
theorem fixed_aggr_relativizedAfter_tree19_sound_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        FixedTree19Fails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid rl.1.1.1 sel.children (root rl.1.1) d
          rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_pcd_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀ calls hRel
    (FixedTree19Fails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTree19Fails_of_valid P hchkA hsA linkA calls hLeafWf hBatchWf hStep k l n₀ d
        hall hleaf hinner)
    adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_tree19_sound_bits_123` (no `+ 1 / 2 ^ 256`). -/
theorem fixed_aggr_relativizedAfter_tree19_sound_logged_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax x, sem.Checked b Ax (fun _ => False) (fun _ => False) x →
      (∀ y, sem.Dep x y → Valid b Ax y) → Valid b Ax x)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        FixedTree19Fails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_pcd_logged_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀
    calls hRel (FixedTree19Fails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTree19Fails_of_valid P hchkA hsA linkA calls hLeafWf hBatchWf hStep k l n₀ d
        hall hleaf hinner)
    adv hQ root hW

/-- Rooted linked Mode-3a 19-shape summary outcome combining `extract_tree_rel`,
`fixedTraversal_aggrDerivation19_linked_sound_deterministic`, and
`Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`. -/
def FixedTree19LinkedOutcome {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (sem : AggrSem)
    (Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (l : Log ByteAns) (n₀ : ByteNode) (od : Digest32Words) : Prop :=
  let readRel := fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l
  let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
  let rootDig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
  (∃ (rootBlob : ByteArray) (kids : List Ix.Cert.Aggr.AllowedAggrTree),
    let tA := Ix.Cert.Aggr.AllowedAggrTree.node rootDig rootBlob kids
    tA.Valid ∧ Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed tA) ∧
  ∃ sum : TreeSummaryRel s,
    (∀ cs ∈ sum.traces, ∃ m step, readRel m = some step ∧ step.cs = cs ∧
      VerifiedNodeWeak idxA l m
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)) ∧
    (∃ st, readRel n₀ = some st ∧ st.cs ∈ sum.traces) ∧
    (Collision64 sum.hashed ∨
      ¬ NoZeroMerkleOn sum.preimages ∨
      (TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum ∧
        ∃ t : TreeRel od,
          TreeRelValid kb tbl (params blob) (b2m16KeyDigest blob) t ∧
          t.preimages = sum.preimages ∧
          t.leaves = sum.leaves ∧
          (let tA := allowedTreeOfTreeRel rootAllowed t
           let wrapped := Ix.Cert.Aggr.AllowedAggrTree.node rootDig
             (Ix.Cert.Aggr.encodeAllowed rootAllowed) [tA]
           tA.leafVkDigests = t.leaves.map (fun lf => _root_.Address.b2m16Pure lf.2.1) ∧
           (∀ b ∈ wrapped.allowedBlobs, b = Ix.Cert.Aggr.encodeAllowed rootAllowed) ∧
           (∀ vk ∈ wrapped.leafVkDigests, vk = rootAllowed.ixvmVkDigest) ∧
           Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed wrapped) ∧
          (FixedLeafProps sem kb kA kV idxV sum.preimages
                (canonicalAggrDecodersOn64 sum.preimages) →
            t.EvalPreimagesIn sum.preimages →
            ∀ {b : _root_.Address} {S Ax : _root_.Address → Prop}
              {Linked : Ix.DynamicLink.LinkedCircuitEntry → Prop},
              (canonicalAggrDecodersOn64 sum.preimages).stmtOfDigest od =
                .checkEnv (.linked b) S (fun _ => False) Ax (fun _ => False) Linked →
              ∀ x, S x → Valid b Ax Linked x)))

/-- Failure event for `fixed_aggr_relativizedAfter_tree19_linked_sound_bits_123`. -/
def FixedTree19LinkedFails {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (sem : AggrSem)
    (Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop)
    (k : Digest × Digest) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
  let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children (calls k)
  (∃ p n, p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧
    (¬ RelativizedValid Rk l n ∨
     (IsVmNode kA kV n ∧
       ¬ Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
           idxV n) ∨
     (¬ IsVmNode kA kV n ∧ ¬ FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (ch l n)))) ∨
  (∃ od, TreeClosedRel (fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l)
      vkA blob d n₀ od ∧
    ¬ FixedTree19LinkedOutcome (sysV := sysV) (TV := TV) P hchkA hsA linkA sem Valid l n₀ od)

private theorem not_fixedTree19LinkedFails_of_valid {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ)
    (hall : ∀ p n, p.length ≤ d →
      nodeAt (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        l n₀ p = some n →
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l n)
    (hleaf : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      IsVmNode kA kV n →
      Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV n)
    (hinner : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      ¬ IsVmNode kA kV n →
      FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
        ((fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children l' n)) :
    ¬ FixedTree19LinkedFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid k
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        n₀ d l := by
  rintro (⟨p, n, hp, hn, hbad | ⟨hV, hnv⟩ | ⟨hnV, hni⟩⟩ | ⟨od, hclosed, hno⟩)
  · exact hbad (hall p n hp hn)
  · exact hnv (hleaf l n (hall p n hp hn) hV)
  · exact hni (hinner l n (hall p n hp hn) hnV)
  · obtain ⟨sum, htr, hroot, hres⟩ := extract_tree_rel P hclosed
    have hcl₀ : BoundClaim idxA n₀ (b2m16KeyDigest blob) od := by
      cases d with
      | zero => exact False.elim hclosed
      | succ _ =>
        obtain ⟨_, step, _, had, hod, _⟩ := hclosed
        rw [← had, ← hod]
        exact step.claim
    obtain ⟨rootBlob, kids, hvalA, houtA, _⟩ :=
      allowedTree_of_fixedNodeAt (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
        l d n₀ od hcl₀
    refine hno ⟨⟨rootBlob, kids, hvalA, houtA⟩, sum, fun cs hcs => ?_, hroot, ?_⟩
    · obtain ⟨m, st, hm, he⟩ := htr cs hcs
      exact ⟨m, st, hm, he,
        (fixedWeakReadRel_eq_some (sysV := sysV) (TV := TV) P hchkA hsA linkA hm).1⟩
    · rcases hres with hcol | ⟨hvSum, t, hvt, hpre, hlfEq⟩
      · exact .inl hcol
      · by_cases hnz : NoZeroMerkleOn sum.preimages
        · by_cases nc : Collision64 sum.hashed
          · exact .inl nc
          · refine .inr (.inr ⟨hvSum, t, hvt, hpre, hlfEq, ?_, ?_⟩)
            · have hnm := allowedTreeOfTreeRel_nonMixing (kb := kb) (vkA := vkA) (idxA := idxA) t
                (fun lf h => hvSum.leavesValid lf (hlfEq ▸ h))
              exact ⟨hnm.2.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2⟩
            · intro props hev _ _ _ _ hRootStmt
              exact fixedTraversal_aggrDerivation19_linked_sound_deterministic hLeafWf hBatchWf
                hStep hvSum t hvt (by rw [hpre]; exact AggregateSpec.preimagesIn_refl _)
                (by rw [hlfEq]) hev nc hnz props hRootStmt
        · exact .inr (.inl hnz)

/-- **19-shape linked Mode-3a relativized-ROM aggregation capstone (123 bits, oracle-consistent
form).** Linked twin of `fixed_aggr_relativizedAfter_tree19_sound_bits_123`. -/
theorem fixed_aggr_relativizedAfter_tree19_linked_sound_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        FixedTree19LinkedFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid rl.1.1.1 sel.children (root rl.1.1)
          d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_pcd_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀ calls hRel
    (FixedTree19LinkedFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTree19LinkedFails_of_valid P hchkA hsA linkA calls hLeafWf hBatchWf hStep k l n₀ d
        hall hleaf hinner)
    adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_tree19_linked_sound_bits_123`. -/
theorem fixed_aggr_relativizedAfter_tree19_linked_sound_logged_bits_123
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    {sem : AggrSem} {batchClaim : BatchClaimTy}
    {Valid : _root_.Address → (_root_.Address → Prop) →
      (Ix.DynamicLink.LinkedCircuitEntry → Prop) → _root_.Address → Prop}
    (hLeafWf : ∀ mode S A Ax EvalA, _root_.Aggr.LeafValid19 sem mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hBatchWf : ∀ batchId mode S A Ax EvalA, batchClaim batchId mode S A Ax EvalA →
      WellFounded (fun y x => S x ∧ S y ∧ ¬ A y ∧ sem.Dep x y))
    (hStep : ∀ b Ax Linked x, sem.Checked b Ax (fun _ => False) Linked x →
      (∀ y, sem.Dep x y → Valid b Ax Linked y) → Valid b Ax Linked x)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        FixedTree19LinkedFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_pcd_logged_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀
    calls hRel (FixedTree19LinkedFails (sysV := sysV) (TV := TV) P hchkA hsA linkA calls sem Valid) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTree19LinkedFails_of_valid P hchkA hsA linkA calls hLeafWf hBatchWf hStep k l n₀ d
        hall hleaf hinner)
    adv hQ root hW

/-- Convert a `CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39)` leaf statement into
`CompiledIxVMLeafValidFullVSet hΩ` given any compiled-IxVM leaf soundness theorem `hLeafSound`
(directly matching `CompiledIxVMAggrE2E.compiled_ixvm_leaf_sound_withCap_fromExport_perChip` and
`CompiledIxVMOuterExtractAuto.compiled_ixvm_leaf_sound_driver_pinned_fused_stream_fromExport_perChip_auto`). -/
theorem compiledIxVMLeafValidFullVSet_of_leafSound
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {kA kV : Key} {sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxV : ℕ}
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    {n : ByteNode}
    (hStmt : CompiledIxVMAggrE2E.VmChildStatementWithCap (2 ^ 39) kA kV sysV TV idxV n) :
    CompiledIxVMAggrE2E.CompiledIxVMLeafValidFullVSet hΩ kA kV idxV n :=
  CompiledIxVMAggrE2E.compiledIxVMLeafValidFullVSet_of_valid hΩ
    (fun hV dd hcl => hLeafSound (hStmt hV dd hcl))

private theorem fixed_aggr_relativizedAfter_fullVSet_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hLift : ∀ l n₀,
      ¬ CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
          (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children n₀ d l →
      ¬ Fails (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        Fails sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  have hprune := fixedWeakSelector_pruneLeaves sel
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
    P.decA hchkA hsA P.decV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_fixed_weakM_compiledCap P hchkA hsA linkA hchkV hsV (calls k))
    (fun _ => Fails) d
    (fun k l n₀ hall hleaf _ _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ¬ Fails (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall ⊢
      exact hLift l n₀
        (CompiledIxVMAggrE2E.not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall
          fun l' n hv hV => compiledIxVMLeafValidFullVSet_of_leafSound hΩ hLeafSound
            (hleaf l' n hv hV)))
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

private theorem fixed_aggr_relativizedAfter_fullVSet_logged_core
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (Fails : (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ → Log ByteAns → Prop)
    (d : ℕ)
    (hLift : ∀ l n₀,
      ¬ CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
          (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children n₀ d l →
      ¬ Fails (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        Fails sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
  have hprune := fixedWeakSelector_pruneLeaves sel
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123
    P.decA hchkA hsA P.decV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_fixed_weakM_compiledCap P hchkA hsA linkA hchkV hsV (calls k))
    (fun _ => Fails) d
    (fun k l n₀ hall hleaf _ _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ¬ Fails (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall ⊢
      exact hLift l n₀
        (CompiledIxVMAggrE2E.not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall
          fun l' n hv hV => compiledIxVMLeafValidFullVSet_of_leafSound hΩ hLeafSound
            (hleaf l' n hv hV)))
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-- **Fixed-key 123-bit post-setup relativized-ROM `VSet.{u}` consistency & 3-way run-hashed
`no-False` capstone** (`CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails`, covering single-leaf
and two-run `Binding + Check` / `Binding + CheckEnv` `no-False`), with explicit
`hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` and named `hLeafSound`. -/
theorem fixed_aggr_relativizedAfter_vset_no_False_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV sel.children
          (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_fullVSet_core hΩ P hchkA hsA linkA hchkV hsV hLeafSound s₀ calls
    hRel (CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) d
    (fun _ _ h => h) adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_vset_no_False_bits_123` (no `+ 1 / 2 ^ 256`). -/
theorem fixed_aggr_relativizedAfter_vset_no_False_logged_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV sel.children
          (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_fullVSet_logged_core hΩ P hchkA hsA linkA hchkV hsV hLeafSound s₀
    calls hRel (CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) d
    (fun _ _ h => h) adv hQ root hW

/-- **Sharded `TopoShardOrdered` `VSet.{u}` twin** of
`fixed_aggr_relativizedAfter_vset_no_False_bits_123`, reusing
`CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails` and
`CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedTopoFails_of_not_fullFails`. -/
theorem fixed_aggr_relativizedAfter_sharded_topoOrdered_vset_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries
          Dep kA kV idxV sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_fullVSet_core hΩ P hchkA hsA linkA hchkV hsV hLeafSound s₀ calls
    hRel (CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀
      entries Dep kA kV idxV) d
    (fun _ _ h => CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)
    adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_sharded_topoOrdered_vset_bits_123`. -/
theorem fixed_aggr_relativizedAfter_sharded_topoOrdered_vset_logged_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (cfg : Ix.Cert.Aggr.CompiledLeaf.CompiledLeafConfig)
    (view : IxVM.Refinement.View) (hashedBlobs refs : List ByteArray)
    (b₀ : _root_.Address) (entries : List Ix.Cert.Aggr.CompiledLeaf.CompiledShardEntry)
    (Dep : _root_.Address → _root_.Address → Prop)
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀ entries
          Dep kA kV idxV sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_fullVSet_logged_core hΩ P hchkA hsA linkA hchkV hsV hLeafSound s₀
    calls hRel (CompiledIxVMAggrE2E.PcdCompiledLeafShardedTopoFails hΩ cfg view hashedBlobs refs b₀
      entries Dep kA kV idxV) d
    (fun _ _ h => CompiledIxVMAggrE2E.not_pcdCompiledLeafShardedTopoFails_of_not_fullFails hΩ h)
    adv hQ root hW

/-- **Generic (envelope-based / dynamic-key) `VSet.{u}` consistency & 3-way run-hashed `no-False`
123-bit relativized-ROM capstone** with explicit `hΩ : Ix.Kernel.VSet.OmegaUniverses.{u}` and
named `hLeafSound`. -/
theorem generic_aggr_relativizedAfter_vset_no_False_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Generic.Source Fp} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {idxA idxV : ℕ}
    (hdecA : decodeKey vkA = some kA)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (hdecV : decodeKey vkV = some kV)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary vkV TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (hLeafSound : ∀ {pre : BatchPreamble Cryptix.CertiFRI.P3.Goldilocks Digest} {d : Ix.Cert.IxVMBridge.Digest16},
      CompiledIxVMAggrE2E.LeafFactsWithCap (2 ^ 39) kV sysV TV idxV d pre →
      @IxCCAiur.IxVM.CompiledChain.IxVMCompiledConclusion.{u + 1} Ix.Kernel.VSet.{u}
        (Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ) d)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
          hdecA hchkA hsA linkA unitA hEntry).children (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hdecA hchkA hsA linkA unitA hEntry
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV sel.children
          (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
    hdecA hchkA hsA linkA unitA hEntry
  have hprune := sel.pruneLeaves_children
  have hcore := twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
    hdecA hchkA hsA hdecV hchkV hsV s₀ idxA (fun _ => sel.children) calls hRel
    (fun k => acceptedSound_generic_weakM_compiledCap (idxV := idxV) hdecA hchkA hsA linkA unitA
      hEntry hdecV hchkV hsV (calls k))
    (fun _ => CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV) d
    (fun k l n₀ hall hleaf _ _ => by
      change ∀ p n, p.length ≤ d →
        nodeAt (pruneLeaves (IsVmNode kA kV) sel.children) l n₀ p = some n → _ at hall
      change ¬ CompiledIxVMAggrE2E.CompiledIxVMVSetFullConsumerFails hΩ kA kV idxV
        (pruneLeaves (IsVmNode kA kV) sel.children) n₀ d l
      rw [hprune] at hall ⊢
      exact CompiledIxVMAggrE2E.not_compiledIxVMVSetFullConsumerFails_of_valid hΩ hall
        fun l' n hv hV => compiledIxVMLeafValidFullVSet_of_leafSound hΩ hLeafSound
          (hleaf l' n hv hV))
    adv hQ root hW
  have hpruneR : ∀ k, pruneLeaves (IsVmNode kA kV)
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)).children = sel.children := fun _ => hprune
  simpa only [hpruneR] using hcore

/-! ## Section 5: Non-Vacuity Witnesses, Negative Controls, & Axiom Guards -/

/-- **Combined non-vacuity witness:** simultaneously instantiates the post-setup relativized-ROM
PCD chain (`setupBoundChain_relativizedAfter_pcd_nonvacuous`, with acceptance and consistency
probability `1` and failure bound `1 / 2 ^ 256 < 1`), the 2-level `AllowedAggrTree` non-mixing
witness (`allowedNonMixing_nonVacuity_witness`), and the `ClaimSemantics` pair-composition and
binding-discharge witness (`finsetClaimSemantics_pair_and_discharge_witness`). -/
theorem relativizedAfter_and_nonMixing_nonvacuous (d : ℕ) :
    (let p : Ix.Cert.Aggr.AllowedParams :=
      { ixvmVkDigest := ⟨⟨Array.replicate 64 1⟩⟩
        verifyIdx := 7
        selfVkDigest := ⟨⟨Array.replicate 64 2⟩⟩
        aggrIdx := 13 }
     let blob := Ix.Cert.Aggr.encodeAllowed p
     let dig := _root_.Address.b2m16Pure blob
     let t := Ix.Cert.Aggr.AllowedAggrTree.node dig blob
       [.leaf p.ixvmVkDigest, Ix.Cert.Aggr.AllowedAggrTree.node dig blob [.leaf p.ixvmVkDigest]]
     p.WellFormed ∧ blob.size = 144 ∧ t.Valid ∧
       Ix.Cert.Aggr.findAllowedCollision blob t = none ∧
       Ix.Cert.Aggr.AllowedNonMixingOutcome p t) ∧
    (∃ X : Finset Nat,
      Ix.Cert.Aggr.finsetClaimSemantics.Model 0 X ∧
      Ix.Cert.Aggr.finsetClaimSemantics.Consistent X ∧
      Ix.Cert.Aggr.finsetClaimSemantics.EnvContains 0 X
        (fun x => (x = 1 ∨ x = 2) ∨ (x = 2 ∨ x = 3))) ∧
    (let Leaf : Option (ℕ × Digest × Digest) → Prop :=
      fun n => match n with | some (0, _, _) => True | _ => False
     let TreeFails : (Log Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns →
         Option (ℕ × Digest × Digest) → List (Option (ℕ × Digest × Digest))) →
         Option (ℕ × Digest × Digest) → ℕ → Log Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns → Prop :=
       fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧
         m.isSome ≠ true
     let adv : Digest → OracleComp Ix.Cert.Aggr.RelativizedRomSetup.TwoSlotAns Digest :=
       fun _ => Cryptix.CertiFRI.Oracle.OracleComp.query true
     let root : Digest × Digest → Option (ℕ × Digest × Digest) := fun p => some (d, p.1, p.2)
     prob (fun rl l' => rl.1.2 = true ∧
         ∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent
             (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1)
             rl.2 (root rl.1.1) d G)
       (resolveTreeAfter Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem d
         (fun r => r.1.1) (fun r => root r.1)
         (experiment Ix.Cert.Aggr.RelativizedRomSetup.setupBoundVerifier
           (afterSetup Ix.Cert.Aggr.RelativizedRomSetup.setupSlot adv) root)) [] = 1 ∧
     prob (fun rl l' => rl.1.2 = true ∧
         (∃ G : Bool → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent
             (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1)
             rl.2 (root rl.1.1) d G) ∧
         TreeFails (pruneLeaves Leaf
             (Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem rl.1.1.1).children)
           (root rl.1.1) d rl.2)
       (resolveTreeAfter Ix.Cert.Aggr.RelativizedRomSetup.setupBoundSystem d
         (fun r => r.1.1) (fun r => root r.1)
         (experiment Ix.Cert.Aggr.RelativizedRomSetup.setupBoundVerifier
           (afterSetup Ix.Cert.Aggr.RelativizedRomSetup.setupSlot adv) root)) [] ≤
       1 / (2 : ℝ) ^ 256 ∧
     (1 : ℝ) / (2 : ℝ) ^ 256 < 1) := by
  have hpcd := Ix.Cert.Aggr.RelativizedRomSetup.setupBoundChain_relativizedAfter_pcd_nonvacuous d
  exact ⟨Ix.Cert.Aggr.allowedNonMixing_nonVacuity_witness,
    Ix.Cert.Aggr.finsetClaimSemantics_pair_and_discharge_witness,
    hpcd.1, hpcd.2.1, hpcd.2.2.1⟩

/-- **Negative control (mixed IxVM-A and IxVM-C leaves):** for any well-formed `rootAllowed` and
any valid `AllowedAggrTree` rooted at `encodeAllowed rootAllowed`, having both an IxVM-A leaf
digest and a distinct IxVM-C leaf digest without `findAllowedCollision` returning a `Address.b2m16Pure`
collision is impossible. -/
theorem not_mixed_ixvmA_ixvmC_without_collision
    {rootAllowed : Ix.Cert.Aggr.AllowedParams} (hWf : rootAllowed.WellFormed)
    {rootBlob : ByteArray} {children : List Ix.Cert.Aggr.AllowedAggrTree}
    (hValid : (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
      rootBlob children).Valid)
    {vkIxvmA vkIxvmC : _root_.Address} (hDistinct : vkIxvmA ≠ vkIxvmC)
    (hMemA : vkIxvmA ∈ (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
      rootBlob children).leafVkDigests)
    (hMemC : vkIxvmC ∈ (Ix.Cert.Aggr.AllowedAggrTree.node
      (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
      rootBlob children).leafVkDigests)
    (hNoCol : Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed)
      (.node (_root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed))
        rootBlob children) = none) : False := by
  have h := Ix.Cert.Aggr.aggr_no_mixed_backends_of_distinct_leaves hWf rfl hValid hMemA hMemC
    hDistinct
  simp only [hNoCol] at h

/-- Concrete non-vacuous negative control instantiating `not_mixed_ixvmA_ixvmC_without_collision`
on explicit distinct 64-byte IxVM-A and IxVM-C verifying-key digests. -/
theorem not_mixed_ixvmA_ixvmC_concrete :
    let vkIxvmA : _root_.Address := ⟨⟨Array.replicate 64 1⟩⟩
    let vkIxvmC : _root_.Address := ⟨⟨Array.replicate 64 3⟩⟩
    let rootAllowed : Ix.Cert.Aggr.AllowedParams :=
      { ixvmVkDigest := vkIxvmA
        verifyIdx := 7
        selfVkDigest := ⟨⟨Array.replicate 64 2⟩⟩
        aggrIdx := 13 }
    let dig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
    vkIxvmA ≠ vkIxvmC ∧
    ∀ (rootBlob : ByteArray) (children : List Ix.Cert.Aggr.AllowedAggrTree),
      let t := Ix.Cert.Aggr.AllowedAggrTree.node dig rootBlob children
      t.Valid →
      vkIxvmA ∈ t.leafVkDigests →
      vkIxvmC ∈ t.leafVkDigests →
      Ix.Cert.Aggr.findAllowedCollision (Ix.Cert.Aggr.encodeAllowed rootAllowed) t ≠ none := by
  intro vkIxvmA vkIxvmC rootAllowed dig
  have hne : vkIxvmA ≠ vkIxvmC := by decide
  have hwf : rootAllowed.WellFormed :=
    ⟨by simp [rootAllowed, vkIxvmA, ByteArray.size], by simp [rootAllowed, ByteArray.size]⟩
  exact ⟨hne, fun rootBlob children hVal hA hC hNone =>
    not_mixed_ixvmA_ixvmC_without_collision hwf hVal hne hA hC hNone⟩

/-- Negative control: `twoKeyEntryRecSystemWeakM` rejects any aggregation-family node failing
`checkEntry idxA`. -/
theorem not_accepts_twoKeyEntryWeakM_of_checkEntry_false (PA PV : Profile) (kA kV : Key)
    (msgsOf : ByteArray → ByteArray) (sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest)
    (TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks) (idxA : ℕ)
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    {l : Log ByteAns} {n : ByteNode}
    (ha : IsAggrNode kA kV n) (hno : checkEntry idxA n = false) :
    ¬ Accepts (twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA
      children calls).verifier l n :=
  not_accepts_entryWeak_of_checkEntry_false ha hno

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_pcd_bits_123

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.generic_aggr_relativizedAfter_pcd_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms generic_aggr_relativizedAfter_pcd_bits_123

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_tree19_sound_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_tree19_sound_bits_123

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_vset_no_False_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_vset_no_False_bits_123

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_no_mixed_backends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_no_mixed_backends

/-! ## Section 5: Tree-Order Advice-Free Content-Fidelity Relativized-ROM Capstones (`AggrFidelity`) -/

/-- Rooted tree-order advice-free `VSet.{u}` content-fidelity outcome combining
`FixedTraversalRel.extract_tree_rel`, `Ix.Cert.Aggr.aggr_no_mixed_backends_of_allowed`, and
`AggrFidelity.aggregate_fidelity_VSet` (ZERO `WellFounded Dep`, ZERO `TopoShardOrdered`,
ZERO `PartitionChannelConsistent`, ZERO `ChildKnowledgeAfter`). -/
def FixedTreeFidelityOutcome
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (l : Log ByteAns) (n₀ : ByteNode) (od : Digest32Words) : Prop :=
  letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
  let readRel := fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l
  let rootAllowed := allowedParamsOfStatic kb vkA idxV idxA
  let rootDig := _root_.Address.b2m16Pure (Ix.Cert.Aggr.encodeAllowed rootAllowed)
  (∃ (rootBlob : ByteArray) (kids : List Ix.Cert.Aggr.AllowedAggrTree),
    let tA := Ix.Cert.Aggr.AllowedAggrTree.node rootDig rootBlob kids
    tA.Valid ∧ Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed tA) ∧
  ∃ sum : TreeSummaryRel s,
    (∀ cs ∈ sum.traces, ∃ m step, readRel m = some step ∧ step.cs = cs ∧
      VerifiedNodeWeak idxA l m
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
        (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)) ∧
    (∃ st, readRel n₀ = some st ∧ st.cs ∈ sum.traces) ∧
    (Collision64 sum.hashed ∨
      ¬ NoZeroMerkleOn sum.preimages ∨
      (TreeSummaryValidRel s kb vkA kA kV idxA idxV blob sum ∧
        ∃ t : TreeRel od,
          TreeRelValid kb tbl (params blob) (b2m16KeyDigest blob) t ∧
          t.preimages = sum.preimages ∧
          t.leaves = sum.leaves ∧
          (let tA := allowedTreeOfTreeRel rootAllowed t
           let wrapped := Ix.Cert.Aggr.AllowedAggrTree.node rootDig
             (Ix.Cert.Aggr.encodeAllowed rootAllowed) [tA]
           tA.leafVkDigests = t.leaves.map (fun lf => _root_.Address.b2m16Pure lf.2.1) ∧
           (∀ b ∈ wrapped.allowedBlobs, b = Ix.Cert.Aggr.encodeAllowed rootAllowed) ∧
           (∀ vk ∈ wrapped.leafVkDigests, vk = rootAllowed.ixvmVkDigest) ∧
           Ix.Cert.Aggr.AllowedNonMixingOutcome rootAllowed wrapped) ∧
          (∀ (_hce : IsCheckEnvJoinTree t)
             (entryOf : (Digest32Words × ByteNode) → IxCCAiur.Compression.Refine.AggrFidelity.VerifiedLeafEntry)
             (_hBound : ∀ lf ∈ t.checkEnvLeaves,
               IxCCAiur.Compression.Refine.AggrFidelity.FixedLeafEntryBound kb idxV sum.preimages lf (entryOf lf))
             (_hRootEmpty : ∀ x, ¬ stmtAssumptions (canonicalAggrDecodersOn64 sum.preimages) od x)
             (_hBaseStep : ∀ lf ∈ t.checkEnvLeaves, ∀ X₀,
               IxCCAiur.Compression.Refine.AggrFidelity.AggrStateValid Ix.Kernel.VSet.{u}
                 (t.checkEnvLeaves.map (fun x => (entryOf x).r)) X₀ →
               (∀ a, stmtAssumptions (canonicalAggrDecodersOn64 sum.preimages) lf.1 a →
                 IxCCAiur.Compression.Refine.AggrFidelity.AddrStoredInEnv
                   (t.checkEnvLeaves.map (fun x => (entryOf x).r)) X₀ a) →
               IxCCAiur.IxVM.Fidelity.LeafBase Ix.Kernel.VSet.{u} (entryOf lf).r X₀),
            let rs := t.checkEnvLeaves.map (fun lf => (entryOf lf).r)
            let X := IxCCAiur.Compression.Refine.AggrFidelity.aggrEnv rs
            Ix.Kernel.Model.EnvModelTU Ix.Kernel.VSet.{u} .verified X ∧
            Ix.Kernel.Model.EnvModelT Ix.Kernel.VSet.{u} .verified X ∧
            Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧
            IxCCAiur.Compression.Refine.AggrFidelity.AggrOwnedFidelity rs X ∧
            (∀ lf ∈ t.checkEnvLeaves,
              Ix.Kernel.EnvExtCoherent (entryOf lf).r.env X ∧
              IxCCAiur.IxVM.Fidelity.PublicFidelityFull (entryOf lf).r ∧
              (IxCCAiur.IxVM.b2m16PureAddr64 (entryOf lf).p.claim).lo =
                IxCCAiur.Compression.Refine.AggrFidelity.digestWordsOfDigest32Words lf.1 ∧
              IxCCAiur.IxVM.Wire.byteArrayOfByteList (entryOf lf).p.claim ∈ sum.preimages ∧
              (∀ ba ∈ sum.preimages,
                b2m16KeyDigest ba.data.toList = lf.1 →
                ba = IxCCAiur.IxVM.Wire.byteArrayOfByteList (entryOf lf).p.claim)) ∧
            (∀ subjAddr, stmtSubjects (canonicalAggrDecodersOn64 sum.preimages) od subjAddr →
              IxCCAiur.Compression.Refine.AggrFidelity.AddrStoredInEnv rs X subjAddr) ∧
            (∀ ci ∈ X.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False) ∧
            (∀ ci ∈ X.consts, ci.toConstantVal.type = .const Ix.Kernel.emptyName [] → False) ∧
            (∀ pName cvP hint ciT,
              X.find? pName = some (.defnInfo cvP (.const Ix.Kernel.falseName []) hint) →
              cvP.levelParams = [] →
              ciT ∈ X.consts →
              ciT.toConstantVal.type = .const pName [] → False))))

/-- Failure event for `fixed_aggr_relativizedAfter_fidelity_vset_bits_123`. -/
def FixedTreeFidelityFails
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (ch : Log ByteAns → ByteNode → List ByteNode)
    (n₀ : ByteNode) (d : ℕ) (l : Log ByteAns) : Prop :=
  let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
  let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
    (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA sel.children (calls k)
  (∃ p n, p.length ≤ d ∧ nodeAt ch l n₀ p = some n ∧
    (¬ RelativizedValid Rk l n ∨
     (IsVmNode kA kV n ∧
       ¬ Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV
           idxV n) ∨
     (¬ IsVmNode kA kV n ∧ ¬ FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (ch l n)))) ∨
  (∃ od, TreeClosedRel (fixedWeakReadRel (sysV := sysV) (TV := TV) P hchkA hsA linkA l)
      vkA blob d n₀ od ∧
    ¬ FixedTreeFidelityOutcome hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA l n₀ od)

private theorem not_fixedTreeFidelityFails_of_valid
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray}
    {tbl : FlatIxvmTables} {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode) (d : ℕ)
    (hall : ∀ p n, p.length ≤ d →
      nodeAt (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        l n₀ p = some n →
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l n)
    (hleaf : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      IsVmNode kA kV n →
      Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS kA kV sysV TV idxV n)
    (hinner : ∀ l' n,
      RelativizedValid (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV
        idxA (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k)) l' n →
      ¬ IsVmNode kA kV n →
      FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n
        ((fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children l' n)) :
    ¬ FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA calls k
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        n₀ d l := by
  rintro (⟨p, n, hp, hn, hbad | ⟨hV, hnv⟩ | ⟨hnV, hni⟩⟩ | ⟨od, hclosed, hno⟩)
  · exact hbad (hall p n hp hn)
  · exact hnv (hleaf l n (hall p n hp hn) hV)
  · exact hni (hinner l n (hall p n hp hn) hnV)
  · obtain ⟨sum, htr, hroot, hres⟩ := extract_tree_rel P hclosed
    have hcl₀ : BoundClaim idxA n₀ (b2m16KeyDigest blob) od := by
      cases d with
      | zero => exact False.elim hclosed
      | succ _ =>
        obtain ⟨_, step, _, had, hod, _⟩ := hclosed
        rw [← had, ← hod]
        exact step.claim
    obtain ⟨rootBlob, kids, hvalA, houtA, _⟩ :=
      allowedTree_of_fixedNodeAt (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
        l d n₀ od hcl₀
    refine hno ⟨⟨rootBlob, kids, hvalA, houtA⟩, sum, fun cs hcs => ?_, hroot, ?_⟩
    · obtain ⟨m, st, hm, he⟩ := htr cs hcs
      exact ⟨m, st, hm, he,
        (fixedWeakReadRel_eq_some (sysV := sysV) (TV := TV) P hchkA hsA linkA hm).1⟩
    · rcases hres with hcol | ⟨hvSum, t, hvt, hpre, hlfEq⟩
      · exact .inl hcol
      · by_cases hnz : NoZeroMerkleOn sum.preimages
        · by_cases nc : Collision64 sum.hashed
          · exact .inl nc
          · refine .inr (.inr ⟨hvSum, t, hvt, hpre, hlfEq, ?_, ?_⟩)
            · have hnm := allowedTreeOfTreeRel_nonMixing (kb := kb) (vkA := vkA) (idxA := idxA) t
                (fun lf h => hvSum.leavesValid lf (hlfEq ▸ h))
              exact ⟨hnm.2.1, hnm.2.2.1, hnm.2.2.2.1, hnm.2.2.2.2⟩
            · intro hce entryOf hBound hRootEmpty hBaseStep
              have hRes := IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_VSet hΩ
                hvSum t hvt (by rw [hpre]; exact AggregateSpec.preimagesIn_refl _) hce
                entryOf (fun _ _ => hBound) (fun _ _ => hRootEmpty) (fun _ _ => hBaseStep)
              rcases hRes with hC | hZ | hOk
              · exact absurd hC nc
              · exact absurd hnz hZ
              · exact hOk
        · exact .inr (.inl hnz)

/-- **123-Bit Post-Setup Relativized-ROM Tree-Order `VSet.{u}` Content-Fidelity Capstone
(`fixed_aggr_relativizedAfter_fidelity_vset_bits_123`):**
zero `PartitionChannelConsistent`, zero `WellFounded Dep`, zero `TopoShardOrdered`,
zero `ChildKnowledgeAfter`, zero depth/branching loss! -/
theorem fixed_aggr_relativizedAfter_fidelity_vset_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (R rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA calls
          rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter R d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
          (sysV.withFixedCommit default) TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_relativizedAfter_pcd_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀ calls hRel
    (FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA calls) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTreeFidelityFails_of_valid hΩ P hchkA hsA linkA calls k l n₀ d hall hleaf hinner)
    adv hQ root hW

/-- Logged twin of `fixed_aggr_relativizedAfter_fidelity_vset_bits_123` (no `+ 1 / 2 ^ 256`). -/
theorem fixed_aggr_relativizedAfter_fidelity_vset_logged_bits_123
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Generic.Source Fp} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Cryptix.CertiFRI.P3.Goldilocks Digest}
    {TA TV : FixedTrace Cryptix.CertiFRI.P3.Goldilocks} {rootA rootV : Digest}
    {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hchkA : (aiurProfile kA).keyChecksPinnedImported .binary vkA TA false true = true)
    (hsA : kA.toPinnedSystem = some sysA)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hchkV : (aiurProfile kV).keyChecksPinnedImported .binary kb TV false true = true)
    (hsV : kV.toPinnedSystem = some sysV)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hRel : RelativizedAfter
      (twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA).children
        (calls k))
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hchkA hsA linkA
    let V := (twoKeyVerifierWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV).gate
      (aggrEntryGate kA kV idxA)
    let R : Digest × Digest → RecSystem ByteAns ByteNode := fun k =>
      twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        sel.children (calls k)
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (R r.1.1) l (root r.1) d ∧
        FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA calls
          r.1.1 sel.children (root r.1) d l)
      (experiment V (afterSetup (twoKeySetup (sysA.withFixedCommit default) TA
        (sysV.withFixedCommit default) TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_relativizedAfter_pcd_logged_bits_123 P.toStaticPolicy hchkA hsA linkA hchkV hsV s₀
    calls hRel (FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV) P hchkA hsA linkA calls) d
    (fun k l n₀ hall hleaf hinner =>
      not_fixedTreeFidelityFails_of_valid hΩ P hchkA hsA linkA calls k l n₀ d hall hleaf hinner)
    adv hQ root hW

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_fidelity_vset_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_fidelity_vset_bits_123

/-- info: 'Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_fidelity_vset_logged_bits_123' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixed_aggr_relativizedAfter_fidelity_vset_logged_bits_123

end Refine.EndToEnd.RelativizedAggrCapstone
