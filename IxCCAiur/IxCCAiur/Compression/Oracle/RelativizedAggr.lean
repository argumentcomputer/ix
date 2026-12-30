import IxCCAiur.Compression.Oracle.RelativizedAggrCore
import IxCCAiur.Compression.Oracle.FixedExecDischarge
import IxCCAiur.Compression.Oracle.Wb.ChildWeakG
import IxCCAiur.Compression.Oracle.RefG.CombineG
import IxCCAiur.Compression.Refine.EndToEnd.OuterRelEp1Claim

/-! # Closed Post-Setup Relativized-ROM Soundness for `ix_aggr^O` (`Oracle.RelativizedAggr`)

> **Scope boundary (oracle-gated `v6` circuits vs. concrete fixed-hash circuits):**
> This module covers **oracle-gated Protocol `v6` (`Fp^3 + BLAKE3`) circuits** (`ObsFnV6 W G`),
> where the in-circuit transcript, leaf-hash, and MMCS compression gates query the shared byte
> oracle `G`. It does **not** cover concrete fixed-hash circuits: by
> `Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries`, no concrete fixed-hash circuit can
> unconditionally satisfy `InCircuitHashesAreOracleQueries` against a fresh random oracle.

Final callback-free assembly snapping together:
- `Oracle.RelativizedAggrCore` (core `RelativizedAfter`, `RelativizedAggrObligation`, 123-bit PCD,
  and capstone adapters over the concrete sequential verifier
  `Ix.Cert.Aggr.FixedCheckM.twoKeyEntryRecSystemWeakM`),
- `WireBridgeG.ChildWeak` (discharging `RefineG.AggrSlice.ChildWeakBridgeG G` for every byte oracle
  `G : CompressWrapPureG.ByteOracleFn` via `verifyBatchBytesPinnedWeakOf_of_childAcceptedG`),
- `RefineG.Combine` (discharging `MultiStark::ix_aggr` child refinement for the concrete
  representation interface `RefineG.Combine.aggrRepIface`), and
- `Refine.EndToEnd.OuterRelEp1Claim` (1-hop `OuterRelativizedAfter` and multi-hop
  `MultiHopRelativizedAfter` setup-prefix adapters, including 1-hop and 4-hop fixed-key IxVM
  aggregation extraction).

Every generic `ix_aggr^O` theorem here carries **zero** `ChildWeakBridgeG`, **zero**
`IxAggrGoodGOn`, **zero** `ExtClaimsSmall`, and **zero** `ChildKnowledgeAfter` hypotheses, and every
fixed-key `aggregation-c^O` theorem carries **zero** `ChildWeakBridgeG` hypothesis. Because
`OracleGatedChildSideConds` includes `notExternal : ¬ ExternalCheck cs i` for every child check
`i < (childChecks cs).length`, the `RefineG.Combine.ExtClaimsSmall cs` guard required by
`RefineG.Combine.ix_aggr_goodG_on_extSmall` (which only constrains Shape-17 external checks, and
retains the single-claim predicate `(aggrOnlyClaim (readClaims ...).val).ok = 1` needed by
`OracleGatedChildExec`) is discharged vacuously inside `childExec_of_aggrWitness_closed`.

## Contents

1. **Closed child-weak bridge and witness extraction:** `childWeakBridgeG_closed`,
   `childExec_of_aggrWitness_closed`.
2. **Callback-free generic `ix_aggr^O` `RelativizedAfter`, 123-bit PCD, and capstone:**
   `relativizedAfter_ixAggr_generic_of_children_closed`,
   `relativizedAfter_ixAggr_generic_twoKeyEntry_closed`,
   `relativizedAfter_ixAggr_generic_closed`,
   `relativizedAfter_ixAggr_obligation_closed`,
   `relativizedAfter_ixAggr_obligation_of_children_closed`,
   `ixAggr_oracleGate_pcd_bits_123_closed`,
   `ixAggr_oracleGate_pcd_logged_bits_123_closed`,
   `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed`,
   `ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_closed`,
   `ixAggr_oracleGate_pcd_bits_123_rom_charged_closed`,
   `ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_closed`,
   `ixAggr_twoKeyEntry_pcd_bits_123_closed`,
   `ixAggr_twoKeyEntry_pcd_logged_bits_123_closed`, and
   `generic_aggr_capstone_of_oracleGate_closed`.
3. **Closed fixed-key `aggregation-c^O` theorems:**
   `relativizedAfter_ixAggr_fixed_of_children_closed`,
   `relativizedAfter_ixAggr_fixed_closed`,
   `relativizedAfter_ixAggr_fixed_obligation_closed`, and
   `fixed_aggr_capstone_of_oracleGate_closed`.
4. **1-hop and multi-hop `OuterRelEp1Claim` adapters:**
   `outerRelativizedAfter_of_ixAggr_generic`,
   `multiHopRelativizedAfter_of_ixAggr_generic`,
   `outerRelativizedAfter_of_ixAggr_fixed`,
   `multiHopRelativizedAfter_of_ixAggr_fixed`,
   `outer_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate`, and
   `fourHop_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate`.
5. **Non-vacuity and negative controls:** `oracleGate_aggr_realizable_forall_G`,
   `not_relativizedAfter_of_unlogged_child_query`,
   `not_relativizedAfter_v6Gate_dropped_query`, and
   `not_relativized_v6GateChain`.
6. **Axiom audits:** inline `#guard_msgs (whitespace := lax) in #print axioms` checks.

## Explicit Remaining Assumptions and Scope Boundaries

* **In-circuit oracle instantiation (cryptographic heuristic):** replacing the three in-circuit
  Protocol `v6` (`Fp^3 + BLAKE3`) oracle gates (`Transcript::ch_sample8`, `Pcs::leaf_hash_at`,
  `Mmcs::mmcs_compress`) of `toOracleGateWorld MultiStarkSource.Aggregate.source` with concrete
  keyed BLAKE3 (`Cryptix.CertiFRI.P3.Encoding.keyedDigest`) in the shipped aggregation circuit.
  Concrete fixed-hash circuits are outside the scope of relativized oracle-gate soundness by
  `Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries`.
* **Honest split of AIR-to-`ObsFnV6` extraction (`OracleGateStructExtract` vs. `OracleGateBadEvents`):**
  The legacy `ixAggr_oracleGate_pcd_bits_123_closed` / `_logged_closed` theorems keep the bundled
  `OracleGateExtract` hypothesis (which packs probabilistic escape events `NoKeyCollision`,
  `AllowedBlobPins`, and `SampleBoundG G 64 cs` into the extraction hypothesis with zero extra
  terms in the bound) for backward compatibility. The honestly separated headlines
  `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed` / `_logged` replace `OracleGateExtract`
  with purely deterministic `OracleGateStructExtract` and expose `OracleGateBadEvents` explicitly,
  and `ixAggr_oracleGate_pcd_bits_123_rom_charged_closed` / `_logged` charge the adaptive byte-ROM
  rejection-sampling (`Qtot^2 / 2^257`) and collision (`1 / 2^256 * Qtot * (Qtot - 1) / 2`) bounds
  directly in the right-hand side under `OracleGateBadEventsRomCovered`.
* **Generic `ix_aggr^O` side conditions:** `RefineG.Transcript.SampleBoundG G 64 cs`
  (rejection-sampling fuel bound), `NoKeyCollision` (plain-BLAKE3 collision escape on child key
  bytes against `setupVkA kA k` and `setupVkV kV k`), `AllowedBlobPins` (binding the 80-byte
  allowed blob to those two keys), `KeyFamilyOk` (including `tensorKeyOk sys 3 = true`,
  `decodeKey`, `keyChecksPinnedImported`, `toPinnedSystem`, `keyOk`, and `keyHasUnsegmentedRom`),
  `c.1.size < 2 ^ 40` and `c.2.2.size < 2 ^ 40` (challenger-buffer stream-size bounds),
  `¬ ExternalCheck cs i` (excluding Shape-17 external `aggr_dynamic_link` checks; callers covering
  Shape-17 external checks separately enforce the `< 2 ^ 35` external claim byte bound in
  `RefineG.Combine` / `ix_aggr_goodG_on_extSmall`), `keyRowWeightsMirrorOk` (on both `kA` and `kV`
  for generic `ix_aggr^O`, and on `kA` only for fixed-key `aggregation-c^O`), `entryClaimOk`, and
  `claimLenOk`. Theorems parameterized by arbitrary caller-supplied selectors also keep `hMatch`
  (linking selected children and edge call tables to an `OracleGatedAggrWitness`).
* **Fixed-key `aggregation-c^O` child execution (`hExec`):** linking each selected child of
  fixed-key `aggregation-c^O` to `FixedAggrChildExec` and a logged child trace remains an explicit
  hypothesis `hExec` pending a fixed-key per-shape traversal lift to `ObsFnG`.
* **Outer shrink-hop completeness (`outerStays`, `midStays`, `finalStays`):** the 1-hop and
  multi-hop adapters discharge only `innerRel`; outer and intermediate shrink-hop step completeness
  remain explicit pending an `ObsFnG` lift of `StarkShrinkNarrow*Refines` (alongside
  `OuterRelEp1Claim`'s explicit outer/mid-hop hypotheses: `OuterLink`, `ShippedNarrowHop`,
  `MidHopPinnedSpec`, `PinnedMidKeysBindPins`, `StaticPolicy`, `DigestLink`, `InnerAggrKeyBound`,
  `hLeafSound`, and step-witness hypotheses).
* **Call-table consistency/logging:** the PCD and outer-extraction bounds retain the explicit
  `ValidTreeOracleConsistent` (under `resolveTreeAfter` / `resolveTree`, with the `+ 1 / 2 ^ 256`
  lazy-ROM term) and `ValidTreeCallsLogged` event conjuncts.

All declarations carry explicit binders (zero section `variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace Oracle.RelativizedAggr

open private Oracle.RelativizedAggrCore.chooseAggrWitness
  Oracle.RelativizedAggrCore.chooseAggrWitness_spec
  from IxCCAiur.Compression.Oracle.RelativizedAggrCore

open Aiur (SourceValue Heap)
open Aiur.Generic Aiur.Generic.SourceSemantics
open MultiStark (F)
open MultiStarkSource.Aggregate (W)
open MultiStark.FixedIxvmKey (FlatIxvmTables)
open StarkWire CompressWrapPureG
open WireBridge (ofBytes keyRowWeightsMirrorOk)
open CallsLogBase (oracleTraceToLog traceConsistent_of_subset)
open Oracle.ObsFnGBridge
  (ObsFnV6 ObsExprWithHints toOracleGateWorld OracleHintRel mmcsCompressGateBody
   obsFnG_v6_traceConsistent)
open Oracle.RelativizedAggrCore
  (KeyFamilyOk templateSetup templateVerifier setupVkA setupVkV childTraceCore
   traceConsistent_childTraceCore aggrNode_key_eq_setupVkA
   aggrVerifyChildBytesG_self_of_core aggrVerifyChildBytesGWithLog_self_snd_eq
   OracleGatedChildExec OracleGatedAggrWitness OracleGatedInnerWitnessed
   oracleGatedFixedGood oracleGatedChildren oracleGatedCalls
   oracleGatedAggrRecSystem oracleGatedFixedRecSystem oracleGatedAggr_acceptedSound
   oracleGatedChildren_pruneLeaves OracleGateExtract
   OracleGateStructExtract OracleGateBadEvents OracleGateBadEventsRomCovered
   ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_of_rel
   ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_of_rel
   ixAggr_oracleGate_pcd_bits_123_rom_charged_of_rel
   ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_of_rel
   chooseAggrWitness chooseAggrWitness_spec
   v6GateSetupQuery v6GateLeafQuery v6GateTxQuery v6GateSetup v6GateVerifier v6GateChainSystem)
open Refine.Aggr
  (childDec keyDigest avcName checkIdx childAt idxOf_spec
   wordsV wordsV_inj WordsCanon)
open Refine.Aggr.B2M16 (allowedV64 allowedA64 b2m16Addr b2m16KeyDigest b2m16KeyDigest_canon)
open RefineG.AggrSlice (ChildWeakBridgeG)
open RefineG.Combine (aggrRepIface)
open Refine.Aggr.FixedTraversal (StaticPolicy)
open Refine.Outer (OuterMirrorLenientHolds)
open Refine.EndToEnd.CompiledPcd (CompiledAggrEntrySound)
open Refine.EndToEnd.CompiledIxVMAggrExtract (BoundClaim)
open Refine.EndToEnd.CompiledIxVMAggrE2E
  (CompiledIxVMLeafValidFullVSet CompiledIxVMVSetFullConsumerFails)
open Refine.EndToEnd.CompiledIxVMOuterE2E (ThreeStageOuterSpec outerTransparentImportedSpec)
open Refine.EndToEnd.ConstructiveMultiHopE2E (compactFourHops)
open Refine.EndToEnd.ShippedCompressWrapMultiHopE2E (ShippedNarrowHop)
open Refine.EndToEnd.CompiledIxVMOuterExtract
  (OuterExtractNode outerOnlyRomVerifier OuterCompactStepWitnessed InnerAggrKeyBound
   OuterExtractLeaf OuterExtractLeafValidFullVSet OuterInnerWitnessedRel OuterExtractedInnerFails
   MultiHopExtractNode FinalHopStepWitnessed MidHopStepWitnessed MultiHopExtractLeaf
   ShippedFinalHopExtractPackage)
open Refine.EndToEnd.AcceptedSoundFixed
  (claimArgsOf FixedInnerWitnessed FixedExecChildren fixedWeakSelector)
open Refine.EndToEnd.OuterRelExtract (outerUnifiedRecSystem)
open Refine.EndToEnd.MultiHopRelExtract
  (finalChildVerifyM midChildVerifyM multiHopUnifiedRecSystem midHopNodeVerifier midHopGood
   MidHopPinnedSpec PinnedMidKeysBindPins PinnedMultiHopExtractedFails)
open Refine.EndToEnd.RelativizedAggrCapstone
  (RelativizedAggrObligation fixedWeakSelectorM genericWeakSelectorM
   generic_aggr_relativizedAfter_of_obligation)
open Refine.EndToEnd.OuterRelEp1Claim
  (aggrWeakHvM vmWeakHvM midHopsSetup multiHopAfterTailErr
   OuterRelativizedAfter MultiHopRelativizedAfter)
open IxCC.AiurBackend.CompiledVerifierIngress (DigestLink)
open Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp
open Cryptix.CertiFRI.Exec.Stark (FixedTrace SAttemptPruned fixedRootQueries)
open Cryptix.CertiFRI.Stark (Profile System BatchPreamble Preset)
open Cryptix.CertiFRI.P3 (Digest DomainSep Goldilocks GoldilocksExt3)
open Cryptix.CertiFRI.P3.ByteOracle (ByteAns)
open Cryptix.CertiFRI.P3.ByteLink (ComputesByteVerifier)
open Cryptix.CertiFRI.P3.ByteLinkPinnedFixed (keyWith fixedCheckOf)
open Cryptix.CertiFRI.P3.GoldilocksExt3 (starkModel)
open Cryptix.CertiFRI.P3.TranscriptSim (transcriptLoad)
open Cryptix.CertiFRI.P3.VerifyBytesCompactSingle (fixedSingleCheckOf)
open Cryptix.CertiFRI.P3.Wire (Key PinnedBatch decodeKey encodeKey compactSingleOf)
open Ix.Cert.MultiStark (Fp MAX_BATCH_ROWS)
open Ix.Cert.MultiStark.OuterCompact (outerProfile outerPreset OuterHopPin)
open Ix.Cert.MultiStark.Pinned (aiurProfile proofMessagesBytes)
open Ix.Cert.ProgramBridge
  (OuterLink recursionSource recursionEntry recursionEntryIndex retainedNamesRec
   Tiling2RootSpec tupleArgs tupleWords retainedOkB)
open Ix.Cert.Aggr (ixAggrEntry)
open Ix.Cert.Aggr.Recursion
  (ByteNode RomVerifier RecSystem CallsLogged Accepts AcceptedSound accepts_of_outcome
   experiment nodeAt afterSetup LoadBounded pairSetup queryBound_pairSetup)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup twoKeyGood nodeQueries)
open Ix.Cert.Aggr.RecursionIx (IsAggrNode IsVmNode LeafHolds childChecks decodedChildren checked_hyps)
open Ix.Cert.Aggr.RecursionDeployed (deployed_family)
open Ix.Cert.Aggr.RecursionPcdDepth (aggrEntryGate pruneLeaves)
open Ix.Cert.Aggr.RecursionPinnedTight (twoKeyLoad)
open Ix.Cert.Aggr.MultiStarkAggrPcd (twoKeyTightErr_sum_bits_123_weak)
open Ix.Cert.Aggr.RelativizedRom
  (BadLog Relativized RelativizedValid OracleConsistent ValidTreeOracleConsistent
   ValidTreeCallsLogged resolveTree)
open Ix.Cert.Aggr.FixedCheckM
  (computesByteVerifier_fixedCheckWeakM pinnedBatchCheckWeakQueries
   twoKeyEntryRecSystemWeakM twoKeyWeakM_simKnowledgeSoundLoad)
open Ix.Cert.Aggr.RelativizedRomSetup
  (RelativizedAfter experimentAfter experimentAfter_const outcome_experimentAfter
   resolveTreeAfter SimKnowledgeSoundDepAfterLoad simKnowledgeSoundDepAfterLoad_of_simLoad_const
   relativized_pcd_sound_afterSetup_of_sim_load
   relativized_pcd_sound_afterSetup_logged_of_sim_load
   twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123
   twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123)

/-! ## Section 1: Closed Child-Weak Bridge and Witness Extraction -/

/-- Unconditional instantiation of `RefineG.AggrSlice.ChildWeakBridgeG G` for every byte oracle
`G : ByteOracleFn`, directly from `WireBridgeG.ChildWeak.verifyBatchBytesPinnedWeakOf_of_childAcceptedG`. -/
theorem childWeakBridgeG_closed (G : ByteOracleFn) : ChildWeakBridgeG G :=
  fun hacc hone hlen hk hkey hunseg hwt hbounds hclaim hrest =>
    WireBridgeG.ChildWeak.verifyBatchBytesPinnedWeakOf_of_childAcceptedG G
      hacc hone hlen hk hkey hunseg hwt hbounds hclaim hrest

private theorem wordsCanon_of_boundClaim {idx : ℕ} {n : ByteNode} {ad od : Digest32Words}
    (h : BoundClaim idx n ad od) : WordsCanon ad := by
  obtain ⟨a, _, -, rfl, -⟩ := h
  exact ⟨ZMod.val_lt (a 0), ZMod.val_lt (a 1), ZMod.val_lt (a 2), ZMod.val_lt (a 3),
    ZMod.val_lt (a 4), ZMod.val_lt (a 5), ZMod.val_lt (a 6), ZMod.val_lt (a 7)⟩

/-- Callback-free extraction of `OracleGatedChildExec` (and containing `verify_batch` sub-log
`childLog <:+: tr`) for every decoded child `childDec aggrRepIface cs i` of an
`OracleGatedAggrWitness`. Requires neither `hAccepted` nor `ExtClaimsSmall`: `ExtClaimsSmall cs`
holds vacuously because `OracleGatedChildSideConds.notExternal` rules out Shape-17 external checks
at every index. -/
theorem childExec_of_aggrWitness_closed {kA kV : Key} {idxA : ℕ}
    {k : Digest × Digest} {n : ByteNode} {G : ByteOracleFn}
    {cs : List (Call F)} {tr : OracleTrace}
    (hw : OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr)
    {i : ℕ} (hi : i < (childChecks cs).length) :
    let c := childDec aggrRepIface cs i
    ∃ childLog : OracleTrace, childLog <:+: tr ∧
      TraceConsistent G childLog ∧
      (∀ e ∈ childTraceCore G c, e ∈ childLog) ∧
      OracleGatedChildExec kA kV idxA k G c (childTraceCore G c) := by
  obtain ⟨ad, od, ret, heap, hbc, hob, hfb, hsb, hpins, hchOk⟩ := hw
  have hext : RefineG.Combine.ExtClaimsSmall cs :=
    fun j hj hE => ((hchOk j hj).notExternal hE).elim
  obtain ⟨blob, hlen, hadV, hgood⟩ :=
    RefineG.Combine.ix_aggr_goodG_on_extSmall G hob hfb ⟨hsb, hext⟩
  have had : ad = b2m16KeyDigest blob :=
    wordsV_inj (wordsCanon_of_boundClaim hbc) (b2m16KeyDigest_canon blob) hadV
  obtain ⟨hpinV, hpinA⟩ := hpins blob hlen had
  obtain ⟨j, callJ, hidx, hgetJ, hnameJ⟩ :=
    idxOf_spec (fun x : Call F => x.name == avcName) cs i hi
  obtain ⟨cK, cC, cB, kb, cb, B, h1, h2, h3, h4, h5, h6, hfacts, hpin⟩ :=
    hgood j callJ hgetJ (by simpa using hnameJ)
  obtain ⟨hcore, hone, -, -, _, _, _, _, _, childLog, -, -, -, -, -, hinf, -, hsubCore⟩ := hfacts
  have hdecEq : childDec aggrRepIface cs i =
      (⟨kb.toArray⟩, ⟨cb.toArray⟩, ⟨(aggrRepIface.encodeProof (Refine.Aggr.pinOf kb) B).toArray⟩) := by
    simp only [childDec, checkIdx, hidx, childAt, h1, h3, h5, Option.bind_some, h2, h4, h6,
      Option.map_some, Option.getD_some]
  have hside := hchOk i hi
  have htrCon : TraceConsistent G tr := obsFnG_v6_traceConsistent hob
  have hclCon : TraceConsistent G childLog := traceConsistent_of_subset hinf.subset htrCon
  dsimp only
  have hcore' : verifyBatchBytesCoreG G 1 (ofBytes (childDec aggrRepIface cs i).1.data.toList)
      (ofBytes (childDec aggrRepIface cs i).2.1.data.toList)
      (ofBytes (childDec aggrRepIface cs i).2.2.data.toList) = 1 := by
    rw [hdecEq]; exact hcore
  have hone' : (AggregatePure.aggrOnlyClaim
      (readClaims (ofBytes (childDec aggrRepIface cs i).2.1.data.toList)).val).ok = 1 := by
    rw [hdecEq]; exact hone
  have hsub' : ∀ e ∈ childTraceCore G (childDec aggrRepIface cs i), e ∈ childLog := by
    rw [hdecEq]; exact hsubCore
  refine ⟨childLog, hinf, hclCon, hsub', ?_⟩
  rcases hpin with hV | hA | hExt
  · have hkd : b2m16Addr (childDec aggrRepIface cs i).1.data.toList = allowedV64 blob := by
      rw [hdecEq]; exact hV
    have hvk : (childDec aggrRepIface cs i).1 = setupVkV kV k := hside.noColV (hkd.trans hpinV)
    obtain ⟨hvm, hcl⟩ := hside.vmOk hvk
    have hacc := aggrVerifyChildBytesG_self_of_core (kind := 0) hcore'
    refine .vmGeneric 0 (keyDigest (childDec aggrRepIface cs i).1.data.toList)
      (keyDigest (childDec aggrRepIface cs i).1.data.toList) hvm hvk hside.keySizeLt
      hside.proofSizeLt hacc hone' hcl (traceConsistent_childTraceCore G _) ?_
    rw [aggrVerifyChildBytesGWithLog_self_snd_eq]
    exact fun _ h => h
  · have hkd : b2m16Addr (childDec aggrRepIface cs i).1.data.toList = allowedA64 blob := by
      rw [hdecEq]; exact hA
    have hvk : (childDec aggrRepIface cs i).1 = setupVkA kA k := hside.noColA (hkd.trans hpinA)
    obtain ⟨hentry, hcl⟩ := hside.aggrOk hvk
    have hacc := aggrVerifyChildBytesG_self_of_core (kind := 1) hcore'
    refine .ofFixed (.aggr 1 (keyDigest (childDec aggrRepIface cs i).1.data.toList)
      (keyDigest (childDec aggrRepIface cs i).1.data.toList) hvk hside.keySizeLt hside.proofSizeLt
      hacc hone' hcl hentry (traceConsistent_childTraceCore G _) ?_)
    rw [aggrVerifyChildBytesGWithLog_self_snd_eq]
    exact fun _ h => h
  · obtain ⟨cE, hE, hEn⟩ := hExt
    exact (hside.notExternal ⟨j, cE, hidx, hE, hEn⟩).elim

/-! ## Section 2: Callback-Free Generic `ix_aggr^O` `RelativizedAfter` and 123-Bit PCD -/

/-- Callback-free `RelativizedAfter` for generic `ix_aggr^O` on `twoKeyEntryRecSystemWeakM` over any
caller-supplied `(children, calls)` whose children come from an `OracleGatedAggrWitness` on
`aggrRepIface` and whose edge tables log `oracleTraceToLog (childTraceCore G c)`. -/
theorem relativizedAfter_ixAggr_generic_of_children_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ children k l n, ∃ G cs tr,
        OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec aggrRepIface) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c)) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) := by
  refine RelativizedAggrCore.relativizedAfter_ixAggr_core hkA hwtA hkV hwtV
    childWeakBridgeG_closed children calls fun k l₀ l n hsetup hpre hAcc hGood c hc => ?_
  obtain ⟨G, cs, tr, hw, hcDec, hcl⟩ := hMatch k l₀ l n hsetup hpre hAcc hGood c hc
  simp only [decodedChildren, List.mem_map, List.mem_range] at hcDec
  obtain ⟨i, hi, rfl⟩ := hcDec
  obtain ⟨_, -, -, -, hex⟩ := childExec_of_aggrWitness_closed hw hi
  exact ⟨G, childTraceCore G (childDec aggrRepIface cs i), hex, hcl⟩

/-- Callback-free `RelativizedAfter` for generic `ix_aggr^O` on `twoKeyEntryRecSystemWeakM` using
the explicit selector `oracleGatedChildren aggrRepIface` and call table
`oracleGatedCalls aggrRepIface`. -/
theorem relativizedAfter_ixAggr_generic_twoKeyEntry_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren aggrRepIface kA kV idxA k)
        (oracleGatedCalls aggrRepIface kA kV idxA k) := by
  refine relativizedAfter_ixAggr_generic_of_children_closed hkA hwtA hkV hwtV
    (oracleGatedChildren aggrRepIface kA kV idxA) (oracleGatedCalls aggrRepIface kA kV idxA)
    fun k _ l n _ _ _ _ c hc => ?_
  unfold oracleGatedChildren at hc
  cases hw : chooseAggrWitness aggrRepIface kA kV idxA k l n with
  | none => simp [hw] at hc
  | some w =>
    rcases w with ⟨G, cs, tr⟩
    simp only [hw] at hc
    obtain ⟨-, -, -, hww⟩ := chooseAggrWitness_spec hw
    refine ⟨G, cs, tr, hww, hc, ?_⟩
    simp only [oracleGatedCalls, hw]
    exact fun _ _ h => h

/-- **Callback-free headline `RelativizedAfter` for oracle-gated generic `ix_aggr^O`** on
`oracleGatedAggrRecSystem aggrRepIface` (zero `hChildWeak`, zero `hAccepted`, zero
`ExtClaimsSmall`, zero `ChildKnowledgeAfter`). -/
theorem relativizedAfter_ixAggr_generic_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA) := by
  have h := relativizedAfter_ixAggr_generic_twoKeyEntry_closed (idxA := idxA) hkA hwtA hkV hwtV
  exact ⟨fun k l₀ l n hsetup hpre hAcc hGood c hc hlog =>
    h.stays k l₀ l n hsetup hpre hAcc hGood.1 c hc hlog⟩

/-- Callback-free `RelativizedAggrObligation` for generic `ix_aggr^O` on
`oracleGatedChildren aggrRepIface` / `oracleGatedCalls aggrRepIface`. -/
noncomputable def relativizedAfter_ixAggr_obligation_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA
      (oracleGatedChildren aggrRepIface kA kV idxA) where
  s₀ := s₀
  calls := oracleGatedCalls aggrRepIface kA kV idxA
  decA := hkA.dec
  chkA := hkA.chk
  sysA_eq := hkA.sys_eq
  decV := hkV.dec
  chkV := hkV.chk
  sysV_eq := hkV.sys_eq
  relativized := relativizedAfter_ixAggr_generic_twoKeyEntry_closed hkA hwtA hkV hwtV

/-- Callback-free `RelativizedAggrObligation` for generic `ix_aggr^O` over any caller-supplied
`(children, calls)` (including `genericWeakSelectorM.children`). -/
def relativizedAfter_ixAggr_obligation_of_children_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ children k l n, ∃ G cs tr,
        OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec aggrRepIface) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c)) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children where
  s₀ := s₀
  calls := calls
  decA := hkA.dec
  chkA := hkA.chk
  sysA_eq := hkA.sys_eq
  decV := hkV.dec
  chkV := hkV.chk
  sysV_eq := hkV.sys_eq
  relativized := relativizedAfter_ixAggr_generic_of_children_closed hkA hwtA hkV hwtV
    children calls hMatch

private theorem oracleGated_simKnowledgeSoundDepAfterLoad
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hkV : KeyFamilyOk vkV kV sysV TV)
    (hGateExtract : OracleGateExtract aggrRepIface kA kV sysA sysV TA TV idxA) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    SimKnowledgeSoundDepAfterLoad (templateSetup sysA TA sysV TV)
      (fun k => (RS k).verifier) (fun k => (RS k).Good)
      (twoKeyLoad (aiurProfile kA) (aiurProfile kV))
      fun Q' W' => ∑ i : Bool,
        Ix.Cert.Aggr.RecursionPinnedTight.keyTightErr
          (bif i then aiurProfile kA else aiurProfile kV)
          (bif i then sysA.withFixedCommit default else sysV.withFixedCommit default)
          (bif i then TA else TV) ((NS + Q') + V.queries)
          (NS * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1) + W' i +
            V.queries * ((bif i then aiurProfile kA else aiurProfile kV).bounds.shards + 1)) := by
  obtain ⟨sysA', hsA', -, -, -, -, -, hchkA', htsA⟩ := deployed_family hkA.dec hkA.chk
  obtain ⟨sysV', hsV', -, -, -, -, -, hchkV', htsV⟩ := deployed_family hkV.dec hkV.chk
  cases Option.some.inj (hsA'.symm.trans hkA.sys_eq)
  cases Option.some.inj (hsV'.symm.trans hkV.sys_eq)
  obtain ⟨hwA, hckA, hksA, hTA, hmaA, hblA, hqnA, hqpowA, hcpowA, hadmA, hpinOkA, hmainOkA,
    hplainCA⟩ := checked_hyps hchkA' htsA
  obtain ⟨hwV, hckV, hksV, hTV, hmaV, hblV, hqnV, hqpowV, hcpowV, hadmV, hpinOkV, hmainOkV,
    hplainCV⟩ := checked_hyps hchkV' htsV
  intro V RS NS
  have hS : (templateSetup sysA TA sysV TV).QueryBound NS :=
    queryBound_pairSetup
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
      (Cryptix.CertiFRI.P3.ByteLinkPinnedFixed.queryBound_keygenRootComp .v6Batch _ _)
  have hSim0 := twoKeyWeakM_simKnowledgeSoundLoad proofMessagesBytes
    hwA hckA hksA hTA hmaA hblA hqnA hqpowA hcpowA hadmA hpinOkA hmainOkA hplainCA s₀
    hwV hckV hksV hTV hmaV hblV hqnV hqpowV hcpowV hadmV hpinOkV hmainOkV hplainCV
  have hSimDep0 := simKnowledgeSoundDepAfterLoad_of_simLoad_const hS
    (B := fun b => (bif b then aiurProfile kA else aiurProfile kV).bounds.shards + 1)
    (fun _ x => Cryptix.CertiFRI.P3.TranscriptSim.transcriptLoad_le _ _ x)
    (hSim0.gate (aggrEntryGate kA kV idxA))
  intro A' adv' Q' W' hQ' root' hW'
  refine (prob_mono_of_outcome
    (E' := fun _ l => BadLog V (twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV) l)
    fun r l hout hbad => ?_).trans (hSimDep0 A' adv' Q' W' hQ' root' hW')
  obtain ⟨l₀, _, hsetup, _, _, hpre⟩ := outcome_experimentAfter hout
  obtain ⟨n, hst, hng⟩ := hbad
  refine ⟨n, hst, fun htg => hng ⟨htg, ?_, ?_⟩⟩
  · exact fun hA => aggrNode_key_eq_setupVkA hkA.decode_keyWith hsetup hpre
      (accepts_of_outcome hst) hA
  · exact hGateExtract r.1.1 l₀ l n hsetup hpre (accepts_of_outcome hst) htg

/-- **Callback-free 123-bit post-setup relativized-ROM PCD soundness** for
`oracleGatedAggrRecSystem aggrRepIface` (oracle-consistent form in `resolveTreeAfter`), with zero
`hChildWeak`, zero `hAccepted`, zero `ExtClaimsSmall`, and zero `ChildKnowledgeAfter`. -/
theorem ixAggr_oracleGate_pcd_bits_123_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hGateExtract : OracleGateExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  intro V RS NS
  have hSimDep := oracleGated_simKnowledgeSoundDepAfterLoad s₀ hkA hkV hGateExtract
  have hRel := relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV
  have hAcc := oracleGatedAggr_acceptedSound aggrRepIface kA kV sysA sysV TA TV idxA
  have hcore := relativized_pcd_sound_afterSetup_of_sim_load (R := RS)
    (Leaf := fun _ => IsVmNode kA kV)
    (Holds := fun _ => LeafHolds kV (sysV.withFixedCommit default) TV)
    (Witnessed := OracleGatedInnerWitnessed aggrRepIface kA kV idxA)
    (M := 2 ^ 256) (by positivity) (fun _ => Cryptix.CertiFRI.P3.card_digest.ge)
    hRel hSimDep hAcc TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      have hp : pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
        oracleGatedChildren_pruneLeaves aggrRepIface kA kV idxA k
      rw [hp] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpR : ∀ k, pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
    fun k => oracleGatedChildren_pruneLeaves aggrRepIface kA kV idxA k
  simp only [hpR] at hcore
  change prob _ (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
    (experimentAfter (fun _ => V) _ adv root)) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  have h123 := twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
    hkV.dec hkV.chk hkV.sys_eq
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (oracleGatedChildren aggrRepIface kA kV idxA (default, default))
    (oracleGatedCalls aggrRepIface kA kV idxA (default, default)) Q W
  have hcardCast : (1 : ℝ) / ((2 ^ 256 : ℕ) : ℝ) = 1 / (2 : ℝ) ^ 256 := by
    rw [Nat.cast_pow, Nat.cast_ofNat]
  rw [hcardCast] at hcore
  exact hcore.trans (add_le_add h123 le_rfl)

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123_closed` (no `+ 1 / 2 ^ 256` term). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hGateExtract : OracleGateExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 := by
  intro V RS NS
  have hSimDep := oracleGated_simKnowledgeSoundDepAfterLoad s₀ hkA hkV hGateExtract
  have hRel := relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV
  have hAcc := oracleGatedAggr_acceptedSound aggrRepIface kA kV sysA sysV TA TV idxA
  have hcore := relativized_pcd_sound_afterSetup_logged_of_sim_load (R := RS)
    (Leaf := fun _ => IsVmNode kA kV)
    (Holds := fun _ => LeafHolds kV (sysV.withFixedCommit default) TV)
    (Witnessed := OracleGatedInnerWitnessed aggrRepIface kA kV idxA)
    hRel hSimDep hAcc TreeFails d
    (fun k l n₀ hall hleaf hinner _ => by
      have hp : pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
        oracleGatedChildren_pruneLeaves aggrRepIface kA kV idxA k
      rw [hp] at hall hinner ⊢
      exact hNotFails k l n₀ hall hleaf hinner)
    adv hQ root hW
  have hpR : ∀ k, pruneLeaves (IsVmNode kA kV) (RS k).children = (RS k).children :=
    fun k => oracleGatedChildren_pruneLeaves aggrRepIface kA kV idxA k
  simp only [hpR] at hcore
  change prob _ (experimentAfter (fun _ => V) _ adv root) [] ≤ _ at hcore
  rw [experimentAfter_const] at hcore
  exact hcore.trans (twoKeyTightErr_sum_bits_123_weak hkA.dec hkA.chk hkA.sys_eq
    hkV.dec hkV.chk hkV.sys_eq
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kA) kA (sysA.withFixedCommit default) TA)
    (computesByteVerifier_fixedCheckWeakM (aiurProfile kV) kV (sysV.withFixedCommit default) TV)
    (oracleGatedChildren aggrRepIface kA kV idxA (default, default))
    (oracleGatedCalls aggrRepIface kA kV idxA (default, default)) Q W)

/-- **Callback-free 123-bit post-setup relativized-ROM PCD soundness with explicit bad-event
separation (`ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed`):**
Zero `hChildWeak`, zero `hAccepted`, zero `ExtClaimsSmall`, zero `ChildKnowledgeAfter`, and purely
deterministic `OracleGateStructExtract` (with probabilistic escape events `OracleGateBadEvents`
exposed explicitly instead of hidden inside `OracleGateExtract`). Covers oracle-gated Protocol
`v6` (`Fp^3 + BLAKE3`) circuits only (not concrete fixed-hash circuits by
`Ix.Cert.Aggr.Recursion.not_inCircuitHashesAreOracleQueries`). -/
theorem ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hStructExtract : OracleGateStructExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        ¬ OracleGateBadEvents aggrRepIface kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_of_rel aggrRepIface s₀ hkA hkV
    (relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed` (no `+ 1 / 2 ^ 256`). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hStructExtract : OracleGateStructExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        ¬ OracleGateBadEvents aggrRepIface kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_of_rel aggrRepIface s₀ hkA hkV
    (relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- **Callback-free ROM-charged 123-bit post-setup relativized-ROM PCD soundness
(`ixAggr_oracleGate_pcd_bits_123_rom_charged_closed`):**
Zero `hChildWeak`, zero `hAccepted`, zero `ExtClaimsSmall`, zero `ChildKnowledgeAfter`, purely
deterministic `OracleGateStructExtract`, and explicit adaptive byte-ROM failure probability terms
`Qtot^2 / 2^257 + 1 / 2^256 * Qtot * (Qtot - 1) / 2` charged on the right-hand side for
`SampleBoundG` and plain-BLAKE3 collisions under `OracleGateBadEventsRomCovered`. -/
theorem ixAggr_oracleGate_pcd_bits_123_rom_charged_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hStructExtract : OracleGateStructExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (RS rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        OracleGateBadEventsRomCovered aggrRepIface kA kV sysA sysV TA TV idxA rl.1.1.1 rl.2 ∧
        TreeFails rl.1.1.1 (RS rl.1.1.1).children (root rl.1.1) d rl.2)
      (resolveTreeAfter RS d (fun r => r.1.1) (fun r => root r.1)
        (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root)) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) :=
  ixAggr_oracleGate_pcd_bits_123_rom_charged_of_rel aggrRepIface s₀ hkA hkV
    (relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_oracleGate_pcd_bits_123_rom_charged_closed` (no `+ 1 / 2 ^ 256`). -/
theorem ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (hStructExtract : OracleGateStructExtract aggrRepIface kA kV sysA sysV TA TV idxA)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA k
      (∀ p n, p.length ≤ d → nodeAt RS.children l n₀ p = some n → RelativizedValid RS l n) →
      (∀ l' n, RelativizedValid RS l' n → IsVmNode kA kV n →
        LeafHolds kV (sysV.withFixedCommit default) TV n) →
      (∀ l' n, RelativizedValid RS l' n → ¬ IsVmNode kA kV n →
        OracleGatedInnerWitnessed aggrRepIface kA kV idxA k n (RS.children l' n)) →
      ¬ TreeFails k RS.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let V := templateVerifier kA kV sysA sysV TA TV idxA
    let RS := oracleGatedAggrRecSystem aggrRepIface kA kV sysA sysV TA TV idxA
    let NS := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    let Qtot := NS + Q + V.queries
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (RS r.1.1) l (root r.1) d ∧
        OracleGateBadEventsRomCovered aggrRepIface kA kV sysA sysV TA TV idxA r.1.1 l ∧
        TreeFails r.1.1 (RS r.1.1).children (root r.1) d l)
      (experiment V (afterSetup (templateSetup sysA TA sysV TV) adv) root) [] ≤
      (((NS + Q) + V.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        ((Qtot : ℝ) ^ 2 / 2 ^ 257 + 1 / (2 : ℝ) ^ 256 * (Qtot : ℝ) * ((Qtot : ℝ) - 1) / 2) :=
  ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_of_rel aggrRepIface s₀ hkA hkV
    (relativizedAfter_ixAggr_generic_closed (idxA := idxA) hkA hwtA hkV hwtV)
    hStructExtract TreeFails d hNotFails adv hQ root hW

/-- Callback-free 123-bit post-setup PCD soundness on `twoKeyEntryRecSystemWeakM` with
`oracleGatedChildren aggrRepIface` / `oracleGatedCalls aggrRepIface`, plugging
`relativizedAfter_ixAggr_obligation_closed` into
`twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123` (leaving only the caller's `AcceptedSound`). -/
theorem ixAggr_twoKeyEntry_pcd_bits_123_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (oracleGatedChildren aggrRepIface kA kV idxA k)
        (oracleGatedCalls aggrRepIface kA kV idxA k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren aggrRepIface kA kV idxA k)
        (oracleGatedCalls aggrRepIface kA kV idxA k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let ob := relativizedAfter_ixAggr_obligation_closed (idxA := idxA) s₀ hkA hwtA hkV hwtV
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 (pruneLeaves (IsVmNode kA kV) (ob.recSystem rl.1.1.1).children)
          (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 := by
  let ob := relativizedAfter_ixAggr_obligation_closed (idxA := idxA) s₀ hkA hwtA hkV hwtV
  exact twoKeyEntryWeakM_relativized_pcd_afterSetup_bits_123 ob.decA ob.chkA ob.sysA_eq
    ob.decV ob.chkV ob.sysV_eq ob.s₀ idxA (oracleGatedChildren aggrRepIface kA kV idxA) ob.calls
    ob.relativized hAcc TreeFails d hNotFails adv hQ root hW

/-- Logged twin of `ixAggr_twoKeyEntry_pcd_bits_123_closed` via
`twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123`. -/
theorem ixAggr_twoKeyEntry_pcd_logged_bits_123_closed
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    {Holds : Digest × Digest → ByteNode → Prop}
    {Witnessed : Digest × Digest → ByteNode → List ByteNode → Prop}
    (hAcc : ∀ k, AcceptedSound
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA
        (oracleGatedChildren aggrRepIface kA kV idxA k)
        (oracleGatedCalls aggrRepIface kA kV idxA k))
      (IsVmNode kA kV) (Holds k) (Witnessed k))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (oracleGatedChildren aggrRepIface kA kV idxA k)
        (oracleGatedCalls aggrRepIface kA kV idxA k)
      (∀ p n, p.length ≤ d → nodeAt (pruneLeaves (IsVmNode kA kV) Rk.children) l n₀ p = some n →
        RelativizedValid Rk l n) →
      (∀ l' n, RelativizedValid Rk l' n → IsVmNode kA kV n → Holds k n) →
      (∀ l' n, RelativizedValid Rk l' n → ¬ IsVmNode kA kV n →
        Witnessed k n (pruneLeaves (IsVmNode kA kV) Rk.children l' n)) →
      (∀ l' n, IsVmNode kA kV n → pruneLeaves (IsVmNode kA kV) Rk.children l' n = []) →
      ¬ TreeFails k (pruneLeaves (IsVmNode kA kV) Rk.children) n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let ob := relativizedAfter_ixAggr_obligation_closed (idxA := idxA) s₀ hkA hwtA hkV hwtV
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (ob.recSystem r.1.1) l (root r.1) d ∧
        TreeFails r.1.1 (pruneLeaves (IsVmNode kA kV) (ob.recSystem r.1.1).children)
          (root r.1) d l)
      (experiment ob.verifier (afterSetup ob.setup adv) root) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) /
        2 ^ 123 := by
  let ob := relativizedAfter_ixAggr_obligation_closed (idxA := idxA) s₀ hkA hwtA hkV hwtV
  exact twoKeyEntryWeakM_relativized_pcd_afterSetup_logged_bits_123 ob.decA ob.chkA ob.sysA_eq
    ob.decV ob.chkV ob.sysV_eq ob.s₀ idxA (oracleGatedChildren aggrRepIface kA kV idxA) ob.calls
    ob.relativized hAcc TreeFails d hNotFails adv hQ root hW

/-- Callback-free adapter snapping `relativizedAfter_ixAggr_obligation_of_children_closed` directly
into `RelativizedAggrCapstone.generic_aggr_relativizedAfter_of_obligation` (zero `hChildWeak`,
zero `hAccepted`, zero `ExtClaimsSmall`). -/
theorem generic_aggr_capstone_of_oracleGate_closed
    {source : Aiur.Generic.Source F} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA idxV : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ sel.children l n, ∃ G cs tr,
        OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec aggrRepIface) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let ob := relativizedAfter_ixAggr_obligation_of_children_closed s₀ hkA hwtA hkV hwtV
        (fun _ => sel.children) calls hMatch
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        Refine.EndToEnd.AcceptedSoundGeneric.GenericInnerWitnessed source entry kA kV idxA n
          (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
    let ob := relativizedAfter_ixAggr_obligation_of_children_closed s₀ hkA hwtA hkV hwtV
      (fun _ => sel.children) calls hMatch
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  generic_aggr_relativizedAfter_of_obligation (idxV := idxV) hkA.dec hkA.chk hkA.sys_eq
    linkA unitA hEntry
    (relativizedAfter_ixAggr_obligation_of_children_closed s₀ hkA hwtA hkV hwtV
      (fun _ => (genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry).children)
      calls hMatch)
    TreeFails d hNotFails adv hQ root hW

/-! ## Section 3: `hChildWeak`-Closed Fixed-Key `aggregation-c^O` Headlines -/

/-- `hChildWeak`-closed `RelativizedAfter` for fixed-key `aggregation-c^O` on
`twoKeyEntryRecSystemWeakM` over any caller-supplied `(children, calls)`. Does not require
`keyRowWeightsMirrorOk` on `kV`. -/
theorem relativizedAfter_ixAggr_fixed_of_children_closed {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA children calls k l n) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) :=
  RelativizedAggrCore.relativizedAfter_ixAggr_fixed_of_children hkA hwtA hkV
    childWeakBridgeG_closed children calls hExec

/-- **`hChildWeak`-closed headline `RelativizedAfter` for fixed-key `aggregation-c^O`** on
`oracleGatedFixedRecSystem`. -/
theorem relativizedAfter_ixAggr_fixed_closed {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      (oracleGatedFixedRecSystem kA kV sysA sysV TA TV idxA children calls) :=
  RelativizedAggrCore.relativizedAfter_ixAggr_fixed hkA hwtA hkV
    childWeakBridgeG_closed children calls

/-- `hChildWeak`-closed `RelativizedAggrObligation` for fixed-key `aggregation-c^O` over any
caller-supplied `(children, calls)` (including `fixedWeakSelectorM.children`). -/
def relativizedAfter_ixAggr_fixed_obligation_closed {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA children calls k l n) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children :=
  RelativizedAggrCore.relativizedAfter_ixAggr_fixed_obligation s₀ hkA hwtA hkV
    childWeakBridgeG_closed children calls hExec

/-- `hChildWeak`-closed adapter snapping `relativizedAfter_ixAggr_fixed_obligation_closed` directly
into `RelativizedAggrCapstone.fixed_aggr_relativizedAfter_of_obligation`. -/
theorem fixed_aggr_capstone_of_oracleGate_closed
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA (fun _ => sel.children) calls k l n)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let ob := relativizedAfter_ixAggr_fixed_obligation_closed s₀ hkA hwtA hkV
        (fun _ => sel.children) calls hExec
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_closed s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hExec
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  RelativizedAggrCore.fixed_aggr_capstone_of_oracleGate P hkA hwtA hkV linkA s₀
    childWeakBridgeG_closed calls hExec TreeFails d hNotFails adv hQ root hW

/-! ## Section 4: `OuterRelEp1Claim` 1-Hop and Multi-Hop Adapters -/

/-- Construct `OuterRelativizedAfter` for a 1-hop outer verifier wrapped around generic `ix_aggr^O`
with setup-independent `(children, calls)`, discharging `innerRel` via
`OuterRelativizedAfter.of_innerPrefix` and leaving only `hOuterStays` and `hMatch`. -/
theorem outerRelativizedAfter_of_ixAggr_generic {K₂ AttO : Type}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    {setupO : OracleComp ByteAns K₂}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hOuterStays :
      let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ l ko cp,
        Outcome (pairSetup (templateSetup sysA TA sysV TV) setupO) [] p l₀ → l₀ <+: l →
        Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
        specO.OuterStmt ko cp →
        ∀ c ∈ outerChildren l ko cp,
          CallsLogged (outerCalls l ko cp c) l →
          Outcome (R_inner.verifier.verifyM c) l true l)
    (hMatch :
      let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ k l₀ l n,
        Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
        Accepts R_inner.verifier l n → R_inner.Good l n →
        ∀ c ∈ children l n, ∃ G cs tr,
          OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
          c ∈ decodedChildren (childDec aggrRepIface) cs ∧
          CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls l n c)) :
    OuterRelativizedAfter (pairSetup (templateSetup sysA TA sysV TV) setupO) specO hvO
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      outerChildren outerCalls :=
  OuterRelativizedAfter.of_innerPrefix hOuterStays
    (relativizedAfter_ixAggr_generic_of_children_closed hkA hwtA hkV hwtV
      (fun _ => children) (fun _ => calls) hMatch)

/-- Construct `MultiHopRelativizedAfter` for an `(m + 1)`-hop shrink chain wrapped around generic
`ix_aggr^O` with setup-independent `(children, calls)`, discharging `innerRel` via
`MultiHopRelativizedAfter.of_innerPrefix` and leaving only `hFinalStays`, `hMidStays`, and
`hMatch`. -/
theorem multiHopRelativizedAfter_of_ixAggr_generic {K₂ K₃ : Type} {m : ℕ} {AttO : Type}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    {setupMid : OracleComp ByteAns K₂} {setupO : OracleComp ByteAns K₃}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hFinalStays :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ l ko cp,
        Outcome (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO) [] p l₀ →
        l₀ <+: l →
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          VFinal G (specFinal.attemptO ko cp) = true) →
        specFinal.OuterStmt ko cp →
        ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
          Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l)
    (hMidStays :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ (i : Fin m) l bn,
        Outcome (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO) [] p l₀ →
        l₀ <+: l →
        Accepts (vMid i) l bn → goodMid i l bn →
        ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
          Outcome (midChildVerifyM vMid RInner.verifier i c) l true l)
    (hMatch :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ k l₀ l n,
        Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
        Accepts RInner.verifier l n → RInner.Good l n →
        ∀ c ∈ children l n, ∃ G cs tr,
          OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
          c ∈ decodedChildren (childDec aggrRepIface) cs ∧
          CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls l n c)) :
    MultiHopRelativizedAfter
      (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO)
      specFinal VFinal vMid goodMid
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      chFinal chMid callsFinal callsMid :=
  MultiHopRelativizedAfter.of_innerPrefix hFinalStays hMidStays
    (relativizedAfter_ixAggr_generic_of_children_closed hkA hwtA hkV hwtV
      (fun _ => children) (fun _ => calls) hMatch)

/-- Construct `OuterRelativizedAfter` for a 1-hop outer verifier wrapped around fixed-key
`aggregation-c^O` with setup-independent `(children, calls)`, discharging `innerRel` via
`OuterRelativizedAfter.of_innerPrefix` and leaving only `hOuterStays` and `hExec`. -/
theorem outerRelativizedAfter_of_ixAggr_fixed {K₂ AttO : Type}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    {setupO : OracleComp ByteAns K₂}
    {specO : ThreeStageOuterSpec Digest AttO}
    {V : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {hvO : ComputesByteVerifier V specO.queryBoundVerifyO specO.verifyO}
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (hOuterStays :
      let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ l ko cp,
        Outcome (pairSetup (templateSetup sysA TA sysV TV) setupO) [] p l₀ → l₀ <+: l →
        Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
        specO.OuterStmt ko cp →
        ∀ c ∈ outerChildren l ko cp,
          CallsLogged (outerCalls l ko cp c) l →
          Outcome (R_inner.verifier.verifyM c) l true l)
    (hExec :
      let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ k l₀ l n,
        Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
        Accepts R_inner.verifier l n → R_inner.Good l n →
        oracleGatedFixedGood kA kV idxA (fun _ => children) (fun _ => calls) k l n) :
    OuterRelativizedAfter (pairSetup (templateSetup sysA TA sysV TV) setupO) specO hvO
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      outerChildren outerCalls :=
  OuterRelativizedAfter.of_innerPrefix hOuterStays
    (relativizedAfter_ixAggr_fixed_of_children_closed hkA hwtA hkV
      (fun _ => children) (fun _ => calls) hExec)

/-- Construct `MultiHopRelativizedAfter` for an `(m + 1)`-hop shrink chain wrapped around fixed-key
`aggregation-c^O` with setup-independent `(children, calls)`, discharging `innerRel` via
`MultiHopRelativizedAfter.of_innerPrefix` and leaving only `hFinalStays`, `hMidStays`, and
`hExec`. -/
theorem multiHopRelativizedAfter_of_ixAggr_fixed {K₂ K₃ : Type} {m : ℕ} {AttO : Type}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    {setupMid : OracleComp ByteAns K₂} {setupO : OracleComp ByteAns K₃}
    {specFinal : ThreeStageOuterSpec Digest AttO}
    {VFinal : (DomainSep.KeyedInput → Digest) → AttO → Bool}
    {vMid : Fin m → RomVerifier ByteAns ByteNode}
    {goodMid : Fin m → Log ByteAns → ByteNode → Prop}
    (children : Log ByteAns → ByteNode → List ByteNode)
    (calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
    (chMid : Fin m → Log ByteAns → ByteNode → List ByteNode)
    (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
    (callsMid : Fin m → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hFinalStays :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ l ko cp,
        Outcome (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO) [] p l₀ →
        l₀ <+: l →
        (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
          VFinal G (specFinal.attemptO ko cp) = true) →
        specFinal.OuterStmt ko cp →
        ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
          Outcome (finalChildVerifyM m vMid RInner.verifier c) l true l)
    (hMidStays :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ p l₀ (i : Fin m) l bn,
        Outcome (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO) [] p l₀ →
        l₀ <+: l →
        Accepts (vMid i) l bn → goodMid i l bn →
        ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
          Outcome (midChildVerifyM vMid RInner.verifier i c) l true l)
    (hExec :
      let RInner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA children calls
      ∀ k l₀ l n,
        Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
        Accepts RInner.verifier l n → RInner.Good l n →
        oracleGatedFixedGood kA kV idxA (fun _ => children) (fun _ => calls) k l n) :
    MultiHopRelativizedAfter
      (pairSetup (pairSetup (templateSetup sysA TA sysV TV) setupMid) setupO)
      specFinal VFinal vMid goodMid
      (twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV proofMessagesBytes
        (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV idxA children calls)
      chFinal chMid callsFinal callsMid :=
  MultiHopRelativizedAfter.of_innerPrefix hFinalStays hMidStays
    (relativizedAfter_ixAggr_fixed_of_children_closed hkA hwtA hkV
      (fun _ => children) (fun _ => calls) hExec)

/-- **1-hop transparent `OuterCompact` → `FixedIxvmKey` post-setup relativized-ROM extraction**
wrapping `OuterRelEp1Claim.outer_relativizedAfter_extract_fixed_ixvm_aggr` with
`outerRelativizedAfter_of_ixAggr_fixed`. Replaces the `OuterRelativizedAfter` premise with
`hOuterStays` and fixed-key child execution `hExec` on `sel.children` (discharging `innerRel` over
`setupI = templateSetup sysA TA sysV TV` and `ChildWeakBridgeG`). -/
theorem outer_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {profile : String} {Pf : Profile} {pre : Preset}
    (hP : outerProfile false profile = some Pf) (hpre : outerPreset profile = some pre)
    {keyO : Key} {sysO : System Goldilocks Digest} {TO : FixedTrace Goldilocks}
    (LO : OuterLink recursionSource recursionEntry keyO sysO TO recursionEntryIndex
      (tupleArgs (widths := [8, 8])) (tupleWords (widths := [8, 8])))
    (hret : retainedOkB retainedNamesRec LO.cert = true)
    (hsysO : keyO.toSystem = some sysO) (hckO : keyO.check = true) (hwO : keyO.wireOk = true)
    (hrootO : keyO.preprocessedCommit = some #[Cryptix.CertiFRI.P3.FixedKeygen.fixedRoot sysO TO])
    (hkcO : Pf.keyChecksOneShardImported pre (encodeKey keyO) TO false true = true)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Aiur.Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hkV : KeyFamilyOk kb kV sysV TV)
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
    let NO := Cryptix.CertiFRI.P3.ByteQueries.byteBatchQueries sysO.fri.numQueries Pf.bounds.shards
    let preambleOf : ByteArray × ByteArray → BatchPreamble Goldilocks Digest :=
      fun cp => (compactSingleOf (keyWith keyO default).compactShape cp.1 cp.2).preamble
    let setupI := twoKeySetup (sysA.withFixedCommit default) TA (sysV.withFixedCommit default) TV
    let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P
      hkA.chk hkA.sys_eq linkA
    let NS_I := fixedRootQueries starkModel (sysA.withFixedCommit default) TA +
      fixedRootQueries starkModel (sysV.withFixedCommit default) TV
    InnerAggrKeyBound progA kA ∧
    ∃ (vO : Digest × SAttemptPruned Goldilocks GoldilocksExt3 Digest → OracleComp ByteAns Bool)
      (hvO : ComputesByteVerifier (fixedSingleCheckOf Pf keyO sysO TO) (NTO + NO) vO),
      let specO := (outerTransparentImportedSpec Pf keyO sysO TO hvO).withStmt
        (fun _ cp => OuterMirrorLenientHolds (preambleOf cp))
      let setup := pairSetup setupI specO.setupO
      ∀ (innerCalls : Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (outerChildren : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (outerCalls : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns),
        let R_inner := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
          proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
          TA TV idxA sel.children innerCalls
        let R := outerUnifiedRecSystem specO hvO R_inner outerChildren outerCalls
        let ch := pruneLeaves (OuterExtractLeaf kA kV) R.children
        (∀ l ko cp,
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          OuterMirrorLenientHolds (preambleOf cp) →
          ∃ rootInner : ByteNode,
            outerChildren l ko cp = [rootInner] ∧
              OuterCompactStepWitnessed preambleOf cp rootInner) →
        (∀ p l₀ l ko cp,
          Outcome setup [] p l₀ → l₀ <+: l →
          Accepts (outerOnlyRomVerifier specO hvO) l (.outer ko cp) →
          specO.OuterStmt ko cp →
          ∀ c ∈ outerChildren l ko cp,
            CallsLogged (outerCalls l ko cp c) l →
            Outcome (R_inner.verifier.verifyM c) l true l) →
        (∀ k l₀ l n,
          Outcome setupI [] k l₀ → l₀ <+: l →
          Accepts R_inner.verifier l n → R_inner.Good l n →
          oracleGatedFixedGood kA kV idxA (fun _ => sel.children) (fun _ => innerCalls) k l n) →
        (∀ l n, RelativizedValid R_inner l n → ¬ IsVmNode kA kV n →
          FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l n)) ∧
        (∀ l n, RelativizedValid R l n → ¬ OuterExtractLeaf kA kV n →
          OuterInnerWitnessedRel preambleOf preparedA claimArgsOf
            (FixedExecChildren s kb tbl linkA.cert) kA kV n (ch l n)) ∧
        (∀ l n, RelativizedValid R l n → OuterExtractLeaf kA kV n →
          OuterExtractLeafValidFullVSet hΩ kA kV idxV n) ∧
        (∀ l n, OuterExtractLeaf kA kV n → ch l n = []) ∧
        ∀ (A : Type) (adv : (Digest × Digest) × ByteArray → OracleComp ByteAns A) (Q WO : ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          ∀ (WI : Bool → ℕ),
          (∀ b p, (adv p).QueryCost (twoKeyLoad (aiurProfile kA) (aiurProfile kV) b) (WI b)) →
          ∀ (output : (Digest × Digest) × A → ByteArray × ByteArray) (d : ℕ),
          let rootO : ((Digest × Digest) × Digest) × A → OuterExtractNode :=
            fun p => .outer p.1.2 (output (p.1.1, p.2))
          let E₃ := experiment R.verifier
            (afterSetup setup (fun p => adv (p.1, specO.vkBytesO p.2))) rootO
          let workO : ℝ := (((NTO + (NS_I + Q)) + (NTO + NO) + (NS_I * 2 + WO) : ℕ) : ℝ)
          let workI : ℝ :=
            (((NS_I + NTO + Q) + R.verifier.queries + max (WI true) (WI false) : ℕ) : ℝ)
          prob (fun rl l' =>
              specO.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (rootO rl.1.1) (1 + d) G) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (rootO rl.1.1) d rl.2)
            (resolveTree R (1 + d) (fun r => rootO r.1) E₃) [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 + 1 / (2 : ℝ) ^ 256 ∧
          prob (fun r l =>
              specO.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
              ValidTreeCallsLogged R l (rootO r.1) (1 + d) ∧
              OuterExtractedInnerFails preambleOf preparedA claimArgsOf
                (FixedExecChildren s kb tbl linkA.cert) kA kV InnerFails
                (RelativizedValid R) ch (rootO r.1) d l) E₃ [] ≤
            workO / 2 ^ 124 + workI / 2 ^ 123 := by
  obtain ⟨hKey, vO, hvO, hRest⟩ :=
    Refine.EndToEnd.OuterRelEp1Claim.outer_relativizedAfter_extract_fixed_ixvm_aggr
      hΩ hP hpre LO hret hsysO hckO hwO hrootO hkcO preparedA hsrc hfind P
      hkA.chk hkA.sys_eq linkA hkV.chk hkV.sys_eq hAggrKey hLeafSound InnerFails hImp s₀
  exact ⟨hKey, vO, hvO, fun innerCalls outerChildren outerCalls hOuterWit hOuterStays hExec =>
    hRest innerCalls outerChildren outerCalls hOuterWit
      (outerRelativizedAfter_of_ixAggr_fixed hkA hwtA hkV _ innerCalls outerChildren outerCalls
        hOuterStays hExec)⟩

/-- **4-hop (`3` pinned `lb = 4` intermediate hops + terminal `ShippedNarrowHop`) post-setup
relativized-ROM extraction** wrapping
`OuterRelEp1Claim.fourHop_relativizedAfter_extract_fixed_ixvm_aggr` with
`multiHopRelativizedAfter_of_ixAggr_fixed`. Replaces the `MultiHopRelativizedAfter` premise with
`hFinalStays`, `hMidStays`, and fixed-key child execution `hExec` on `sel.children` (discharging
`innerRel` over `templateSetup sysA TA sysV TV` and `ChildWeakBridgeG`). -/
theorem fourHop_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    (mid : Fin 3 → MidHopPinnedSpec) (hLast : ShippedNarrowHop)
    (pins : Fin 3 → OuterHopPin)
    (hBindPins : PinnedMidKeysBindPins (fun i => (mid i).vkBytes) pins)
    {progA : Aiur.Modules.Program Fp} (preparedA : Aiur.Modules.Prepared progA)
    {s : Aiur.Generic.Source Fp} (hsrc : preparedA.environment.source = s)
    (hfind : ∃ e, preparedA.find? ixAggrEntry = some e ∧ e.resolved.name = "MultiStark::ix_aggr")
    {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {rootA rootV : Digest} {idxA idxV : Nat} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hAggrKey : InnerAggrKeyBound progA kA)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (hkV : KeyFamilyOk kb kV sysV TV)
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
    let NSPre := NS_I + ∑ i : Fin 3, (mid i).setupQueries
    let setupPre := pairSetup (twoKeySetup sysA' TA sysV' TV) (midHopsSetup mid)
    let sel := fixedWeakSelector (aggrWeakHvM kA sysA TA) (vmWeakHvM kV sysV TV) P
      hkA.chk hkA.sys_eq linkA
    ∃ (pkg : ShippedFinalHopExtractPackage hLast)
      (vmMid : Fin 3 → Digest × PinnedBatch → OracleComp ByteAns Bool)
      (hvMid : ∀ i : Fin 3, ComputesByteVerifier
        (fixedCheckOf (mid i).P (mid i).key (mid i).sys (mid i).T) (mid i).verifyQueries (vmMid i)),
      let vMid : Fin 3 → RomVerifier ByteAns ByteNode :=
        fun i => midHopNodeVerifier (mid i).P (mid i).key proofMessagesBytes (hvMid i)
      let goodMid : Fin 3 → Log ByteAns → ByteNode → Prop :=
        fun i => midHopGood (mid i).P (mid i).key (mid i).sys (mid i).T (mid i).pre.theta
      let setup := pairSetup setupPre pkg.spec.setupO
      ∀ (chFinal : Log ByteAns → Digest → ByteArray × ByteArray → List ByteNode)
        (chMid : Fin 3 → Log ByteAns → ByteNode → List ByteNode)
        (callsFinal : Log ByteAns → Digest → ByteArray × ByteArray → ByteNode → Log ByteAns)
        (callsMid : Fin 3 → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
        (callsInner : Log ByteAns → ByteNode → ByteNode → Log ByteAns),
        let RInner := twoKeyEntryRecSystemWeakM PA PV kA kV proofMessagesBytes
          sysA' sysV' TA TV idxA sel.children callsInner
        let R := multiHopUnifiedRecSystem pkg.spec pkg.hv vMid goodMid RInner
          chFinal chMid callsFinal callsMid
        let ch := pruneLeaves (MultiHopExtractLeaf 3 kA kV) R.children
        (∀ p l₀ l ko cp,
          Outcome setup [] p l₀ → l₀ <+: l →
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∀ c ∈ chFinal l ko cp, CallsLogged (callsFinal l ko cp c) l →
            Outcome (finalChildVerifyM 3 vMid RInner.verifier c) l true l) →
        (∀ p l₀ (i : Fin 3) l bn,
          Outcome setup [] p l₀ → l₀ <+: l →
          Accepts (vMid i) l bn → goodMid i l bn →
          ∀ c ∈ chMid i l bn, CallsLogged (callsMid i l bn c) l →
            Outcome (midChildVerifyM vMid RInner.verifier i c) l true l) →
        (∀ k l₀ l n,
          Outcome (twoKeySetup sysA' TA sysV' TV) [] k l₀ → l₀ <+: l →
          Accepts RInner.verifier l n → RInner.Good l n →
          oracleGatedFixedGood kA kV idxA (fun _ => sel.children) (fun _ => callsInner) k l n) →
        (∀ l ko cp,
          (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l.dlookup x = some y → G x = y) ∧
            pkg.V G (pkg.spec.attemptO ko cp) = true) →
          pkg.spec.OuterStmt ko cp →
          ∃ childBn : ByteNode, chFinal l ko cp = [childBn] ∧ FinalHopStepWitnessed hLast cp childBn) →
        (∀ (i : Fin 3) l bn,
          Accepts (vMid i) l bn → goodMid i l bn →
          ∃ childBn : ByteNode, chMid i l bn = [childBn] ∧ MidHopStepWitnessed (pins i) bn childBn) →
        ∀ (A : Type)
          (adv : ((Digest × Digest) × (Fin 3 → Digest)) × ByteArray → OracleComp ByteAns A)
          (Q WO : ℕ) (WM : Fin 3 → ℕ) (WI : Bool → ℕ),
          (∀ p, (adv p).QueryBound Q) →
          (∀ p, (adv p).QueryCost (transcriptLoad .v6Single 2) WO) →
          (∀ (i : Fin 3) p, (adv p).QueryCost (mid i).load (WM i)) →
          (∀ (b : Bool) p, (adv p).QueryCost (twoKeyLoad PA PV b) (WI b)) →
          ∀ (output : ((Digest × Digest) × (Fin 3 → Digest)) × A → ByteArray × ByteArray)
            (vkDig cb : Fin compactFourHops → ByteArray)
            (R_final : Tiling2RootSpec hLast.toCompressWrapNarrowHop.base) (d : ℕ),
          let workFinal : ℝ :=
            (((NS_O + (NSPre + Q)) + NV_O +
              (if hLast.isTransparent then NSPre * 2 + WO else 0) : ℕ) : ℝ)
          let tailErr : ℝ := multiHopAfterTailErr (NSPre + NS_O) NV_O mid ND_I Q WM WI
          let root : (((Digest × Digest) × (Fin 3 → Digest)) × Digest) × A → MultiHopExtractNode 3 :=
            fun p => .finalHop p.1.2 (output (p.1.1, p.2))
          let E₀ := experiment R.verifier
            (afterSetup setup (fun p => adv (p.1, pkg.spec.vkBytesO p.2))) root
          let pRes := prob (fun rl l' =>
              pkg.spec.OuterAccepts rl.1.1.1.2 (output (rl.1.1.1.1, rl.1.1.2)) rl.2 ∧
              (∃ G : DomainSep.KeyedInput → Digest, (∀ x y, l'.dlookup x = some y → G x = y) ∧
                ValidTreeOracleConsistent R rl.2 (root rl.1.1) (compactFourHops + d) G) ∧
              PinnedMultiHopExtractedFails (fun i => (mid i).vkBytes) hLast pins preparedA
                claimArgsOf (FixedExecChildren s kb tbl linkA.cert) kA kV vkDig cb R_final
                InnerFails (RelativizedValid R) ch (root rl.1.1) d rl.2)
            (resolveTree R (compactFourHops + d) (fun r => root r.1) E₀) []
          let pLog := prob (fun r l =>
              pkg.spec.OuterAccepts r.1.1.2 (output (r.1.1.1, r.1.2)) l ∧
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
  obtain ⟨pkg, vmMid, hvMid, hRest⟩ :=
    Refine.EndToEnd.OuterRelEp1Claim.fourHop_relativizedAfter_extract_fixed_ixvm_aggr
      hΩ mid hLast pins hBindPins preparedA hsrc hfind P hAggrKey
      hkA.chk hkA.sys_eq linkA hkV.chk hkV.sys_eq hLeafSound InnerFails hImp s₀
  exact ⟨pkg, vmMid, hvMid, fun chFinal chMid callsFinal callsMid callsInner
      hFinalStays hMidStays hExec hFinalWit hMidWit =>
    hRest chFinal chMid callsFinal callsMid callsInner
      (multiHopRelativizedAfter_of_ixAggr_fixed hkA hwtA hkV _ callsInner
        chFinal chMid callsFinal callsMid hFinalStays hMidStays hExec)
      hFinalWit hMidWit⟩

/-! ## Section 5: Non-Vacuity Witnesses and Negative Controls -/

/-- Re-export of `Oracle.RelativizedAggrCore.oracleGate_aggr_realizable_forall_G`: realizes all
three Protocol `v6` oracle gates for every `G : ByteOracleFn`, plus a depth-`d` post-setup
`RelativizedAfter` chain over `ByteAns` with acceptance/consistency probability `1` and failure
bound `≤ 1 / 2 ^ 256 < 1` (`≤ 0` logged). -/
theorem oracleGate_aggr_realizable_forall_G (d : ℕ) :
    (∀ G : ByteOracleFn,
      (∃ (before : Heap F) (ap bp res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsExprWithHints (toOracleGateWorld MultiStarkSource.Aggregate.source) (OracleHintRel G)
          [] [("ap", ap), ("bp", bp)] (mmcsCompressGateBody "ap" "bp") before res after [] ∧
        ObsFnV6 W G "Mmcs::mmcs_compress" [ap, bp] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateSetupQuery, G v6GateSetupQuery)]) ∧
      (∃ (before : Heap F) (rp lp res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsFnV6 W G "Pcs::leaf_hash_at" [rp, lp, Refine.natV 0] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateLeafQuery, G v6GateLeafQuery)]) ∧
      (∃ (before : Heap F) (ip op res : SourceValue F) (after : Heap F) (log : OracleTrace),
        ObsFnV6 W G "Transcript::ch_sample8" [ip, op] before res after [] log ∧
        TraceConsistent G log ∧ AllV6BatchQueries log ∧
        OracleConsistent (oracleTraceToLog log) G ∧
        log = [(v6GateTxQuery, G v6GateTxQuery)])) ∧
    RelativizedAfter v6GateSetup v6GateChainSystem ∧
    (let Leaf : Option (ℕ × Digest × Digest × Digest) → Prop :=
      fun n => match n with | some (0, _, _, _) => True | _ => False
     let TreeFails : (Log ByteAns → Option (ℕ × Digest × Digest × Digest) →
         List (Option (ℕ × Digest × Digest × Digest))) → Option (ℕ × Digest × Digest × Digest) →
         ℕ → Log ByteAns → Prop :=
       fun ch n₀ d' l => ∃ p m, p.length ≤ d' ∧ nodeAt ch l n₀ p = some m ∧ Leaf m ∧
         m.isSome ≠ true
     let adv : Digest → OracleComp ByteAns (Digest × Digest) := fun _ =>
       (OracleComp.query v6GateLeafQuery).bind fun dl =>
         (OracleComp.query v6GateTxQuery).bind fun dt => .pure (dl, dt)
     let root : Digest × Digest × Digest → Option (ℕ × Digest × Digest × Digest) :=
       fun p => some (d, p.1, p.2.1, p.2.2)
     prob (fun rl l' => rl.1.2 = true ∧
         ∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent (v6GateChainSystem rl.1.1.1) rl.2 (root rl.1.1) d G)
       (resolveTreeAfter v6GateChainSystem d (fun r => r.1.1) (fun r => root r.1)
         (experiment Oracle.RelativizedAggrCore.v6GateVerifier (afterSetup v6GateSetup adv) root))
       [] = 1 ∧
     prob (fun rl l' => rl.1.2 = true ∧
         (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
           ValidTreeOracleConsistent (v6GateChainSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
         TreeFails (pruneLeaves Leaf (v6GateChainSystem rl.1.1.1).children) (root rl.1.1) d rl.2)
       (resolveTreeAfter v6GateChainSystem d (fun r => r.1.1) (fun r => root r.1)
         (experiment Oracle.RelativizedAggrCore.v6GateVerifier (afterSetup v6GateSetup adv) root))
       [] ≤ 1 / (2 : ℝ) ^ 256 ∧
     (1 : ℝ) / (2 : ℝ) ^ 256 < 1 ∧
     prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (v6GateChainSystem r.1.1) l (root r.1) d ∧
         TreeFails (pruneLeaves Leaf (v6GateChainSystem r.1.1).children) (root r.1) d l)
       (experiment Oracle.RelativizedAggrCore.v6GateVerifier (afterSetup v6GateSetup adv) root)
       [] ≤ 0) :=
  RelativizedAggrCore.oracleGate_aggr_realizable_forall_G d

/-- Re-export of `Oracle.RelativizedAggrCore.not_relativizedAfter_of_unlogged_child_query`:
omitting a single `pinnedBatchCheckWeakQueries` query of a selected child refutes
`RelativizedAfter`. -/
theorem not_relativizedAfter_of_unlogged_child_query
    {kA kV : Key} {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    {G : ByteOracleFn} {k : Digest × Digest} {l₀ l : Log ByteAns} {n c : ByteNode}
    {x : DomainSep.KeyedInput}
    (hsetup : Outcome (templateSetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hAcc : Accepts (templateVerifier kA kV sysA sysV TA TV idxA) l n)
    (hGood : twoKeyGood (aiurProfile kA) (aiurProfile kV) kA kV
      (sysA.withFixedCommit default) (sysV.withFixedCommit default) TA TV l n)
    (hc : c ∈ children k l n)
    (hlogged : CallsLogged (calls k l n c) l)
    (hG : ∀ q y, l.dlookup q = some y → G q = y)
    (hmiss : l.dlookup x = none)
    (hchild :
      (c.1 = setupVkA kA k ∧
        x ∈ pinnedBatchCheckWeakQueries (aiurProfile kA) (keyWith kA k.1)
          ((sysA.withFixedCommit default).withFixedCommit k.1) G
          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf c.2.2)) ∨
      (IsVmNode kA kV c ∧ c.1 = setupVkV kV k ∧
        x ∈ pinnedBatchCheckWeakQueries (aiurProfile kV) (keyWith kV k.2)
          ((sysV.withFixedCommit default).withFixedCommit k.2) G
          (Cryptix.CertiFRI.P3.ByteLinkPinned.pinnedBatchOf c.2.2))) :
    ¬ RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k' => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k') (calls k') :=
  RelativizedAggrCore.not_relativizedAfter_of_unlogged_child_query hdecA hdecV hsetup hpre hAcc
    hGood hc hlogged hG hmiss hchild

/-- Re-export of `Oracle.RelativizedAggrCore.not_relativizedAfter_v6Gate_dropped_query`: dropping
`v6GateTxQuery` from `v6GateChainSystem`'s edge call table refutes `RelativizedAfter`. -/
theorem not_relativizedAfter_v6Gate_dropped_query :
    ¬ RelativizedAfter v6GateSetup fun k =>
      { v6GateChainSystem k with
        calls := fun _ n _ => match n with
          | some (_, _, dl, _) => [⟨v6GateLeafQuery, dl⟩]
          | none => [] } :=
  RelativizedAggrCore.not_relativizedAfter_v6Gate_dropped_query

/-- Re-export of `Oracle.RelativizedAggrCore.not_relativized_v6GateChain`: dropping the setup
prefix guard `l₀ <+: l` refutes unguarded `Relativized` on `v6GateChainSystem`. -/
theorem not_relativized_v6GateChain (d₀ : Digest) : ¬ Relativized (v6GateChainSystem d₀) :=
  RelativizedAggrCore.not_relativized_v6GateChain d₀

/-! ## Section 6: Axiom Audits -/

/-- info: 'Oracle.RelativizedAggr.relativizedAfter_ixAggr_generic_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.relativizedAfter_ixAggr_generic_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_explicit_badEvents_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_logged_bits_123_explicit_badEvents_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_bits_123_rom_charged_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_oracleGate_pcd_logged_bits_123_rom_charged_closed

/-- info: 'Oracle.RelativizedAggr.ixAggr_twoKeyEntry_pcd_bits_123_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.ixAggr_twoKeyEntry_pcd_bits_123_closed

/-- info: 'Oracle.RelativizedAggr.generic_aggr_capstone_of_oracleGate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.generic_aggr_capstone_of_oracleGate_closed

/-- info: 'Oracle.RelativizedAggr.relativizedAfter_ixAggr_fixed_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.relativizedAfter_ixAggr_fixed_closed

/-- info: 'Oracle.RelativizedAggr.fixed_aggr_capstone_of_oracleGate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.fixed_aggr_capstone_of_oracleGate_closed

/-- info: 'Oracle.RelativizedAggr.outer_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.outer_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate

/-- info: 'Oracle.RelativizedAggr.fourHop_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.fourHop_relativizedAfter_extract_fixed_ixvm_aggr_of_oracleGate

/-! ## Section 7: Callback-Free Tree-Order Content-Fidelity Capstones (`AggrFidelity`) -/

/-- **Callback-free 123-bit fixed-key oracle-gate tree-order `VSet.{u}` content-fidelity capstone
(`fixed_aggr_fidelity_capstone_of_oracleGate_closed`):**
snaps `relativizedAfter_ixAggr_fixed_obligation_closed` directly into
`RelativizedAggrCapstone.fixed_aggr_relativizedAfter_fidelity_vset_bits_123` with ZERO
`ChildWeakBridgeG`, ZERO `PartitionChannelConsistent`, ZERO `WellFounded Dep`, and ZERO
`TopoShardOrdered`. -/
theorem fixed_aggr_fidelity_capstone_of_oracleGate_closed.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversalRel.StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA (fun _ => sel.children) calls k l n)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_closed s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hExec
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        Refine.EndToEnd.RelativizedAggrCapstone.FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV)
          P hkA.chk hkA.sys_eq linkA calls rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_fidelity_vset_bits_123 hΩ
    P hkA.chk hkA.sys_eq linkA hkV.chk hkV.sys_eq s₀ calls
    (relativizedAfter_ixAggr_fixed_of_children_closed hkA hwtA hkV
      (fun _ => (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA).children)
      calls hExec)
    d adv hQ root hW

/-- Logged twin of `fixed_aggr_fidelity_capstone_of_oracleGate_closed` (no `+ 1 / 2 ^ 256`). -/
theorem fixed_aggr_fidelity_logged_capstone_of_oracleGate_closed.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversalRel.StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hExec : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      oracleGatedFixedGood kA kV idxA (fun _ => sel.children) calls k l n)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_closed s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hExec
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (ob.recSystem r.1.1) l (root r.1) d ∧
        Refine.EndToEnd.RelativizedAggrCapstone.FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV)
          P hkA.chk hkA.sys_eq linkA calls r.1.1 sel.children (root r.1) d l)
      (experiment ob.verifier (afterSetup ob.setup adv) root) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  Refine.EndToEnd.RelativizedAggrCapstone.fixed_aggr_relativizedAfter_fidelity_vset_logged_bits_123 hΩ
    P hkA.chk hkA.sys_eq linkA hkV.chk hkV.sys_eq s₀ calls
    (relativizedAfter_ixAggr_fixed_of_children_closed hkA hwtA hkV
      (fun _ => (fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA).children)
      calls hExec)
    d adv hQ root hW

/-- **Callback-free 123-bit generic oracle-gate tree-order `VSet.{u}` content-fidelity capstone
(`generic_aggr_fidelity_capstone_of_oracleGate_closed`):**
snaps `generic_aggr_capstone_of_oracleGate_closed` directly into `AggrFidelity.aggregate_fidelity_of_inorder_stored_VSet`
for any caller-supplied failure predicate discharged from the valid tree + `InorderDischarged`
fidelity fold (zero `ChildWeakBridgeG`, zero `PartitionChannelConsistent`, zero `WellFounded Dep`). -/
theorem generic_aggr_fidelity_capstone_of_oracleGate_closed.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {source : Aiur.Generic.Source F} {entry : String}
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA idxV : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV) (hwtV : keyRowWeightsMirrorOk kV = true)
    (linkA : DigestLink source entry kA sysA TA idxA)
    (unitA : linkA.result = .tuple [])
    (hEntry : CompiledAggrEntrySound source entry)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hMatch : ∀ k l₀ l n,
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      ∀ c ∈ sel.children l n, ∃ G cs tr,
        OracleGatedAggrWitness aggrRepIface kA kV idxA k n G cs tr ∧
        c ∈ decodedChildren (childDec aggrRepIface) cs ∧
        CallsLogged (oracleTraceToLog (childTraceCore G c)) (calls k l n c))
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : letI := Ix.Kernel.VSet.setTheoryOfOmegaUniverses hΩ
      ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
        hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
      let ob := relativizedAfter_ixAggr_obligation_of_children_closed s₀ hkA hwtA hkV hwtV
        (fun _ => sel.children) calls hMatch
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        Refine.EndToEnd.AcceptedSoundGeneric.GenericInnerWitnessed source entry kA kV idxA n
          (sel.children l' n)) →
      (∀ (leaves : List ByteNode) (subj asm : ByteNode → _root_.Address → Prop)
         (rootS rootA : _root_.Address → Prop)
         (entryOf : ByteNode → IxCCAiur.Compression.Refine.AggrFidelity.VerifiedLeafEntry),
        _root_.Aggr.InorderDischarged subj asm leaves rootS rootA →
        (∀ x, ¬ rootA x) →
        (∀ lf ∈ leaves, ∀ s, subj lf s →
          IxCCAiur.IxVM.WireLift.digestWordsOfAddress s ∈ (entryOf lf).r.seeds) →
        (∀ lf ∈ leaves, ∀ X₀,
          IxCCAiur.Compression.Refine.AggrFidelity.AggrStateValid Ix.Kernel.VSet.{u}
            (leaves.map (fun x => (entryOf x).r)) X₀ →
          (∀ a, asm lf a →
            IxCCAiur.Compression.Refine.AggrFidelity.AddrStoredInEnv
              (leaves.map (fun x => (entryOf x).r)) X₀ a) →
          IxCCAiur.IxVM.Fidelity.LeafBase Ix.Kernel.VSet.{u} (entryOf lf).r X₀) →
        let rs := leaves.map (fun lf => (entryOf lf).r)
        let X := IxCCAiur.Compression.Refine.AggrFidelity.aggrEnv rs
        Ix.Kernel.Model.EnvModelTU Ix.Kernel.VSet.{u} .verified X ∧
        Ix.Kernel.Model.EnvModelT Ix.Kernel.VSet.{u} .verified X ∧
        Nonempty (Ix.Kernel.Model Ix.Kernel.VSet.{u} X) ∧
        IxCCAiur.Compression.Refine.AggrFidelity.AggrOwnedFidelity rs X ∧
        (∀ lf ∈ leaves, Ix.Kernel.EnvExtCoherent (entryOf lf).r.env X ∧
          IxCCAiur.IxVM.Fidelity.PublicFidelityFull (entryOf lf).r) ∧
        (∀ s, rootS s → IxCCAiur.Compression.Refine.AggrFidelity.AddrStoredInEnv rs X s) ∧
        (∀ ci ∈ X.consts, ci.toConstantVal.type = .const Ix.Kernel.falseName [] → False)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := genericWeakSelectorM (kV := kV) (sysV := sysV) (TV := TV)
      hkA.dec hkA.chk hkA.sys_eq linkA unitA hEntry
    let ob := relativizedAfter_ixAggr_obligation_of_children_closed s₀ hkA hwtA hkV hwtV
      (fun _ => sel.children) calls hMatch
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  generic_aggr_capstone_of_oracleGate_closed (idxV := idxV) hkA hwtA hkV hwtV linkA unitA hEntry s₀
    calls hMatch TreeFails d
    (fun k l n₀ hall hleaf hinner =>
      hNotFails k l n₀ hall hleaf hinner (fun _ _ _ _ _ entryOf hOrd hEmpty hSubjSeed hBase =>
        let h := IxCCAiur.Compression.Refine.AggrFidelity.aggregate_fidelity_of_inorder_stored_VSet hΩ
          entryOf hOrd hEmpty hSubjSeed hBase
        ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩))
    adv hQ root hW

/-- info: 'Oracle.RelativizedAggr.fixed_aggr_fidelity_capstone_of_oracleGate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.fixed_aggr_fidelity_capstone_of_oracleGate_closed

/-- info: 'Oracle.RelativizedAggr.fixed_aggr_fidelity_logged_capstone_of_oracleGate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.fixed_aggr_fidelity_logged_capstone_of_oracleGate_closed

/-- info: 'Oracle.RelativizedAggr.generic_aggr_fidelity_capstone_of_oracleGate_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.generic_aggr_fidelity_capstone_of_oracleGate_closed

/-! ## Section 8: `hExec`-Eliminated Fixed-Key Wrappers (`Oracle.FixedExecDischarge`) -/

/-- Witness that a fixed-key `MultiStark::ix_aggr` parent execution under `ObsFnV6` (across all 19
shapes `0..18`) covers every child in `children k l n`, enabling
`Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG` to eliminate `hExec`. -/
def FixedParentObservedG (kA kV : Key) (idxA : ℕ)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (k : Digest × Digest) (l : Log ByteAns) (n : ByteNode) : Prop :=
  ∃ (s : Aiur.Generic.Source F) (G : ByteOracleFn) (kb : ByteArray) (tbl : FlatIxvmTables)
    (ad od : Digest32Words) (r : SourceValue F) (t : Heap F)
    (cs : List (Call F)) (log : List Oracle.ObsFnGBridge.V6Entry),
    Refine.Aggr.FixedParent.check s = true ∧
    Refine.Aggr.FixedVerifier.programChecks s kb tbl = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedDispatch.fixedPolicyFns = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedChallengeFns = true ∧
    Oracle.ObsFnGBridge.fnsFreeOfV6 s RefineG.FixedShard.fixedShardFns = true ∧
    WireBridge.FixedChild.checkKey kb = true ∧
    WireBridge.FixedChild.tableFor kb = some tbl ∧
    kb.size < 2 ^ 40 ∧
    kb = setupVkV kV k ∧
    (∀ (cb pb : ByteArray), IsVmNode kA kV (kb, cb, pb)) ∧
    Refine.Aggr.WordsCanon ad ∧ Refine.Aggr.WordsCanon od ∧
    ObsFnV6 s.world G "MultiStark::ix_aggr"
      [Refine.Aggr.wordsV ad, Refine.Aggr.wordsV od] [] r t cs log ∧
    Refine.FieldArgsBounded cs Refine.callBound ∧
    RefineG.Transcript.SampleBoundG G 64 cs ∧
    Oracle.RelativizedAggrCore.AllowedBlobPins kA kV k ad ∧
    (∀ blob : List UInt8, blob.length = 144 → ad = Refine.Aggr.B2M16.b2m16KeyDigest blob →
      (Refine.Aggr.FixedAllowed.params blob).aggrIdx = idxA) ∧
    (∀ (ck cb pb : ByteArray) (cd : Digest32Words),
      Refine.Aggr.B2M16.b2m16Addr ck.data.toList =
        Refine.Aggr.B2M16.b2m16Addr (setupVkA kA k).data.toList →
      BoundClaim idxA (ck, cb, pb) ad cd →
      Oracle.FixedExecDischarge.FixedSlotSideConds kA idxA k (ck, cb, pb)) ∧
    (∀ (B : StarkWire.BatchProof),
      (Refine.Aggr.FixedBatch.encoded B).size = Refine.ProofDes.szBatch 1 B →
      Refine.ProofDes.szBatch 1 B < 2 ^ 40) ∧
    (∀ (blob : List UInt8) (shape : Nat) (recChildren : List ByteNode),
      blob.length = 144 → ad = Refine.Aggr.B2M16.b2m16KeyDigest blob → shape < 19 →
      recChildren.length ≤ 2 →
      (∀ rc ∈ recChildren, ∃ childTr : OracleTrace,
        Oracle.RelativizedAggrCore.FixedAggrChildExec kA kV idxA k G rc childTr ∧
        (∀ e ∈ childTr, e ∈ log)) →
      ∀ c ∈ children k l n, c ∈ recChildren) ∧
    (∀ c ∈ children k l n,
      (∀ x y, (calls k l n c).dlookup x = some y → G x = y) ∧
      CallsLogged (oracleTraceToLog log) (calls k l n c))

/-- Discharge `oracleGatedFixedGood` directly from `FixedParentObservedG` via
`Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG` (all 19 shapes `0..18`). -/
theorem oracleGatedFixedGood_of_fixedParentObservedG {kA kV : Key} {idxA : ℕ}
    {children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode}
    {calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    {k : Digest × Digest} {l : Log ByteAns} {n : ByteNode}
    (h : FixedParentObservedG kA kV idxA children calls k l n) :
    oracleGatedFixedGood kA kV idxA children calls k l n := by
  obtain ⟨s, G, kb, tbl, ad, od, r, t, cs, log,
    hShapes, hChecks, hPolFree, hChFree, hShardFree, hValid, hTable, hKlen, hkbV, hvm,
    hAuth, hOut, hOb, hBound, hSamp, hPins, hIdxA, hRecSide, hLeafSize,
    hSub, hLog⟩ := h
  obtain ⟨blob, shape, recChildren, hblen, had, hlt, hlen2, hrec⟩ :=
    Oracle.FixedExecDischarge.fixedChildExec_of_parent_observedG
      hShapes hChecks hPolFree hChFree hShardFree hValid hTable hKlen hkbV hvm
      hAuth hOut hOb hBound hSamp hPins hIdxA hRecSide hLeafSize
  have hcon := obsFnG_v6_traceConsistent hOb
  exact Oracle.FixedExecDischarge.oracleGatedFixedGood_of_parent_observedG (fun c hc =>
    let ⟨hG, hlogged⟩ := hLog c hc
    ⟨G, log, hcon, hG, hrec c (hSub blob shape recChildren hblen had hlt hlen2 hrec c hc), hlogged⟩)

/-- `hExec`-eliminated twin of `relativizedAfter_ixAggr_fixed_of_children_closed`. -/
theorem relativizedAfter_ixAggr_fixed_of_parent_observedG {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hParent : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      FixedParentObservedG kA kV idxA children calls k l n) :
    RelativizedAfter (templateSetup sysA TA sysV TV)
      fun k => twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k) :=
  relativizedAfter_ixAggr_fixed_of_children_closed hkA hwtA hkV children calls
    (fun k l₀ l n h1 h2 h3 h4 =>
      oracleGatedFixedGood_of_fixedParentObservedG (hParent k l₀ l n h1 h2 h3 h4))

/-- `hExec`-eliminated twin of `relativizedAfter_ixAggr_fixed_obligation_closed`. -/
def relativizedAfter_ixAggr_fixed_obligation_of_parent_observedG
    {vkA vkV : ByteArray} {kA kV : Key}
    {sysA sysV : System Goldilocks Digest} {TA TV : FixedTrace Goldilocks} {idxA : ℕ}
    (s₀ : Digest)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk vkV kV sysV TV)
    (children : Digest × Digest → Log ByteAns → ByteNode → List ByteNode)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hParent : ∀ k l₀ l n,
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA (children k) (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      FixedParentObservedG kA kV idxA children calls k l n) :
    RelativizedAggrObligation vkA vkV kA kV TA TV sysA sysV idxA children :=
  relativizedAfter_ixAggr_fixed_obligation_closed s₀ hkA hwtA hkV children calls
    (fun k l₀ l n h1 h2 h3 h4 =>
      oracleGatedFixedGood_of_fixedParentObservedG (hParent k l₀ l n h1 h2 h3 h4))

/-- `hExec`-eliminated twin of `fixed_aggr_capstone_of_oracleGate_closed`. -/
theorem fixed_aggr_capstone_of_parent_observedG
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : StaticPolicy s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hParent : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      FixedParentObservedG kA kV idxA (fun _ => sel.children) calls k l n)
    (TreeFails : Digest × Digest → (Log ByteAns → ByteNode → List ByteNode) → ByteNode → ℕ →
      Log ByteAns → Prop)
    (d : ℕ)
    (hNotFails : ∀ (k : Digest × Digest) (l : Log ByteAns) (n₀ : ByteNode),
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
      let ob := relativizedAfter_ixAggr_fixed_obligation_of_parent_observedG s₀ hkA hwtA hkV
        (fun _ => sel.children) calls hParent
      (∀ p n, p.length ≤ d → nodeAt sel.children l n₀ p = some n →
        RelativizedValid (ob.recSystem k) l n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → IsVmNode kA kV n →
        Ix.Cert.Aggr.MultiStarkAggrPcd.VmChildStatementWithCap MAX_BATCH_ROWS
          kA kV sysV TV idxV n) →
      (∀ l' n, RelativizedValid (ob.recSystem k) l' n → ¬ IsVmNode kA kV n →
        FixedInnerWitnessed s kb tbl linkA.cert kA kV idxA n (sel.children l' n)) →
      ¬ TreeFails k sel.children n₀ d l)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_of_parent_observedG s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hParent
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        TreeFails rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_capstone_of_oracleGate_closed P hkA hwtA hkV linkA s₀ calls
    (fun k l₀ l n h1 h2 h3 h4 =>
      oracleGatedFixedGood_of_fixedParentObservedG (hParent k l₀ l n h1 h2 h3 h4))
    TreeFails d hNotFails adv hQ root hW

/-- `hExec`-eliminated twin of `fixed_aggr_fidelity_capstone_of_oracleGate_closed`. -/
theorem fixed_aggr_fidelity_capstone_of_parent_observedG.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversalRel.StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hParent : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      FixedParentObservedG kA kV idxA (fun _ => sel.children) calls k l n)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_of_parent_observedG s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hParent
    prob (fun rl l' => rl.1.2 = true ∧
        (∃ G : ByteOracleFn, (∀ x y, l'.dlookup x = some y → G x = y) ∧
          ValidTreeOracleConsistent (ob.recSystem rl.1.1.1) rl.2 (root rl.1.1) d G) ∧
        Refine.EndToEnd.RelativizedAggrCapstone.FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV)
          P hkA.chk hkA.sys_eq linkA calls rl.1.1.1 sel.children (root rl.1.1) d rl.2)
      (resolveTreeAfter ob.recSystem d (fun r => r.1.1) (fun r => root r.1)
        (experiment ob.verifier (afterSetup ob.setup adv) root)) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 +
        1 / (2 : ℝ) ^ 256 :=
  fixed_aggr_fidelity_capstone_of_oracleGate_closed hΩ P hkA hwtA hkV linkA s₀ calls
    (fun k l₀ l n h1 h2 h3 h4 =>
      oracleGatedFixedGood_of_fixedParentObservedG (hParent k l₀ l n h1 h2 h3 h4))
    d adv hQ root hW

/-- `hExec`-eliminated twin of `fixed_aggr_fidelity_logged_capstone_of_oracleGate_closed`. -/
theorem fixed_aggr_fidelity_logged_capstone_of_parent_observedG.{u}
    (hΩ : Ix.Kernel.VSet.OmegaUniverses.{u})
    {s : Aiur.Generic.Source F} {kb vkA : ByteArray} {tbl : FlatIxvmTables}
    {kA kV : Key} {sysA sysV : System Goldilocks Digest}
    {TA TV : FixedTrace Goldilocks} {rootA rootV : Digest}
    {idxA idxV : ℕ} {blob : List UInt8}
    (P : Refine.Aggr.FixedTraversalRel.StaticPolicyRel s kb vkA tbl kA kV rootA rootV idxA idxV blob)
    (hkA : KeyFamilyOk vkA kA sysA TA) (hwtA : keyRowWeightsMirrorOk kA = true)
    (hkV : KeyFamilyOk kb kV sysV TV)
    (linkA : DigestLink s "MultiStark::ix_aggr" kA sysA TA idxA)
    (s₀ : Digest)
    (calls : Digest × Digest → Log ByteAns → ByteNode → ByteNode → Log ByteAns)
    (hParent : ∀ k l₀ l n,
      let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
      let Rk := twoKeyEntryRecSystemWeakM (aiurProfile kA) (aiurProfile kV) kA kV
        proofMessagesBytes (sysA.withFixedCommit default) (sysV.withFixedCommit default)
        TA TV idxA sel.children (calls k)
      Outcome (templateSetup sysA TA sysV TV) [] k l₀ → l₀ <+: l →
      Accepts Rk.verifier l n → Rk.Good l n →
      FixedParentObservedG kA kV idxA (fun _ => sel.children) calls k l n)
    (d : ℕ)
    {A : Type} (adv : Digest × Digest → OracleComp ByteAns A) {Q : ℕ}
    (hQ : ∀ k, (adv k).QueryBound Q) (root : (Digest × Digest) × A → ByteNode)
    {W : Bool → ℕ}
    (hW : LoadBounded (twoKeyLoad (aiurProfile kA) (aiurProfile kV)) W A adv root) :
    let sel := fixedWeakSelectorM (sysV := sysV) (TV := TV) P.toStaticPolicy hkA.chk hkA.sys_eq linkA
    let ob := relativizedAfter_ixAggr_fixed_obligation_of_parent_observedG s₀ hkA hwtA hkV
      (fun _ => sel.children) calls hParent
    prob (fun r l => r.2 = true ∧ ValidTreeCallsLogged (ob.recSystem r.1.1) l (root r.1) d ∧
        Refine.EndToEnd.RelativizedAggrCapstone.FixedTreeFidelityFails hΩ (sysV := sysV) (TV := TV)
          P hkA.chk hkA.sys_eq linkA calls r.1.1 sel.children (root r.1) d l)
      (experiment ob.verifier (afterSetup ob.setup adv) root) [] ≤
      (((ob.setupQueries + Q) + ob.verifier.queries + max (W true) (W false) : ℕ) : ℝ) / 2 ^ 123 :=
  fixed_aggr_fidelity_logged_capstone_of_oracleGate_closed hΩ P hkA hwtA hkV linkA s₀ calls
    (fun k l₀ l n h1 h2 h3 h4 =>
      oracleGatedFixedGood_of_fixedParentObservedG (hParent k l₀ l n h1 h2 h3 h4))
    d adv hQ root hW

/-- info: 'Oracle.RelativizedAggr.relativizedAfter_ixAggr_fixed_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.relativizedAfter_ixAggr_fixed_of_parent_observedG

/-- info: 'Oracle.RelativizedAggr.fixed_aggr_fidelity_capstone_of_parent_observedG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.RelativizedAggr.fixed_aggr_fidelity_capstone_of_parent_observedG

end Oracle.RelativizedAggr
