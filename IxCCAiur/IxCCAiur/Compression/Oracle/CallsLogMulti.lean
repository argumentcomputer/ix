import IxCCAiur.Compression.Oracle.CallsLog
import IxCCAiur.Compression.Oracle.Wb.OuterHopWeakG

/-! # End-to-End Multi-Arity Outer-Hop Query-Log Completeness (`Oracle.CallsLogMulti`)

Closes the multi-arity (`1 ≤ maxLogArity ≤ 3`, arbitrary `logFinalPolyLen`) `WireBridge` and
oracle query-log-completeness pipeline for outer shrink hops against the exact concrete sequential
oracle verifiers already defined in `Ix.Cert.Aggr.FixedCheckM` (`verifyFromTensorMultiArityM`,
`verifyFromTensorM`, `shardOkPinnedWithM`, `verifyBatchPinnedWithM`, `pinnedBatchCheckWithM`,
`pinnedBatchCheckM`, `pinnedBatchCheckWeakM`, `fixedCheckWithM`, `fixedCheckM`, and
`fixedCheckWeakM`), under an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`
(`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`).

Note on `FixedCheckM` support for multi-arity: `Ix.Cert.Aggr.FixedCheckM` already dispatches on
`P.multiArity` inside `checkAfterChallengesPinnedM` → `shardOkPinnedWithM` →
`verifyBatchPinnedWithM` → `pinnedBatchCheck{With,,Weak}M` → `fixedCheck{With,,Weak}M`, and already
proves `computesByteVerifier_pinnedBatchCheckWithM`, `computesByteVerifier_pinnedBatchCheckM`,
`computesByteVerifier_pinnedBatchCheckWeakM`, `computesByteVerifier_fixedCheckWithM`, and
`computesByteVerifier_fixedCheckWeakM` for arbitrary `qlog` and `P.multiArity` (only its Section 6
`*_complete_of_logged` wrappers and Section 7 two-key recursion builders were specialized to
`qlog = fun _ => 0`). No parallel verifier is defined here.

## Contents

1. **Multi-arity ROS, commit-row alignment, and binary-arity monadic equivalence:**
   - `verifyFromTensorM_eq_verifyFromTensorMultiArityM`: when `params.maxLogArity = 1`, the binary
     and multi-arity `FixedCheckM` PCS computations are literally equal, allowing uniform coverage
     over `1 ≤ maxLogArity ≤ 3` whenever `P.fri = S.fri`.
   - `mirrorRosAgreeMultiG_of_outerShardFactsG` and
     `pcsCommitRowsAgreeMultiG_of_outerShardFactsG`: unconditionally discharge
     `Oracle.CallsLog.MirrorRosAgreeMultiG` and `CallsLogBridge.PcsCommitRowsAgreeMultiG` from
     `WireBridgeG.OuterHopWeak.OuterShardFactsG` and `shardCanonicalScheduleOk m p = true` via
     `WireBridgeG.OuterHopMulti.mirrorRosAgreeMultiG_of_pinnedWith`,
     `WireBridgeG.PcsMulti.pcsChallengesMultiG_agree`, and
     `Oracle.CallsLog.pcsCommitRowsAgreeMultiG_of_rosAgree`.
2. **Shard-level PCS/FRI query-log inclusion:**
   - `pcsFriVerifyGWithLog_covers_outerShardMultiM` (and arity-dispatching
     `pcsFriVerifyGWithLog_covers_outerShardM`): composes
     `pcsCommitRowsAgreeMultiG_of_outerShardFactsG` and
     `WireBridgeG.OuterHopWeak.inputLayoutOk_of_outerShardFactsG` with
     `CallsLogBridge.pcsFriVerifyGWithLog_covers_verifyFromTensorMultiArityM`.
   - `verifyShardWithFloorGWithLog_covers_outerShardMultiM` (and
     `verifyShardWithFloorGWithLog_covers_outerShardM`): lifts PCS coverage to
     `FixedCheckM.shardOkPinnedWithM` for arbitrary `qlog'`.
3. **Batch, root, and recursion-entry query-log inclusion:**
   - `verifyRootBytesWithFloorGWithLog_covers_pinnedBatchCheckQueries`: general-`qlog` wrapper over
     `CallsLogBridge.verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries`.
   - `verifyBatchBytesCoreGWithLog_covers_outerMultiM`,
     `verifyRootBytesGWithLog_covers_outerMultiM`,
     and `verifyMultiStarkProofPureGWithLog_covers_outerMultiM` (plus uniform `1 ≤ maxLogArity ≤ 3`
     `*_covers_outerM` twins and `_seg`, `_segBalanced`, `_tiling2`, `_tiling2Balanced` profile
     wrappers): cover `FixedCheckM.pinnedBatchCheckQueries qlog P k S G a` for arbitrary `qlog`
     without requiring a quotient-domain bound.
4. **Zero-fresh-query `FixedCheckM` completeness:**
   - General-`qlog` trace-completeness helpers `pinnedBatchCheckWithM_complete_of_trace`,
     `pinnedBatchCheckWithM_complete_of_verifyBytes_trace`, and
     `fixedCheckWithM_complete_of_batchCheck_outcome`, plus trace-subset logging adapters
     `callsLogged_outerCoreTrace_of_subset`, `callsLogged_outerRootTrace_of_subset`, and
     `callsLogged_outerRecursionEntryTrace_of_subset`.
   - Closed `pinnedBatchCheck{With,,Weak}M_complete_of_outer{Root,Core,RecursionEntry}_multiG` and
     `pinnedBatchCheckWithM_complete_of_outerRoot_{seg,segBalanced,tiling2,tiling2Balanced}_multiG`
     (uniform over `1 ≤ maxLogArity ≤ 3` on the general entry points, `P.multiArity = true` on the
     four profile specializations).
   - Post-setup `fixedCheck{With,,Weak}M_complete_of_outerRoot_multiG` (extending a setup prefix
     `Outcome (keygenRoot sys T) l₀ d l₀`, `l₀ <+: l`), plus superset-trace strong adapters
     `fixedCheckM_complete_of_outerCore_trace_subset` and
     `fixedCheckM_complete_of_outerRecursionEntry_trace_subset`.
5. **Inline `#print axioms` guards** confirming standard axioms only
   (`[propext, Classical.choice, Quot.sound]`).

## Scope boundary

This module closes the oracle-parametric `WireBridge` and query-log-completeness side for
multi-arity outer hops (through `FixedCheckM.pinnedBatchCheck{With,,Weak}M` and
`FixedCheckM.fixedCheck{With,,Weak}M`, which back `MidHopPinnedSpec` / `midHopNodeVerifier` in
`OuterRelEp1Claim`). Lifting the three Aiur source-to-`ObsFnG` refinements
(`IxCCAiur/Compression/Refine/Outer/StarkShrinkNarrowRefines.lean`,
`StarkShrinkNarrowCompressWrapRefines.lean`, and `StarkShrinkNarrowFixedHopRefines.lean`) to emit
the mirror trace and discharge `outerStays` / `midStays` / `finalStays` remains a standalone
follow-up.

All public declarations carry explicit binders (zero section `variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace Oracle.CallsLogMulti

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
  RecursionEntryPure WireBridge CallsLogBase CallsLogBridge
open WireBridgeG.OuterHopMulti (chalAgreeG_of_pcsMulti mirrorRosAgreeMultiG_of_pinnedWith)
open WireBridgeG.OuterHopWeak (OuterShardFactsG outerPrePcs_and_facts_of_rootG
  outerQuotientDomainOk_weak_of_rootG inputLayoutOk_of_outerShardFactsG
  verifyRootBytesG_of_core verifyBatchBytesCoreG_of_root
  verifyBytesPinnedOfWith_of_outerRoot_multiG verifyBytesPinnedWeakOf_of_outerRoot_multiG
  verifyBytesPinnedOf_of_outerRoot_multiG
  verifyBytesPinnedOfWith_seg_of_outerRoot_multiG
  verifyBytesPinnedOfWith_segBalanced_of_outerRoot_multiG
  verifyBytesPinnedOfWith_tiling2_of_outerRoot_multiG
  verifyBytesPinnedOfWith_tiling2Balanced_of_outerRoot_multiG
  verifyBytesPinnedOfWith_of_outerCore_multiG verifyBytesPinnedWeakOf_of_outerCore_multiG
  verifyBytesPinnedOf_of_outerCore_multiG
  verifyBytesPinnedOfWith_of_outerRecursionEntry_multiG
  verifyBytesPinnedWeakOf_of_outerRecursionEntry_multiG
  verifyBytesPinnedOf_of_outerRecursionEntry_multiG)
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Oracle.MerkleRO
  Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding
  Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.ByteLinkPinned
  Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.KeyBounds (tensorKeyOk)
open Ix.Cert.MultiStark.Pinned (proofMessagesBytes)
open Ix.Cert.Aggr.Recursion (CallsLogged)
open Ix.Cert.Aggr.FixedCheckM (runQueries commitChecksM commitChecksMultiM
  verifyWithTensorM verifyWithTensorMultiM transcriptTailTensorM
  transcriptTailTensorMultiM verifyFromTensorM verifyFromTensorMultiArityM
  shardOkPinnedWithM pinnedBatchCheckWithM pinnedBatchCheckM pinnedBatchCheckWeakM
  fixedCheckWithM fixedCheckM fixedCheckWeakM pinnedBatchCheckQueries
  computesByteVerifier_pinnedBatchCheckWithM outcome_of_runTrace_logged callsLogged_trans)

/-! ## Section 1: Binary-Arity Monadic Equivalence & Multi-Arity Commit-Row Alignment -/

private theorem mem_extractStepArities_le {mla : Nat} :
    ∀ (steps : CommitPhaseMultiStepList),
      (∀ st ∈ commitStepListToList steps, st.logArity ≤ mla) →
      ∀ la ∈ natListToList (extractStepArities steps), la ≤ mla
  | .nil, _, _, hla => by cases hla
  | .cons st rest, h, la, hla => by
    simp only [extractStepArities, natListToList, List.mem_cons] at hla
    rcases hla with rfl | hrest
    · exact h st List.mem_cons_self
    · exact mem_extractStepArities_le rest (fun s hs => h s (List.mem_cons_of_mem _ hs)) la hrest

private theorem commitChecksMultiM_replicate_one (sep : DomainSep) (q n R : Nat)
    (commits : Array Digest)
    (openings : Array (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest)))
    (indices : Array Nat) (rows : Array (List (GoldilocksExt3 × GoldilocksExt3)))
    (hlen : ∀ t, t < q → ∀ i, i < R → i < (rows.getD t []).length) :
    commitChecksMultiM sep q n (List.replicate R 1) commits openings indices
        (rows.map fun l => l.map fun p => #[p.1, p.2]) =
      commitChecksM sep q n R commits openings indices rows := by
  unfold commitChecksMultiM commitChecksM
  rw [List.length_replicate]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  have hcum : cumLogArity (List.replicate R 1) (i + 1) = i + 1 := by
    rw [cumLogArity_replicate_one]; omega
  have hrow : (Array.ofFn (n := q) fun t =>
        #[((rows.map fun l => l.map fun p => #[p.1, p.2]).getD t.val []).getD i #[]]) =
      Array.ofFn (n := q) fun t =>
        #[#[((rows.getD t.val []).getD i (0, 0)).1, ((rows.getD t.val []).getD i (0, 0)).2]] := by
    refine Array.ext (by simp) fun t ht _ => ?_
    have htq : t < q := by simpa using ht
    simp only [Array.getElem_ofFn]
    rw [getD_map_pairs rows t i (hlen t htq i hi)]
  cases commits[i]? with
  | none => rfl
  | some root =>
    cases openings[i]? with
    | none => rfl
    | some opening =>
      dsimp only
      rw [getD_replicate_one, hcum, hrow, Nat.pow_one 2, Nat.sub_add_eq n i 1]

private theorem verifyWithTensorMultiM_replicate_one (sep : DomainSep) (params : FriParams)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : PcsProof) (ch : TensorChallenges GoldilocksExt3) :
    verifyWithTensorMultiM sep params shape (List.replicate (numRounds params shape) 1)
        commitments points values proof ch =
      verifyWithTensorM sep params shape commitments points values proof ch := by
  unfold verifyWithTensorMultiM verifyWithTensorM
  dsimp only
  rw [levelArr_replicate_one, ofFn_checkQueryTensorMulti_replicate_one, all_map_ok,
    rows_map_pairs, commitChecksMultiM_replicate_one]
  exact lt_length_getD_rows _ fun t => length_checkQueryTensor_rows _ _ _ _ _ _ _ _ _

private theorem transcriptTailTensorMultiM_replicate_one (sep : DomainSep)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (shape : ClaimShape)
    (proof : PcsProof) :
    transcriptTailTensorMultiM sep s params shape (List.replicate (numRounds params shape) 1)
        proof =
      transcriptTailTensorM sep s params shape proof := by
  unfold transcriptTailTensorMultiM transcriptTailTensorM
  rw [finalMessageMulti_replicate_one (by decide : (fieldOfNat 1 : Goldilocks) = 1),
    List.length_replicate]

/-- When `params.maxLogArity = 1`, `FixedCheckM.verifyFromTensorM` and
`FixedCheckM.verifyFromTensorMultiArityM` are identical `OracleComp` computations (monadic lift of
`Cryptix.CertiFRI.Fri.verifyFromTensor_eq_multiArity`). -/
theorem verifyFromTensorM_eq_verifyFromTensorMultiArityM (sep : DomainSep)
    (s : Cryptix.CertiFRI.P3.ChallengerState) {params : FriParams} (hbin : params.maxLogArity = 1)
    (shape : ClaimShape) (commitments : Array Digest) (points values : Array GoldilocksExt3)
    (proof : PcsProof) :
    verifyFromTensorM sep s params shape commitments points values proof =
      verifyFromTensorMultiArityM sep s params shape commitments points values proof := by
  unfold verifyFromTensorMultiArityM verifyFromTensorM
  dsimp only
  by_cases hne : shape.flatten = []
  · simp only [shapeOk_eq_false_of_flatten_nil hne, shapeOkMultiArity_eq_false_of_flatten_nil hne,
      Bool.false_eq_true, ↓reduceIte]
  · rw [scheduleOfShape_binary hbin hne, shapeOkMultiArity_replicate_one hbin hne,
      transcriptTailTensorMultiM_replicate_one, funext fun ch =>
        verifyWithTensorMultiM_replicate_one sep params shape commitments points values proof ch]

private theorem outerShard_friEq {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hS : k.toPinnedSystem = some S) :
    S.fri.logBlowup = m.params.logBlowup ∧
      S.fri.logFinalPolyLen = m.params.logFinalPolyLen ∧
      S.fri.maxLogArity = m.params.maxLogArity ∧
      S.fri.numQueries = m.params.numQueries ∧
      S.fri.commitPowBits = m.params.commitPowBits ∧
      S.fri.queryPowBits = m.params.queryPowBits := by
  have hfri := toPinnedSystem_fri hS
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfri, hrel.1.1]; rfl
  · rw [hfri, hrel.1.2.2.1]; rfl
  · rw [hfri, hrel.1.2.2.2.1]; rfl
  · rw [hfri, hrel.1.2.2.2.2.1]; rfl
  · rw [hfri, hrel.1.2.2.2.2.2.1]; rfl
  · rw [hfri, hrel.1.2.2.2.2.2.2.1]; rfl

/-- **Unconditional multi-arity reduced-opening agreement for an outer-hop shard:** derives
`Oracle.CallsLog.MirrorRosAgreeMultiG` directly from `OuterShardFactsG` and
`shardCanonicalScheduleOk m p = true`. -/
theorem mirrorRosAgreeMultiG_of_outerShardFactsG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    Oracle.CallsLog.MirrorRosAgreeMultiG G (WireBridgeG.Struct.mirrorShardArgsG G m mb i p) S.fri
      (WireBridgeG.shardClaimsG G k S a i P')
      (scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')))
      P'.openingProof := by
  have hsa := WireBridgeG.CoreSpec.verifyShardG_core_sound G f.shardOk
  obtain ⟨hlb, hlfp, hmla, hnq, -, -⟩ := outerShard_friEq f.keyRel f.toPinned
  obtain ⟨-, hz, -⟩ := WireBridgeG.shardFiatShamirG_bridge G f.batchChalRel f.shardLt
    f.shardRel.2.2.1 f.shardRel.2.2.2.1 f.shardRel.2.2.2.2.1 f.shardBufSize hsa.fs_ok
  have hsd := shapeDegrees_of_claimsShapeOk f.shardRel f.claimsShape
  have har : natListToList (extractStepArities p.openingProof.commitPhaseOpenings) =
      scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')) :=
    (arities_eq_scheduleOfShape hc hlb hlfp hmla hsd).symm
  have hn : logMaxHeight S.fri.logBlowup (claimShape (WireBridgeG.shardClaimsG G k S a i P')) =
      (WireBridgeG.Struct.mirrorShardArgsG G m mb i p).logGmax := by
    rw [hlb, logMaxHeight_eq hsd]
    exact f.mirrorShape.logGmaxEq.symm
  obtain ⟨hsc, hsp, -⟩ := WireBridgeG.Struct.verifyShardG_select G f.shardOk
  have hpo := hsa.pinned_openings_ok
  rw [f.pinning] at hpo
  have hS1 := stage1ClaimsRel_of_pinnedWith f.keyRel f.keyCheck f.toPinned f.shardRel f.shapeOk
    hsc hsp (pins_rel f.batchRel.2 i) f.shardPins hpo
  have hFix := fixedClaimsRel_of_pinnedWith f.keyRel f.keyCheck f.toPinned f.ranked f.shardRel
    f.shapeOk f.fixedActive hsc hsp hsa.prep_presence_match (pins_rel f.batchRel.2 i) f.shardPins
    hpo (mainChallenges (challengerOf .v6Batch G) (WireBridgeG.shardStateG G k S a i) P').zeta
    (WireBridgeG.zOfG G (v6BatchInit k) S a).1
  have hros := mirrorRosAgreeMultiG_of_pinnedWith G f.pcsArgsAccepts f.pinning hlb hnq har hn hsd
    f.pcsLayout hz f.z0Rel f.shapeOk f.fixedOk f.shardPins (lrel_eq f.shardRel.2.2.2.2.2.1)
    f.shardRel.2.2.2.2.2.2.2.2.2.2 f.shardRel.2.2.2.2.2.2.2.1 f.friRel
    (by
      show Stage1ClaimsRel (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).stage1 S P' _
      rw [f.pinning]; exact hS1)
    (by
      show FixedClaimsRel _ _ _ _ _ (pinnedOpenings m.params.pinning _ _ _ _ _ _ _ _).prepOpt
      rw [f.pinning]; exact hFix)
  exact fun ch hag hw => hros ch (chalAgreeG_of_pcsMulti hag) hw

/-- **Unconditional multi-arity PCS commit-row alignment for an outer-hop shard:** discharges
`CallsLogBridge.PcsCommitRowsAgreeMultiG` at CertiFRI's multi-arity transcript challenges directly
from `OuterShardFactsG` (which carries `PcsArgs.AcceptsG`) and
`shardCanonicalScheduleOk m p = true`. -/
theorem pcsCommitRowsAgreeMultiG_of_outerShardFactsG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    let pa := WireBridgeG.Struct.mirrorShardArgsG G m mb i p
    let mc := mainChallenges (challengerOf .v6Batch G)
      ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) P'
    let claims := openingClaimsPinned S P' mc.zeta (WireBridgeG.zOfG G (v6BatchInit k) S a).1
      (a.pinned.getD i #[])
    let arities := scheduleOfShape S.fri (claimShape claims)
    PcsCommitRowsAgreeMultiG G pa S.fri claims arities P'.openingProof
      (transcriptTailTensorMulti (challengerOf .v6Batch G)
        (((claimValues claims).toList.map Observation.ext).foldl
          Cryptix.CertiFRI.P3.ChallengerState.observe3 mc.state)
        S.fri (claimShape claims) arities P'.openingProof) := by
  have hsa := WireBridgeG.CoreSpec.verifyShardG_core_sound G f.shardOk
  obtain ⟨hlb, hlfp, hmla, hnq, hcb, hqb⟩ := outerShard_friEq f.keyRel f.toPinned
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := WireBridgeG.shardFiatShamirG_bridge G f.batchChalRel f.shardLt
    f.shardRel.2.2.1 f.shardRel.2.2.2.1 f.shardRel.2.2.2.2.1 f.shardBufSize hsa.fs_ok
  have hsd := shapeDegrees_of_claimsShapeOk f.shardRel f.claimsShape
  have har : natListToList (extractStepArities p.openingProof.commitPhaseOpenings) =
      scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')) :=
    (arities_eq_scheduleOfShape hc hlb hlfp hmla hsd).symm
  have hn : logMaxHeight S.fri.logBlowup (claimShape (WireBridgeG.shardClaimsG G k S a i P')) =
      (WireBridgeG.Struct.mirrorShardArgsG G m mb i p).logGmax := by
    rw [hlb, logMaxHeight_eq hsd]
    exact f.mirrorShape.logGmaxEq.symm
  obtain ⟨-, hag⟩ := WireBridgeG.PcsMulti.pcsChallengesMultiG_agree G f.pcsArgsAccepts hrelZ
    f.friRel har hn hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le
    f.tensorCap f.pcsLayout f.witnessBytes (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
  have hw := WireBridgeG.PcsMulti.pcsChallengesMultiG_weightsAgree G
    (mainChallenges (challengerOf .v6Batch G) (WireBridgeG.shardStateG G k S a i) P').state S.fri
    (WireBridgeG.shardClaimsG G k S a i P')
    (scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P'))) P'.openingProof
  exact Oracle.CallsLog.pcsCommitRowsAgreeMultiG_of_rosAgree G f.pcsArgsAccepts f.friRel hn hnq har
    hag hw (mirrorRosAgreeMultiG_of_outerShardFactsG G f hc)

/-! ## Section 2: Multi-Arity PCS/FRI and Shard Query-Log Inclusion -/

/-- **Multi-arity PCS/FRI query-log inclusion for an outer-hop shard:** every oracle query made by
`FixedCheckM.verifyFromTensorMultiArityM .v6Batch` against `G` is contained in the trace of
`pcsFriVerifyGWithLog G` (`pcsTraceG G pa`). -/
theorem pcsFriVerifyGWithLog_covers_outerShardMultiM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    let pa := WireBridgeG.Struct.mirrorShardArgsG G m mb i p
    let mc := mainChallenges (challengerOf .v6Batch G)
      ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) P'
    let claims := openingClaimsPinned S P' mc.zeta (WireBridgeG.zOfG G (v6BatchInit k) S a).1
      (a.pinned.getD i #[])
    runQueries G (verifyFromTensorMultiArityM .v6Batch mc.state S.fri (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P'.openingProof) ⊆
      (pcsTraceG G pa).map Prod.fst := by
  have hsa := WireBridgeG.CoreSpec.verifyShardG_core_sound G f.shardOk
  obtain ⟨hlb, hlfp, hmla, hnq, hcb, hqb⟩ := outerShard_friEq f.keyRel f.toPinned
  obtain ⟨-, -, ⟨o, hrelZ⟩⟩ := WireBridgeG.shardFiatShamirG_bridge G f.batchChalRel f.shardLt
    f.shardRel.2.2.1 f.shardRel.2.2.2.1 f.shardRel.2.2.2.2.1 f.shardBufSize hsa.fs_ok
  have hsd := shapeDegrees_of_claimsShapeOk f.shardRel f.claimsShape
  have har : natListToList (extractStepArities p.openingProof.commitPhaseOpenings) =
      scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')) :=
    (arities_eq_scheduleOfShape hc hlb hlfp hmla hsd).symm
  have harB : ∀ la ∈ scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')),
      la < 2 ^ 32 := by
    intro la hla
    rw [← har] at hla
    have hle := mem_extractStepArities_le p.openingProof.commitPhaseOpenings
      (fun st hst => (f.mirrorShape.stepsArity st hst).2.1) la hla
    have hma3 := hsa.maxLogArity_bounds.2
    omega
  have hn : logMaxHeight S.fri.logBlowup (claimShape (WireBridgeG.shardClaimsG G k S a i P')) =
      (WireBridgeG.Struct.mirrorShardArgsG G m mb i p).logGmax := by
    rw [hlb, logMaxHeight_eq hsd]
    exact f.mirrorShape.logGmaxEq.symm
  have hlay := f.pcsLayout
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay
  have htc := f.tensorCap
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc
  have hkc : CompressWrapPure.tensorNumChallenges
        (WireBridgeG.Struct.mirrorShardArgsG G m mb i p).maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape (WireBridgeG.shardClaimsG G k S a i P'))) := by
    rw [hW]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le
      (le_trans (Nat.le_add_right _ _) (of_decide_eq_true htc.2)))
  have hko : CompressWrapPure.tensorNumChallenges
        (WireBridgeG.Struct.mirrorShardArgsG G m mb i p).maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight S.fri.logBlowup
        (claimShape (WireBridgeG.shardClaimsG G k S a i P'))) := by
    rw [hO]
    exact tensorNumChallenges_eq (le_of_tensorNumChallenges_le
      (le_trans (Nat.le_add_left _ _) (of_decide_eq_true htc.2)))
  obtain ⟨hvw, hvq⟩ := witnessBytesOk_spec f.witnessBytes
  have hsz := (WireBridgeG.PcsMulti.pcsBufferOkMulti_eq_true_iff_G G
    (mainChallenges (challengerOf .v6Batch G) (WireBridgeG.shardStateG G k S a i) P').state
    (WireBridgeG.shardClaimsG G k S a i P')
    (scheduleOfShape S.fri (claimShape (WireBridgeG.shardClaimsG G k S a i P')))
    P'.openingProof).mp (pcsBufferOkMulti_of_scheduleOfShape f.pcsBuffer)
  exact pcsFriVerifyGWithLog_covers_verifyFromTensorMultiArityM G f.pcsArgsAccepts hrelZ f.friRel
    hobs hvne hkc hko har harB hn hcb hqb hnq hsa.securityFloor.commitPow_le
    hsa.securityFloor.queryPow_le hvw hvq hsz (inputLayoutOk_of_outerShardFactsG G f) f.openedBytes
    (pcsCommitRowsAgreeMultiG_of_outerShardFactsG G f hc)

/-- Uniform arity-dispatching PCS/FRI query-log inclusion for an outer-hop shard, covering both
`ma = true` and `ma = false` (when `k.params.maxLogArity = 1`). -/
theorem pcsFriVerifyGWithLog_covers_outerShardM (G : ByteOracleFn) (ma : Bool)
    {qlog : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true)
    (hma : ma = true ∨ k.params.maxLogArity = 1) :
    let pa := WireBridgeG.Struct.mirrorShardArgsG G m mb i p
    let mc := mainChallenges (challengerOf .v6Batch G)
      ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) P'
    let claims := openingClaimsPinned S P' mc.zeta (WireBridgeG.zOfG G (v6BatchInit k) S a).1
      (a.pinned.getD i #[])
    runQueries G (if ma then
        verifyFromTensorMultiArityM .v6Batch mc.state S.fri (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P'.openingProof
      else
        verifyFromTensorM .v6Batch mc.state S.fri (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P'.openingProof) ⊆
      (pcsTraceG G pa).map Prod.fst := by
  dsimp only
  cases ma with
  | true =>
    exact pcsFriVerifyGWithLog_covers_outerShardMultiM G f hc
  | false =>
    have hk1 : k.params.maxLogArity = 1 := hma.resolve_left (by decide)
    have hs1 : S.fri.maxLogArity = 1 := by
      rw [toPinnedSystem_fri f.toPinned]; exact hk1
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [verifyFromTensorM_eq_verifyFromTensorMultiArityM .v6Batch _ hs1]
    exact pcsFriVerifyGWithLog_covers_outerShardMultiM G f hc

/-- **Shard-level multi-arity query-log inclusion:** `verifyShardWithFloorGWithLog G 1` covers every
oracle query of `FixedCheckM.shardOkPinnedWithM qlog' .v6Batch true` for an arbitrary `qlog'`. -/
theorem verifyShardWithFloorGWithLog_covers_outerShardMultiM (G : ByteOracleFn)
    {qlog qlog' : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    {H : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {beta gamma : GoldilocksExt3}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true) :
    runQueries G (shardOkPinnedWithM qlog' .v6Batch true S
        (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2 beta gamma
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 i H (a.pinned.getD i #[]) P') ⊆
      (verifyShardWithFloorGWithLog G 1 m h i p
        (batchChallengesG G m mb.headers mb.messages mb.pinned).input
        (batchChallengesG G m mb.headers mb.messages mb.pinned).lch
        (batchChallengesG G m mb.headers mb.messages mb.pinned).fch
        (batchChallengesG G m mb.headers mb.messages mb.pinned).z0
        (nextPins (restPinsN mb.pinned i))).2.map Prod.fst :=
  verifyShardWithFloorGWithLog_covers_shardOkPinnedWithM (qlog := qlog') G true f.shardOk
    f.shardRel f.batchChalRel f.shardLt f.shardBufSize
    fun _ _ => pcsFriVerifyGWithLog_covers_outerShardMultiM G f hc

/-- Uniform arity-dispatching shard-level query-log inclusion covering both `ma = true` and
`ma = false` (when `k.params.maxLogArity = 1`). -/
theorem verifyShardWithFloorGWithLog_covers_outerShardM (G : ByteOracleFn) (ma : Bool)
    {qlog qlog' : Circuit Goldilocks → Nat}
    {k : Key} {m : SysKey} {S : System Goldilocks Digest}
    {mb : StarkWire.BatchProof} {a : PinnedBatch}
    {i : Nat} {h : StarkWire.ShardHeader} {p : StarkWire.ShardProof} {P' : Wire.ShardProof}
    {H : Cryptix.CertiFRI.Stark.ShardHeader Goldilocks Digest} {beta gamma : GoldilocksExt3}
    (f : OuterShardFactsG G qlog k m S mb a i h p P')
    (hc : shardCanonicalScheduleOk m p = true)
    (hma : ma = true ∨ k.params.maxLogArity = 1) :
    runQueries G (shardOkPinnedWithM qlog' .v6Batch ma S
        (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2 beta gamma
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 i H (a.pinned.getD i #[]) P') ⊆
      (verifyShardWithFloorGWithLog G 1 m h i p
        (batchChallengesG G m mb.headers mb.messages mb.pinned).input
        (batchChallengesG G m mb.headers mb.messages mb.pinned).lch
        (batchChallengesG G m mb.headers mb.messages mb.pinned).fch
        (batchChallengesG G m mb.headers mb.messages mb.pinned).z0
        (nextPins (restPinsN mb.pinned i))).2.map Prod.fst :=
  verifyShardWithFloorGWithLog_covers_shardOkPinnedWithM (qlog := qlog') G ma f.shardOk
    f.shardRel f.batchChalRel f.shardLt f.shardBufSize
    fun _ _ => pcsFriVerifyGWithLog_covers_outerShardM G ma f hc hma

/-! ## Section 3: Batch, Root, and Recursion-Entry Query-Log Inclusion -/

private theorem verifyRootBytesWithFloorGWithLog_snd_eq (G : ByteOracleFn) {ef : Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteList}
    (hacc : verifyRootBytesWithFloorG G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb = 1) :
    (verifyRootBytesWithFloorGWithLog G ef r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      kb cb pb).2 = (verifyBatchBytesCoreGWithLog G ef kb cb pb).2 := by
  unfold verifyRootBytesWithFloorG at hacc
  unfold verifyRootBytesWithFloorGWithLog verifyBatchBytesCoreGWithLog
  dsimp only at hacc ⊢
  by_cases h1 : (r0 != 0 || r1 != 0 || r2 != 0 || r3 != 0 ||
      r4 != 0 || r5 != 0 || r6 != 0 || r7 != 0) = true
  · simp [h1] at hacc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  by_cases h2 : ((computeStatementDigest kb cb).w0 != s0 ||
      (computeStatementDigest kb cb).w1 != s1 ||
      (computeStatementDigest kb cb).w2 != s2 ||
      (computeStatementDigest kb cb).w3 != s3 ||
      (computeStatementDigest kb cb).w4 != s4 ||
      (computeStatementDigest kb cb).w5 != s5 ||
      (computeStatementDigest kb cb).w6 != s6 ||
      (computeStatementDigest kb cb).w7 != s7) = true
  · simp [h2] at hacc
  simp only [h2, Bool.false_eq_true, ↓reduceIte]

private theorem verifyMultiStarkProofPureGWithLog_snd_eq (G : ByteOracleFn)
    {sd cd : Digest32Words} {kb cb pb : ByteList}
    (hacc : verifyMultiStarkProofPureG G sd cd kb cb pb = 1) :
    (verifyMultiStarkProofPureGWithLog G sd cd kb cb pb).2 =
      (verifyBatchBytesCoreGWithLog G 1 kb cb pb).2 := by
  unfold verifyMultiStarkProofPureG verifyMultiStarkProofWithFloorG at hacc
  unfold verifyMultiStarkProofPureGWithLog verifyMultiStarkProofWithFloorGWithLog
  by_cases h1 : (digestWordsEqNat (packDigest (blake3HashBytes kb)) sd == 0) = true
  · simp only [h1, ↓reduceIte] at hacc; cases hacc
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hacc ⊢
  by_cases h2 : (digestWordsEqNat (packDigest (blake3HashBytes cb)) cd == 0) = true
  · simp only [h2, ↓reduceIte] at hacc; cases hacc
  simp only [h2, Bool.false_eq_true, ↓reduceIte]

private theorem maxLogArity_pos_of_coreG (G : ByteOracleFn) {kb cb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1) :
    1 ≤ k.params.maxLogArity := by
  have hroot := verifyRootBytesG_of_core G hacc
  obtain ⟨hrel, -, -, -⟩ := WireBridgeG.Struct.verifyRootBytesWithFloorG_decoders G hroot hk
  obtain ⟨-, -, hvb, -⟩ := WireBridgeG.verifyRootBytesWithFloorG_assertClaims G hroot
  have h1 := (WireBridgeG.OuterHopMulti.verifyBatchG_floorParams G hvb).2.1
  rwa [hrel.1.2.2.2.1] at h1

private theorem verifyBatchBytesCoreGWithLog_covers_outerCore (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = true ∨ k.params.maxLogArity = 1) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst := by
  have hroot := verifyRootBytesG_of_core G hacc
  have hpin := stage1Pinning_of_toPinnedSystem hS
  obtain ⟨hrel, -, hpbDec, -⟩ := WireBridgeG.Struct.verifyRootBytesWithFloorG_decoders G hroot hk
  have hp1 := mirror_pinning_of_toPinnedSystem hrel hS
  have hcanB := WireBridgeG.Struct.verifyRootBytesWithFloorG_canonical G hroot
  rw [hp1] at hcanB
  obtain ⟨a', ha', hrelB⟩ := hpbDec hpin hcanB
  cases ha.symm.trans ha'
  obtain ⟨hob, hfacts⟩ := outerPrePcs_and_facts_of_rootG G (qlog := fun _ => 0) hroot hk hS
    hadm hmw htb hkb hpb ha (fun _ _ => outerQuotientDomainOk_weak_of_rootG G hroot hk hS ha)
  refine verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries G hk hS hpin ha hacc
    hob.firstSize hob.pinnedSize ?_ ?_
  · intro i Q hQ
    obtain ⟨p, hp, -⟩ := LRel.getElem?_some_right hrelB.1.2.2
      (show a.batch.proofs.toList[i]? = some Q by rw [Array.getElem?_toList]; exact hQ)
    exact (hob.shards i p Q hp hQ).bufSize
  · intro i p Q hp hQ
    dsimp only
    intro _ _
    obtain ⟨_, f⟩ := hfacts i p Q hp hQ
    exact pcsFriVerifyGWithLog_covers_outerShardM G P.multiArity f
      (shardCanonicalScheduleOk_of_batch hcan hp) hma

/-- **General-`qlog` root-verifier query coverage:** lifts
`CallsLogBridge.verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries` to
`verifyRootBytesWithFloorGWithLog G 1` (hence `verifyRootBytesGWithLog G`) for arbitrary `qlog`. -/
theorem verifyRootBytesWithFloorGWithLog_covers_pinnedBatchCheckQueries
    {qlog : Circuit Goldilocks → Nat} (G : ByteOracleFn)
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hpin : k.params.stage1Pinning = true) (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesWithFloorG G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hfirst : ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64)
    (hpinned : ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64)
    (hshBuf : ∀ (i : Nat) (Q : Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64)
    (hpcs : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      WireBridgeG.Struct.PcsArgs.AcceptsG G pa →
      (∃ o, ChallengerRel { input := pa.postZetaInput, output := o } ch.state) →
      runQueries G (if P.multiArity then
          verifyFromTensorMultiArityM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof
        else
          verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
            (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyRootBytesWithFloorGWithLog G 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  rw [verifyRootBytesWithFloorGWithLog_snd_eq G hacc]
  exact verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries G hk hS hpin ha
    (verifyBatchBytesCoreG_of_root G hacc) hfirst hpinned hshBuf hpcs

/-- **Uniform core byte-level outer-hop query coverage** (`1 ≤ maxLogArity ≤ 3`, matching
`P.multiArity = decide (1 < k.params.maxLogArity)`): covers `pinnedBatchCheckQueries qlog` for any
`qlog` (including `Stark.quotientLog` and `fun _ => 0`) with no quotient-domain hypothesis. -/
theorem verifyBatchBytesCoreGWithLog_covers_outerM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = decide (1 < k.params.maxLogArity)) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst := by
  have h1 := maxLogArity_pos_of_coreG G hk hacc
  refine verifyBatchBytesCoreGWithLog_covers_outerCore G hk hS hadm hmw htb hkb hpb ha hacc hcan ?_
  by_cases hgt : 1 < k.params.maxLogArity
  · exact Or.inl (by simp [hma, hgt])
  · exact Or.inr (by omega)

/-- **Multi-arity core byte-level outer-hop query coverage** (`P.multiArity = true`, arbitrary
`qlog`). -/
theorem verifyBatchBytesCoreGWithLog_covers_outerMultiM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = true) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst :=
  verifyBatchBytesCoreGWithLog_covers_outerCore G hk hS hadm hmw htb hkb hpb ha hacc hcan
    (Or.inl hma)

/-- **Uniform root-verifier outer-hop query coverage** (`1 ≤ maxLogArity ≤ 3`, arbitrary `qlog`). -/
theorem verifyRootBytesGWithLog_covers_outerM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = decide (1 < k.params.maxLogArity)) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  rw [verifyRootBytesGWithLog, verifyRootBytesWithFloorGWithLog_snd_eq G hacc]
  exact verifyBatchBytesCoreGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha
    (verifyBatchBytesCoreG_of_root G hacc) hcan hma

/-- **Multi-arity root-verifier outer-hop query coverage** (`P.multiArity = true`, arbitrary
`qlog`). -/
theorem verifyRootBytesGWithLog_covers_outerMultiM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = true) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  rw [verifyRootBytesGWithLog, verifyRootBytesWithFloorGWithLog_snd_eq G hacc]
  exact verifyBatchBytesCoreGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha
    (verifyBatchBytesCoreG_of_root G hacc) hcan hma

/-- **Uniform recursion-entry outer-hop query coverage** (`verifyMultiStarkProofPureGWithLog`,
`1 ≤ maxLogArity ≤ 3`, arbitrary `qlog`). -/
theorem verifyMultiStarkProofPureGWithLog_covers_outerM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {sd cd : Digest32Words}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = decide (1 < k.params.maxLogArity)) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyMultiStarkProofPureGWithLog G sd cd
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  rw [verifyMultiStarkProofPureGWithLog_snd_eq G hacc]
  exact verifyBatchBytesCoreGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha
    ((WireBridgeG.EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc).2.2 hcan hma

/-- **Multi-arity recursion-entry outer-hop query coverage** (`verifyMultiStarkProofPureGWithLog`,
`P.multiArity = true`, arbitrary `qlog`). -/
theorem verifyMultiStarkProofPureGWithLog_covers_outerMultiM (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {sd cd : Digest32Words}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyMultiStarkProofPureG G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hma : P.multiArity = true) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyMultiStarkProofPureGWithLog G sd cd
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  rw [verifyMultiStarkProofPureGWithLog_snd_eq G hacc]
  exact verifyBatchBytesCoreGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha
    ((WireBridgeG.EntryBuffers.verifyMultiStarkProofWithFloorG_eq_one_iff G).mp hacc).2.2 hcan hma

/-- Root-verifier query coverage specialized to `outerSegProfile k S` (`Preset.ultraZk`). -/
theorem verifyRootBytesGWithLog_covers_outerMultiM_seg (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    pinnedBatchCheckQueries qlog (outerSegProfile k S) k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  verifyRootBytesGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha hacc hcan
    (outerSegProfile_multiArity k S)

/-- Root-verifier query coverage specialized to `outerSegProfileBalanced k S`
(`Preset.balanced`). -/
theorem verifyRootBytesGWithLog_covers_outerMultiM_segBalanced (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    pinnedBatchCheckQueries qlog (outerSegProfileBalanced k S) k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  verifyRootBytesGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha hacc hcan
    (outerSegProfileBalanced_multiArity k S)

/-- Root-verifier query coverage specialized to `outerTiling2Profile k S` (`Preset.ultraZk`). -/
theorem verifyRootBytesGWithLog_covers_outerMultiM_tiling2 (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    pinnedBatchCheckQueries qlog (outerTiling2Profile k S) k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  verifyRootBytesGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha hacc hcan
    (outerTiling2Profile_multiArity k S)

/-- Root-verifier query coverage specialized to `outerTiling2ProfileBalanced k S`
(`Preset.balanced`). -/
theorem verifyRootBytesGWithLog_covers_outerMultiM_tiling2Balanced (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {k : Key} {S : System Goldilocks Digest} {a : PinnedBatch} {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (ha : decodeBatchPinned pb = some a)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true) :
    pinnedBatchCheckQueries qlog (outerTiling2ProfileBalanced k S) k S G a ⊆
      (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  verifyRootBytesGWithLog_covers_outerMultiM G hk hS hadm hmw htb hkb hpb ha hacc hcan
    (outerTiling2ProfileBalanced_multiArity k S)

/-! ## Section 4: Zero-Fresh-Query `FixedCheckM` Completeness -/

/-- General-`qlog` counterpart of `CallsLogBase.pinnedBatchCheckWeakM_complete_of_trace` (covers
`pinnedBatchCheckWithM`, strong `pinnedBatchCheckM`, and weak `pinnedBatchCheckWeakM` for any
`P.multiArity`). -/
theorem pinnedBatchCheckWithM_complete_of_trace {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {G : ByteOracleFn}
    {tr : OracleTrace} {l : Log ByteAns} {a : PinnedBatch}
    (hc : TraceConsistent G tr) (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hcov : pinnedBatchCheckQueries qlog P k S G a ⊆ tr.map Prod.fst)
    (hacc : P.pinnedBatchCheckOfWith qlog k S G a = true) :
    Outcome (pinnedBatchCheckWithM qlog P k S a) l true l := by
  have hrun := (computesByteVerifier_pinnedBatchCheckWithM qlog P k S).run_eq a G
  have htr := callsLogged_runTrace_of_trace_covers hc (subset_map_fst_iff.mp hcov)
  have hout := outcome_of_runTrace_logged (callsLogged_trans htr hlogged)
  rwa [hrun, hacc] at hout

private theorem pinnedBatch_of_verifyBytesPinnedOfWith {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {G : ByteOracleFn} {k : Key} {S : System Goldilocks Digest}
    {kb cb mb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hacc : P.verifyBytesPinnedOfWith qlog G kb cb mb pb = true) :
    decodeBatchPinned pb = some (pinnedBatchOf pb) ∧
      P.pinnedBatchCheckOfWith qlog k S G (pinnedBatchOf pb) = true := by
  obtain ⟨-, -, k', S', -, -, a, hk', hS', -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := qlog) hacc
  cases Option.some.inj (hk'.symm.trans hk)
  cases Option.some.inj (hS'.symm.trans hS)
  have hpb : pinnedBatchOf pb = a := by simp [pinnedBatchOf, hb]
  rw [hpb]
  exact ⟨hb, hchk⟩

/-- Lift `Profile.verifyBytesPinnedOfWith` plus a covering logged trace directly to
`Outcome (pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)) l true l`. -/
theorem pinnedBatchCheckWithM_complete_of_verifyBytes_trace {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : System Goldilocks Digest} {G : ByteOracleFn}
    {tr : OracleTrace} {l : Log ByteAns} {kb cb mb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hc : TraceConsistent G tr) (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hcov : decodeBatchPinned pb = some (pinnedBatchOf pb) →
      pinnedBatchCheckQueries qlog P k S G (pinnedBatchOf pb) ⊆ tr.map Prod.fst)
    (hacc : P.verifyBytesPinnedOfWith qlog G kb cb mb pb = true) :
    Outcome (pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)) l true l := by
  obtain ⟨ha, hchk⟩ := pinnedBatch_of_verifyBytesPinnedOfWith hk hS hacc
  exact pinnedBatchCheckWithM_complete_of_trace hc hlogged (hcov ha) hchk

/-- General-`qlog` counterpart of `CallsLogBase.fixedCheckWeakM_complete_of_trace`: extends a setup
prefix `Outcome (keygenRoot sys T) l₀ d l₀` (`l₀ <+: l`) with a logged batch-check outcome for
`pinnedBatchCheckWithM qlog` (covers `fixedCheckWithM`, strong `fixedCheckM`, and
`fixedCheckWeakM`). -/
theorem fixedCheckWithM_complete_of_batchCheck_outcome {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {d : Digest} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l) (hd : att.1 = d)
    (hbatch : Outcome (pinnedBatchCheckWithM qlog P (keyWith k₀ d) (sys.withFixedCommit d) att.2)
      l true l) :
    Outcome (fixedCheckWithM qlog P k₀ sys T att) l true l := by
  rcases att with ⟨d', pb⟩
  simp only at hd hbatch
  subst hd
  unfold fixedCheckWithM
  refine outcome_bind.mpr ⟨d', l, hsetup.replay hpre, ?_⟩
  simpa only [↓reduceIte] using hbatch

/-- Transfer `CallsLogged` from a superset trace `tr` (under oracle agreement `hG`) to the exact
trace of `verifyBatchBytesCoreGWithLog G 1`. -/
theorem callsLogged_outerCoreTrace_of_subset (G : ByteOracleFn)
    {tr : OracleTrace} {l : Log ByteAns} {kb cb pb : ByteArray}
    (hsub : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    CallsLogged (oracleTraceToLog (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l :=
  Oracle.CallsLog.callsLogged_oracleTraceToLog_of_subset_of_agrees
    ((verifyBatchBytesCoreGWithLog_tracks 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hG hsub hlogged

/-- Transfer `CallsLogged` from a superset trace `tr` (under oracle agreement `hG`) to the exact
trace of `verifyRootBytesGWithLog G`. -/
theorem callsLogged_outerRootTrace_of_subset (G : ByteOracleFn)
    {tr : OracleTrace} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray}
    (hsub : ∀ e ∈ (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l :=
  Oracle.CallsLog.callsLogged_oracleTraceToLog_of_subset_of_agrees
    ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hG hsub hlogged

/-- Transfer `CallsLogged` from a superset trace `tr` (under oracle agreement `hG`) to the exact
trace of `verifyMultiStarkProofPureGWithLog G`. -/
theorem callsLogged_outerRecursionEntryTrace_of_subset (G : ByteOracleFn)
    {tr : OracleTrace} {l : Log ByteAns} {sd cd : Digest32Words} {kb cb pb : ByteArray}
    (hsub : ∀ e ∈ (verifyMultiStarkProofPureGWithLog G sd cd (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    CallsLogged (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l :=
  Oracle.CallsLog.callsLogged_oracleTraceToLog_of_subset_of_agrees
    ((verifyMultiStarkProofPureGWithLog_tracksV6 sd cd (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hG hsub hlogged

private theorem multiArity_of_pinnedGateOk {P : Profile} {k : Key} {S : System Goldilocks Digest}
    (hS : k.toPinnedSystem = some S) (hgate : KeyChecks.pinnedGateOk P S = true) :
    P.multiArity = decide (1 < k.params.maxLogArity) := by
  simp only [KeyChecks.pinnedGateOk, Bool.and_eq_true, decide_eq_true_eq] at hgate
  exact profile_multiArity_eq_of_fri hS hgate.2.symm

/-! ### `pinnedBatchCheck{With,,Weak}M` completeness from `verifyRootBytesG` -/

/-- **General-`qlog` completeness of `FixedCheckM.pinnedBatchCheckWithM` from `verifyRootBytesG`**
(uniform over `1 ≤ maxLogArity ≤ 3`): given `verifyRootBytesG G ... = 1`,
`rootCanonicalScheduleOk kb pb = true`, and `CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog
G ...).2) l`, `pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)` succeeds from `l` without fresh
queries. -/
theorem pinnedBatchCheckWithM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
    ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyRootBytesGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc hcan
      (multiArity_of_pinnedGateOk hS hgate))
    (verifyBytesPinnedOfWith_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
      hBrows hBlookup hpreCov hqdom hcan)

/-- **Strong completeness of `FixedCheckM.pinnedBatchCheckM` from `verifyRootBytesG`**
(`qlog = Stark.quotientLog`, uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem pinnedBatchCheckM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckM P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := Stark.quotientLog) hk hS
    ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyRootBytesGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc hcan
      (multiArity_of_pinnedGateOk hS hgate))
    (by
      rw [← Profile.verifyBytesPinnedOf_eq_with]
      exact verifyBytesPinnedOf_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
        hBrows hBlookup hpreCov hqdom hcan)

/-- **Weak completeness of `FixedCheckM.pinnedBatchCheckWeakM` from `verifyRootBytesG`**
(`qlog = fun _ => 0`, zero quotient-domain hypothesis, uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem pinnedBatchCheckWeakM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWeakM P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := fun _ => 0) hk hS
    ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyRootBytesGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc hcan
      (multiArity_of_pinnedGateOk hS hgate))
    (verifyBytesPinnedWeakOf_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
      hBrows hBlookup hpreCov hcan)

/-! ### `pinnedBatchCheck{With,,Weak}M` completeness (core & recursion entry) -/

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` from `verifyBatchBytesCoreG G 1`
(uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem pinnedBatchCheckWithM_complete_of_outerCore_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyBatchBytesCoreGWithLog G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
    ((verifyBatchBytesCoreGWithLog_tracks 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyBatchBytesCoreGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc
      hcan (multiArity_of_pinnedGateOk hS hgate))
    (verifyBytesPinnedOfWith_of_outerCore_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
      hBrows hBlookup hpreCov hqdom hcan)

/-- Strong completeness of `pinnedBatchCheckM` from `verifyBatchBytesCoreG G 1`. -/
theorem pinnedBatchCheckM_complete_of_outerCore_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyBatchBytesCoreGWithLog G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckM P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := Stark.quotientLog) hk hS
    ((verifyBatchBytesCoreGWithLog_tracks 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyBatchBytesCoreGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc
      hcan (multiArity_of_pinnedGateOk hS hgate))
    (by
      rw [← Profile.verifyBytesPinnedOf_eq_with]
      exact verifyBytesPinnedOf_of_outerCore_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
        hBrows hBlookup hpreCov hqdom hcan)

/-- Weak completeness of `pinnedBatchCheckWeakM` from `verifyBatchBytesCoreG G 1`. -/
theorem pinnedBatchCheckWeakM_complete_of_outerCore_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {kb cb pb : ByteArray} {k : Key} {P : Profile}
    {S : System Goldilocks Digest}
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyBatchBytesCoreGWithLog G 1
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWeakM P k S (pinnedBatchOf pb)) l true l :=
  pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := fun _ => 0) hk hS
    ((verifyBatchBytesCoreGWithLog_tracks 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
    hlogged
    (fun ha => verifyBatchBytesCoreGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha hacc
      hcan (multiArity_of_pinnedGateOk hS hgate))
    (verifyBytesPinnedWeakOf_of_outerCore_multiG G hacc hk hS hgate hstmt hadm hmw htb hkb hpb
      hBrows hBlookup hpreCov hcan)

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` from `verifyMultiStarkProofPureG`,
also returning the concrete packed BLAKE3 digest equalities for `kb` and `cb`. -/
theorem pinnedBatchCheckWithM_complete_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns} {sd cd : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog P k S (pinnedBatchOf pb)) l true l ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hvb, hsd, hcd⟩ := verifyBytesPinnedOfWith_of_outerRecursionEntry_multiG G hacc hk hS
    hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup hpreCov hqdom hcan
  exact ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
      ((verifyMultiStarkProofPureGWithLog_tracksV6 sd cd (ofBytes kb.data.toList)
        (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha => verifyMultiStarkProofPureGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha
        hacc hcan (multiArity_of_pinnedGateOk hS hgate))
      hvb,
    hsd, hcd⟩

/-- Strong completeness of `pinnedBatchCheckM` from `verifyMultiStarkProofPureG`. -/
theorem pinnedBatchCheckM_complete_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {sd cd : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 + Nat.log2 (S.circuits.getD ci default).quotientDegree ≤
          32 - k.params.logBlowup)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckM P k S (pinnedBatchOf pb)) l true l ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hvb, hsd, hcd⟩ := verifyBytesPinnedOf_of_outerRecursionEntry_multiG G hacc hk hS
    hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup hpreCov hqdom hcan
  exact ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := Stark.quotientLog) hk hS
      ((verifyMultiStarkProofPureGWithLog_tracksV6 sd cd (ofBytes kb.data.toList)
        (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha => verifyMultiStarkProofPureGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha
        hacc hcan (multiArity_of_pinnedGateOk hS hgate))
      (by rwa [← Profile.verifyBytesPinnedOf_eq_with]),
    hsd, hcd⟩

/-- Weak completeness of `pinnedBatchCheckWeakM` from `verifyMultiStarkProofPureG`. -/
theorem pinnedBatchCheckWeakM_complete_of_outerRecursionEntry_multiG (G : ByteOracleFn)
    {l : Log ByteAns} {sd cd : Digest32Words}
    {kb cb pb : ByteArray} {k : Key} {P : Profile} {S : System Goldilocks Digest}
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hgate : KeyChecks.pinnedGateOk P S = true) (hstmt : P.statementChecks = false)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset k.params.logBlowup k.params.numQueries ≤ P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget S (Pinned.aiurSizeBounds k) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyMultiStarkProofPureGWithLog G sd cd
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWeakM P k S (pinnedBatchOf pb)) l true l ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hvb, hsd, hcd⟩ := verifyBytesPinnedWeakOf_of_outerRecursionEntry_multiG G hacc hk hS
    hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup hpreCov hcan
  exact ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace (qlog := fun _ => 0) hk hS
      ((verifyMultiStarkProofPureGWithLog_tracksV6 sd cd (ofBytes kb.data.toList)
        (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha => verifyMultiStarkProofPureGWithLog_covers_outerM G hk hS hadm hmw htb hkb hpb ha
        hacc hcan (multiArity_of_pinnedGateOk hS hgate))
      hvb,
    hsd, hcd⟩

/-! ### Profile-specialized `pinnedBatchCheckWithM` completeness (`seg` / `tiling2`) -/

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` for `outerSegProfile k S`
(`Preset.ultraZk`, `L = 10`), also exporting `batchPolicyOk`. -/
theorem pinnedBatchCheckWithM_complete_of_outerRoot_seg_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog (outerSegProfile k S) k S (pinnedBatchOf pb)) l true l ∧
      Pinned.batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  obtain ⟨hvb, hpol, -⟩ := verifyBytesPinnedOfWith_seg_of_outerRoot_multiG G hacc hk hS hfriS
    hadm hmw htb hkb hpb hnomem hunsegOk hwt hone hqdom hcan
  exact ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
      ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha => verifyRootBytesGWithLog_covers_outerMultiM_seg G hk hS hadm hmw htb hkb hpb ha
        hacc hcan)
      hvb,
    hpol⟩

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` for `outerSegProfileBalanced k S`
(`Preset.balanced`, `L = 8`), also exporting `batchPolicyOk`. -/
theorem pinnedBatchCheckWithM_complete_of_outerRoot_segBalanced_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hnomem : Pinned.keyHasForbiddenMemseg k = false)
    (hunsegOk : keyUnsegmentedRomMirrorOk k = true)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog (outerSegProfileBalanced k S) k S (pinnedBatchOf pb))
        l true l ∧
      Pinned.batchPolicyOk k (proofMessagesBytes pb) pb = true := by
  obtain ⟨hvb, hpol, -⟩ := verifyBytesPinnedOfWith_segBalanced_of_outerRoot_multiG G hacc hk hS
    hfriS hadm hmw htb hkb hpb hnomem hunsegOk hwt hone hqdom hcan
  exact ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
      ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha => verifyRootBytesGWithLog_covers_outerMultiM_segBalanced G hk hS hadm hmw htb hkb
        hpb ha hacc hcan)
      hvb,
    hpol⟩

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` for `outerTiling2Profile k S`
(`Preset.ultraZk`, `L = 10`). -/
theorem pinnedBatchCheckWithM_complete_of_outerRoot_tiling2_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.ultraCompact400KBZk)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog (outerTiling2Profile k S) k S (pinnedBatchOf pb)) l true l ∧
      (pinnedBatchOf pb).batch.preamble.headers.size = 1 ∧
      (pinnedBatchOf pb).batch.preamble.messages = #[] := by
  obtain ⟨-, hvb, a, ha, hs1, hm0⟩ := verifyBytesPinnedOfWith_tiling2_of_outerRoot_multiG G hacc
    hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty hone hqdom hcan
  have hpbEq : pinnedBatchOf pb = a := by simp [pinnedBatchOf, ha]
  refine ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
      ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha' => verifyRootBytesGWithLog_covers_outerMultiM_tiling2 G hk hS hadm hmw htb hkb hpb
        ha' hacc hcan)
      hvb,
    by rw [hpbEq]; exact hs1, by rw [hpbEq]; exact hm0⟩

/-- General-`qlog` completeness of `pinnedBatchCheckWithM` for `outerTiling2ProfileBalanced k S`
(`Preset.balanced`, `L = 8`). -/
theorem pinnedBatchCheckWithM_complete_of_outerRoot_tiling2Balanced_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat} {l : Log ByteAns}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {k : Key} {S : System Goldilocks Digest}
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hfriS : S.fri = FriParams.compact400KBBalanced)
    (hadm : S.admissible = true) (hmw : Admissible.mainWidthOk S = true)
    (htb : tensorKeyOk S 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hmk : mirrorKeyHasUnsegmentedRom k = true)
    (hrom : keyRomWidthsMirrorOk k = true)
    (hempty : (Pinned.keyRomWidths k).isEmpty = true)
    (hone : claimsAtMostOneOk (readSystem (ofBytes kb.data.toList)).val
      (readClaims (ofBytes cb.data.toList)).val = 1)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog S P')
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (pinnedBatchCheckWithM qlog (outerTiling2ProfileBalanced k S) k S (pinnedBatchOf pb))
        l true l ∧
      (pinnedBatchOf pb).batch.preamble.headers.size = 1 ∧
      (pinnedBatchOf pb).batch.preamble.messages = #[] := by
  obtain ⟨-, hvb, a, ha, hs1, hm0⟩ := verifyBytesPinnedOfWith_tiling2Balanced_of_outerRoot_multiG
    G hacc hk hS hfriS hadm hmw htb hkb hpb hmk hrom hempty hone hqdom hcan
  have hpbEq : pinnedBatchOf pb = a := by simp [pinnedBatchOf, ha]
  refine ⟨pinnedBatchCheckWithM_complete_of_verifyBytes_trace hk hS
      ((verifyRootBytesGWithLog_tracksV6 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G)
      hlogged
      (fun ha' => verifyRootBytesGWithLog_covers_outerMultiM_tiling2Balanced G hk hS hadm hmw htb
        hkb hpb ha' hacc hcan)
      hvb,
    by rw [hpbEq]; exact hs1, by rw [hpbEq]; exact hm0⟩

/-! ### Post-setup `fixedCheck{With,,Weak}M` completeness -/

/-- **Post-setup general-`qlog` completeness of `FixedCheckM.fixedCheckWithM` from
`verifyRootBytesG`:** extends a setup prefix `Outcome (keygenRoot sys T) l₀ d l₀` (`l₀ <+: l`) with
a logged `verifyRootBytesGWithLog G` trace (uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem fixedCheckWithM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {qlog : Circuit Goldilocks → Nat}
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {d : Digest}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hk : decodeKey kb = some (keyWith k₀ d))
    (hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hgate : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true)
    (hstmt : P.statementChecks = false)
    (hadm : (sys.withFixedCommit d).admissible = true)
    (hmw : Admissible.mainWidthOk (sys.withFixedCommit d) = true)
    (htb : tensorKeyOk (sys.withFixedCommit d) 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset (keyWith k₀ d).params.logBlowup (keyWith k₀ d).params.numQueries ≤
      P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget (sys.withFixedCommit d)
      (Pinned.aiurSizeBounds (keyWith k₀ d)) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      OuterQuotientDomainOk qlog (sys.withFixedCommit d) P')
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (fixedCheckWithM qlog P k₀ sys T att) l true l :=
  fixedCheckWithM_complete_of_batchCheck_outcome hsetup hpre hd
    (hatt ▸ pinnedBatchCheckWithM_complete_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw
      htb hkb hpb hBrows hBlookup hpreCov hqdom hcan hlogged)

/-- **Post-setup strong completeness of `FixedCheckM.fixedCheckM` from `verifyRootBytesG`**
(the concrete verifier underlying `MidHopPinnedSpec` / `midHopNodeVerifier`). -/
theorem fixedCheckM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {d : Digest}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hk : decodeKey kb = some (keyWith k₀ d))
    (hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hgate : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true)
    (hstmt : P.statementChecks = false)
    (hadm : (sys.withFixedCommit d).admissible = true)
    (hmw : Admissible.mainWidthOk (sys.withFixedCommit d) = true)
    (htb : tensorKeyOk (sys.withFixedCommit d) 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset (keyWith k₀ d).params.logBlowup (keyWith k₀ d).params.numQueries ≤
      P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget (sys.withFixedCommit d)
      (Pinned.aiurSizeBounds (keyWith k₀ d)) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 +
          Nat.log2 ((sys.withFixedCommit d).circuits.getD ci default).quotientDegree ≤
          32 - (keyWith k₀ d).params.logBlowup)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (fixedCheckM P k₀ sys T att) l true l :=
  fixedCheckWithM_complete_of_batchCheck_outcome hsetup hpre hd
    (hatt ▸ pinnedBatchCheckM_complete_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw
      htb hkb hpb hBrows hBlookup hpreCov hqdom hcan hlogged)

/-- **Post-setup weak completeness of `FixedCheckM.fixedCheckWeakM` from `verifyRootBytesG`**
(zero quotient-domain hypothesis, uniform over `1 ≤ maxLogArity ≤ 3`). -/
theorem fixedCheckWeakM_complete_of_outerRoot_multiG (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {d : Digest}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat}
    {kb cb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hk : decodeKey kb = some (keyWith k₀ d))
    (hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hgate : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true)
    (hstmt : P.statementChecks = false)
    (hadm : (sys.withFixedCommit d).admissible = true)
    (hmw : Admissible.mainWidthOk (sys.withFixedCommit d) = true)
    (htb : tensorKeyOk (sys.withFixedCommit d) 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset (keyWith k₀ d).params.logBlowup (keyWith k₀ d).params.numQueries ≤
      P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget (sys.withFixedCommit d)
      (Pinned.aiurSizeBounds (keyWith k₀ d)) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hacc : verifyRootBytesG G r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hlogged : CallsLogged (oracleTraceToLog (verifyRootBytesGWithLog G r0 r1 r2 r3 r4 r5 r6 r7
      s0 s1 s2 s3 s4 s5 s6 s7 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList)).2) l) :
    Outcome (fixedCheckWeakM P k₀ sys T att) l true l :=
  fixedCheckWithM_complete_of_batchCheck_outcome hsetup hpre hd
    (hatt ▸ pinnedBatchCheckWeakM_complete_of_outerRoot_multiG G hacc hk hS hgate hstmt hadm hmw
      htb hkb hpb hBrows hBlookup hpreCov hcan hlogged)

/-- **Post-setup strong completeness of `FixedCheckM.fixedCheckM` from
`verifyBatchBytesCoreG G 1`** (accepting a logged superset trace `tr` with `hG` agreement). -/
theorem fixedCheckM_complete_of_outerCore_trace_subset (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {tr : OracleTrace} {d : Digest}
    {kb cb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hk : decodeKey kb = some (keyWith k₀ d))
    (hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hgate : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true)
    (hstmt : P.statementChecks = false)
    (hadm : (sys.withFixedCommit d).admissible = true)
    (hmw : Admissible.mainWidthOk (sys.withFixedCommit d) = true)
    (htb : tensorKeyOk (sys.withFixedCommit d) 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset (keyWith k₀ d).params.logBlowup (keyWith k₀ d).params.numQueries ≤
      P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget (sys.withFixedCommit d)
      (Pinned.aiurSizeBounds (keyWith k₀ d)) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 +
          Nat.log2 ((sys.withFixedCommit d).circuits.getD ci default).quotientDegree ≤
          32 - (keyWith k₀ d).params.logBlowup)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hsub : ∀ e ∈ (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    Outcome (fixedCheckM P k₀ sys T att) l true l :=
  fixedCheckWithM_complete_of_batchCheck_outcome hsetup hpre hd
    (hatt ▸ pinnedBatchCheckM_complete_of_outerCore_multiG G hacc hk hS hgate hstmt hadm hmw
      htb hkb hpb hBrows hBlookup hpreCov hqdom hcan
      (callsLogged_outerCoreTrace_of_subset G hsub hlogged hG))

/-- **Post-setup strong completeness of `FixedCheckM.fixedCheckM` from
`verifyMultiStarkProofPureG`** (accepting a logged superset trace `tr` with `hG` agreement, plus
concrete packed BLAKE3 digest equalities for `kb` and `cb`). -/
theorem fixedCheckM_complete_of_outerRecursionEntry_trace_subset (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : System Goldilocks Digest} {T : FixedTrace Goldilocks}
    {l₀ l : Log ByteAns} {tr : OracleTrace} {d : Digest} {sd cd : Digest32Words}
    {kb cb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hk : decodeKey kb = some (keyWith k₀ d))
    (hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d))
    (hgate : KeyChecks.pinnedGateOk P (sys.withFixedCommit d) = true)
    (hstmt : P.statementChecks = false)
    (hadm : (sys.withFixedCommit d).admissible = true)
    (hmw : Admissible.mainWidthOk (sys.withFixedCommit d) = true)
    (htb : tensorKeyOk (sys.withFixedCommit d) 3 = true)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hBrows : rowsBudgetOfPreset (keyWith k₀ d).params.logBlowup (keyWith k₀ d).params.numQueries ≤
      P.bounds.rows)
    (hBlookup : Pinned.lookupRowsBudget (sys.withFixedCommit d)
      (Pinned.aiurSizeBounds (keyWith k₀ d)) ≤ P.bounds.lookupRows)
    (hpreCov : ∀ a, decodeBatchPinned pb = some a →
      Admissible.preambleCoveredOk P.bounds a.batch.preamble = true)
    (hqdom : ∀ (a : PinnedBatch) (i : Nat) (P' : Wire.ShardProof),
      decodeBatchPinned pb = some a → a.batch.proofs[i]? = some P' →
      ∀ ci pos, (activeIndices P'.active)[pos]? = some ci →
        P'.logDegrees.getD pos 0 +
          Nat.log2 ((sys.withFixedCommit d).circuits.getD ci default).quotientDegree ≤
          32 - (keyWith k₀ d).params.logBlowup)
    (hacc : verifyMultiStarkProofPureG G sd cd (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hcan : rootCanonicalScheduleOk kb pb = true)
    (hsub : ∀ e ∈ (verifyMultiStarkProofPureGWithLog G sd cd (ofBytes kb.data.toList)
      (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y) :
    Outcome (fixedCheckM P k₀ sys T att) l true l ∧
      packDigest (blake3HashBytes (ofBytes kb.data.toList)) = sd ∧
      packDigest (blake3HashBytes (ofBytes cb.data.toList)) = cd := by
  obtain ⟨hbatch, hsd, hcd⟩ := pinnedBatchCheckM_complete_of_outerRecursionEntry_multiG G hacc hk hS
    hgate hstmt hadm hmw htb hkb hpb hBrows hBlookup hpreCov hqdom hcan
    (callsLogged_outerRecursionEntryTrace_of_subset G hsub hlogged hG)
  exact ⟨fixedCheckWithM_complete_of_batchCheck_outcome hsetup hpre hd (hatt ▸ hbatch), hsd, hcd⟩

/-! ## Section 5: Axiom Audits -/

/-- info: 'Oracle.CallsLogMulti.pcsCommitRowsAgreeMultiG_of_outerShardFactsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.pcsCommitRowsAgreeMultiG_of_outerShardFactsG

/-- info: 'Oracle.CallsLogMulti.pcsFriVerifyGWithLog_covers_outerShardMultiM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.pcsFriVerifyGWithLog_covers_outerShardMultiM

/-- info: 'Oracle.CallsLogMulti.verifyRootBytesGWithLog_covers_outerMultiM' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.verifyRootBytesGWithLog_covers_outerMultiM

/-- info: 'Oracle.CallsLogMulti.pinnedBatchCheckWithM_complete_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.pinnedBatchCheckWithM_complete_of_outerRoot_multiG

/-- info: 'Oracle.CallsLogMulti.pinnedBatchCheckM_complete_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.pinnedBatchCheckM_complete_of_outerRoot_multiG

/-- info: 'Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.pinnedBatchCheckWeakM_complete_of_outerRoot_multiG

/-- info: 'Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRoot_multiG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRoot_multiG

/-- info: 'Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRecursionEntry_trace_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLogMulti.fixedCheckM_complete_of_outerRecursionEntry_trace_subset

end Oracle.CallsLogMulti
