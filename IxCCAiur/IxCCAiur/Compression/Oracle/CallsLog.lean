import IxCCAiur.Compression.Oracle.CallsLogBase
import IxCCAiur.Compression.Oracle.CallsLogBridge
import IxCCAiur.Compression.Oracle.Wb.PcsBridgeRunG
import IxCCAiur.Compression.Oracle.Wb.PcsInputCommitG
import IxCCAiur.Compression.Oracle.Wb.PcsMultiBaseG
import IxCCAiur.Compression.Oracle.Wb.FixedChildDomainG
import Ix.Cert.Aggr.FixedCheckM

/-! # End-to-End Child Query-Log Completeness (`Oracle.CallsLog`)

Closes the three downstream seams left open by `IxCCAiur.Compression.Oracle.CallsLogBridge`,
connecting the oracle-parameterized pure verifier mirror (`*G` / `*GWithLog`) directly to the
concrete sequential oracle computations `Ix.Cert.Aggr.FixedCheckM.{pinnedBatchCheckWeakM,
fixedCheckWeakM, twoKeyEntryRecSystemWeakM}` under an arbitrary byte-level oracle
`G : CompressWrapPureG.ByteOracleFn`:

1. **PCS commit-row alignment:** proves `pcsCommitRowsAgreeG_of_rosAgree` (binary FRI) and
   `pcsCommitRowsAgreeMultiG_of_rosAgree` (general multi-arity FRI), discharging
   `CallsLogBridge.{PcsCommitRowsAgreeG, PcsCommitRowsAgreeMultiG}` from
   `WireBridgeG.PcsInputCommit.MirrorRosAgreeG` (resp. `MirrorRosAgreeMultiG`),
   `ChalAgreeG`, and `WeightsAgree` by reusing `WireBridge.queryLoop_rows`, `queryLoop_nth`,
   `verifyOneQuery_spec`, `verifyOneQuery_rows`, `queryRows_of_mirror`, `queryRowsMulti_of_mirror`,
   and `lrel_of_rowsAt`.
2. **Shard-to-PCS wiring and child/leaf query coverage:** proves
   - `pcsFriVerifyGWithLog_covers_of_pcsArgs` and `pcsFriVerifyGWithLog_covers_of_mirror`
     (discharging `PcsCommitRowsAgreeG`, `FriRel`, `inputLayoutOk`, `pcsLayoutOk`,
     `proofLayoutOk`, the challenger buffer bound, and all schedule/count equalities for each
     binary shard);
   - `restDerivedBQG_weak_of_partsG`, `restDerivedBQG_weak_of_coreG`, and
     `restDerivedBQG_weak_of_aggrChildG` (deriving `WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0)`
     directly from mirror acceptance, `Pinned.keyOk`, `FixedTables.programKeyBoundsOk`, and
     `kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`);
   - `verifyBatchBytesCoreGWithLog_covers_of_rest`, `verifyBatchBytesCoreGWithLog_covers_of_accepted`,
     `aggrVerifyChildBytesGWithLog_covers_of_rest`, and
     `aggrVerifyChildBytesGWithLog_covers_of_childAccepted` (parametric in a single per-batch
     `BatchRosHookG` / `PinnedRosAgreeHookG` callback yielding `MirrorRosAgreeG`);
   - `runG_covers_pinnedBatchCheckWeakQueries` and
     `verifyBatchWithFloorGWithLog_covers_of_fixedAccepted` (the fixed-key IxVM leaf twins over
     `WireBridgeG.FixedChild.RunG` and `verifyBatchWithFloorG G 1`).
3. **Top-level buffer bounds, trace-subset logging, and `FixedCheckM` completeness:**
   - `streamsFit_of_size_lt`, `streamsFit_of_key_proof_lt`, `firstSize_of_size_lt`,
     `pinnedSize_of_size_lt`, and `shardSize_of_size_lt` via `WireBridgeG.EntryBuffers`;
   - `callsLogged_oracleTraceToLog_of_subset` (under `TraceConsistent G tr`) and
     `callsLogged_oracleTraceToLog_of_subset_of_agrees` (under `TraceConsistent G tr'` and
     `∀ x y, l.dlookup x = some y → G x = y`);
   - `outcome_pinnedBatchCheckWeakM_of_trace_subset`,
     `outcome_pinnedBatchCheckWeakM_of_verifyBytes_trace_subset`,
     `outcome_fixedCheckWeakM_of_trace_subset`,
     `outcome_fixedCheckWeakM_of_fixedTrace_subset`,
     `twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace`,
     `twoKeyEntryRecSystemWeakM_accepts_vm_of_trace`,
     `twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace`, and
     `twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace`.

All public declarations carry explicit binders (no section `variable`s). Standard axioms only
(`[propext, Classical.choice, Quot.sound]`). -/

set_option autoImplicit false
set_option exponentiation.threshold 300

namespace Oracle.CallsLog

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG
  RecursionEntryPure WireBridge CallsLogBase CallsLogBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Oracle Cryptix.CertiFRI.Oracle.OracleComp Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark
  Cryptix.CertiFRI.Exec.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Encoding Cryptix.CertiFRI.P3.ByteOracle Cryptix.CertiFRI.P3.Wire
  Cryptix.CertiFRI.P3.ByteLinkPinned Cryptix.CertiFRI.P3.ByteLinkPinnedFixed
open Ix.Cert.MultiStark.Pinned (aiurProfile keyOk batchPolicyOk)
open Ix.Cert.MultiStark.FixedTables (programKeyBoundsOk)
open Ix.Cert.MultiStark.KeyBounds (tensorKeyOk tensorCapOk_of_keyOk)
open Ix.Cert.Aggr.Recursion (CallsLogged ByteNode)
open Ix.Cert.Aggr.RecursionPinned (twoKeySetup)
open Ix.Cert.Aggr.RecursionIx (IsVmNode)
open Ix.Cert.Aggr.RecursionPcdDepth (entryClaimOk)
open Ix.Cert.Aggr.FixedCheckM (runQueries sampleExtM lookupChallengesM verifyFromTensorM
  shardOkPinnedWithM verifyBatchPinnedWithM pinnedBatchCheckWithM pinnedBatchCheckWeakM
  pinnedBatchCheckQueries pinnedBatchCheckWeakQueries fixedCheckWeakM twoKeyEntryRecSystemWeakM
  pinnedBatchCheckWeakM_complete_of_logged fixedCheckWeakM_complete_of_logged
  twoKeyEntryRecSystemWeakM_complete_of_aggr_logged twoKeyEntryRecSystemWeakM_complete_of_vm_logged
  outcome_twoKeySetup_roots runQueries_bind runQueries_allM_subset)

open private WireBridge.cw_readBatchProof_bytesOk WireBridge.cw_keyOk_params
  WireBridge.cw_pinningPointOk_of_pinnedOpenings
  from IxCCAiur.Compression.WireBridge.ChildWeak

/-! ## Section 1: PCS Commit-Row Alignment -/

/-- Convert `WireBridgeG.PcsBridgeRun.ChalAgreeG` to `WireBridgeG.PcsInputCommit.ChalAgreeG`. -/
theorem chalAgreeG_toInputCommit {G : ByteOracleFn} {a : PcsArgs}
    {ch : TensorChallenges GoldilocksExt3}
    (h : WireBridgeG.PcsBridgeRun.ChalAgreeG G a ch) :
    WireBridgeG.PcsInputCommit.ChalAgreeG G a ch :=
  ⟨h.col, h.open_, h.betas, h.indices, h.valid⟩

/-- Convert `WireBridgeG.PcsInputCommit.ChalAgreeG` to `WireBridgeG.PcsBridgeRun.ChalAgreeG`. -/
theorem chalAgreeG_ofInputCommit {G : ByteOracleFn} {a : PcsArgs}
    {ch : TensorChallenges GoldilocksExt3}
    (h : WireBridgeG.PcsInputCommit.ChalAgreeG G a ch) :
    WireBridgeG.PcsBridgeRun.ChalAgreeG G a ch :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩

/-- Pointwise binary FRI commit-row alignment from `MirrorRosAgreeAtG`: on any accepted binary
`pcsFriVerifyG G` run, `queryLoopOnG`'s emitted rows match `checkQueryTensor`'s rows via
`RowsFrom 0`. -/
theorem pcsCommitRowsAgreeG_of_rosAgreeAt (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList (WireBridgeG.Struct.PcsArgs.betaResG G a).vals)
      ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (WireBridgeG.Struct.PcsArgs.indicesG G a)) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax (WireBridgeG.Struct.PcsArgs.indicesG G a))
    (hros : WireBridgeG.PcsInputCommit.MirrorRosAgreeAtG G a params claims proof ch) :
    PcsCommitRowsAgreeG G a params claims proof ch := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hf' := (finalPolyConstOk_spec _ _).mp hf
  have hlfa : a.logFinalPolyLen = 0 := hf'.1
  have hlf : params.logFinalPolyLen = 0 := hfp.trans hlfa
  have hn : logMaxHeight params.logBlowup (claimShape claims) =
      proofNumRounds a.opening + params.logBlowup := by
    rw [hlb]; exact logMaxHeight_of_treeDepthOk hsd hd
  have hRn : numRounds params (claimShape claims) = proofNumRounds a.opening := by
    unfold numRounds FriParams.logFinalHeight
    rw [hn, hlf]
    omega
  have hgm : a.logGmax = proofNumRounds a.opening + a.logBlowup := logGmax_of_shape hsch hf
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := WireBridgeG.EntryBuffers.pcsAcceptsG_spec G hacc
  have hn32 : proofNumRounds a.opening + params.logBlowup ≤ 32 := by omega
  obtain ⟨-, hsibLen⟩ := WireBridgeG.PcsInputCommit.pcsFriVerifyG_counts G hacc
  obtain ⟨-, hcnt, hsteps⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hlenIdx : bitListListLen (WireBridgeG.Struct.PcsArgs.indicesG G a) = a.numQueries :=
    WireBridgeG.Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList, hcnt]
  intro boS1 boS2 boQ io3 p hio hprep hloop
  change LRel (RowsFrom 0)
    (u64List3ToList (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
      boQ.openedValues p).allRows) ((pcsResults params claims proof ch).map (·.rows)).toList
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    (WireBridgeG.Struct.PcsArgs.initBucketsG G a) a.heightInfos
    (WireBridgeG.Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepIndices
    a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
    (WireBridgeG.Struct.PcsArgs.betaResG G a).vals a.opening.finalPoly a.pinning a.z0 a.prepOpt
    (WireBridgeG.Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop
  unfold WireBridgeG.Struct.PcsArgs.queryLoopOnG
  apply lrel_of_rowsAt
  · rw [hlenRows]
    simp [pcsResults, hlenIdx, hnq]
  · intro t ht
    have ht' : t < params.numQueries := by simpa [pcsResults] using ht
    have hgt : ((pcsResults params claims proof ch).map (·.rows)).toList[t] =
        (checkQueryTensor (F := Goldilocks) params (claimShape claims) (pcsLevels params claims)
          (claimPoints claims) (claimValues claims) proof ch t (ch.indices.getD t 0)).rows := by
      simp only [Array.getElem_toList, Array.getElem_map, pcsResults, Array.getElem_ofFn]
      rfl
    unfold RowsFrom
    rw [hgt, List.drop_zero, hnth t (by omega)]
    have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
      (WireBridgeG.Struct.PcsArgs.initBucketsG G a) a.heightInfos
      (WireBridgeG.Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepIndices
      a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
      (WireBridgeG.Struct.PcsArgs.betaResG G a).vals a.opening.finalPoly a.pinning a.z0 a.prepOpt
      (WireBridgeG.Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t (by omega)
    obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
    obtain ⟨h0, hroll, -⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
    have hbits : bitsAt (WireBridgeG.Struct.PcsArgs.indicesG G a) t =
        bitsOfNat (proofNumRounds a.opening + params.logBlowup) (ch.indices.getD t 0) := by
      rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (WireBridgeG.Struct.PcsArgs.indicesG G a)
        ch.indices.toList hidx hval t (by omega), hgm, hlb]
      congr 1
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    have hsib : LRel ExtListRel
        (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
        ((List.range (proofNumRounds a.opening)).map fun i => #[sibling proof i t]) := by
      rw [← hstepsLen, range_map_sibling]
      exact sibsAt_rel t _ _ hF.2.2.2.1 (fun st hst => (hsteps st hst).2)
        (fun st hst => by rw [hsibLen st hst]; omega)
    rw [verifyOneQuery_rows hq hrb]
    simp only [hbits, hgm, ← hlb, hlfa, Nat.add_zero] at hvq ⊢
    simp only [hgm, ← hlb] at hroll
    rw [hRn] at hroll
    exact queryRows_of_mirror hn hn32 hlf (arities_of_foldScheduleOk hsch) h0 hroll hbet hsib hvq

/-- **Binary FRI commit-row alignment:** discharges `CallsLogBridge.PcsCommitRowsAgreeG` from
`WireBridgeG.PcsInputCommit.MirrorRosAgreeG`, `WireBridgeG.PcsBridgeRun.ChalAgreeG`, and
`WireBridge.WeightsAgree`. -/
theorem pcsCommitRowsAgreeG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    {ch : TensorChallenges GoldilocksExt3}
    (hag : WireBridgeG.PcsBridgeRun.ChalAgreeG G a ch)
    (hw : WeightsAgree params claims ch)
    (hros : WireBridgeG.PcsInputCommit.MirrorRosAgreeG G a params claims proof) :
    PcsCommitRowsAgreeG G a params claims proof ch :=
  pcsCommitRowsAgreeG_of_rosAgreeAt G hacc hF hshape hlb hfp hnq hsd hag.betas hag.indices hag.valid
    (hros ch (chalAgreeG_toInputCommit hag) hw)

/-- Pointwise multi-arity reduced-opening agreement at a single CertiFRI challenge tuple `ch` under
oracle `G` (oracle-parametric counterpart of the body of `WireBridge.MirrorRosAgreeMulti`). -/
abbrev MirrorRosAgreeMultiAtG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof)
    (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t)
      (WireBridgeG.Struct.PcsArgs.initBucketsG G a) (WireBridgeG.Struct.PcsArgs.colWeightsG G a)
      a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).ok
      ≠ 0 →
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t)
      (WireBridgeG.Struct.PcsArgs.initBucketsG G a) (WireBridgeG.Struct.PcsArgs.colWeightsG G a)
      a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup
      a.pinning).buckets
      a.heightInfos (bitsAt (WireBridgeG.Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup
      a.zeta a.pinning a.z0).ok ≠ 0 →
  ∀ (b0 : RollBucket) (roRest : RollBucketList),
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t)
      (WireBridgeG.Struct.PcsArgs.initBucketsG G a) (WireBridgeG.Struct.PcsArgs.colWeightsG G a)
      a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup
      a.pinning).buckets
      a.heightInfos (bitsAt (WireBridgeG.Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup
      a.zeta a.pinning a.z0).rollBuckets = .cons b0 roRest →
    b0.ro = extGlOf ((queryRosMulti params (claimShape claims) arities
      (pcsLevelsMulti params claims arities) ch.schedule (claimPoints claims) (claimValues claims)
      proof t (ch.indices.getD t 0)).getD 0 0) ∧
    RollRel a.logGmax arities roRest
      ((queryRosMulti params (claimShape claims) arities (pcsLevelsMulti params claims arities)
        ch.schedule (claimPoints claims) (claimValues claims) proof t
        (ch.indices.getD t 0)).toList.drop 1) ∧
    (pointRefs params.logBlowup (claimShape claims)).zipIdx.all (fun (q, pointIdx) =>
      !((claimPoints claims).getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup (claimShape claims))
          (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)
          (ch.indices.getD t 0 >>>
            (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)) == 0)) = true

/-- Oracle-parametric `WireBridge.MirrorRosAgreeMulti`. -/
abbrev MirrorRosAgreeMultiG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3,
    WireBridgeG.PcsMulti.ChalAgreeG G a ch → WeightsAgree params claims ch →
    MirrorRosAgreeMultiAtG G a params claims arities proof ch

private theorem sibsAt_rel_multi' (t : Nat) : ∀ (steps : CommitPhaseMultiStepList)
    (ps : List (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
    LRel StepRel (commitStepListToList steps) ps →
    (∀ st ∈ commitStepListToList steps, t < extGlListListLen st.siblingValues) →
    LRel ExtListRel (extGlListListToList (sibsAt (extractStepSibs steps) t))
      (ps.map fun o => o.siblingValues.getD t #[])
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, h, _ => absurd h id
  | .cons _ _, [], h, _ => absurd h id
  | .cons st rest, o :: ps, ⟨hst, hrest⟩, hlen => by
    refine ⟨?_, sibsAt_rel_multi' t rest ps hrest
      (fun st' h => hlen st' (List.mem_cons_of_mem _ h))⟩
    have hlt : t < (extGlListListToList st.siblingValues).length := by
      rw [len_extGlListListToList]; exact hlen st List.mem_cons_self
    have hlt' : t < o.siblingValues.toList.length := by
      rw [← hst.2.1.length_eq]; exact hlt
    have hrel := lrel_getElem hst.2.1 t hlt hlt'
    rw [sibAt_eq_getD, List.getD_eq_getElem _ _ hlt]
    have hget : o.siblingValues.getD t #[] = o.siblingValues.toList[t] := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt',
        Option.getD_some]
    dsimp only
    rw [hget]
    exact hrel

private theorem range_map_siblingsMulti' (proof : PcsProof) (t : Nat) :
    (List.range proof.commitPhaseOpenings.size).map (fun i => siblingsMulti proof i t) =
      proof.commitPhaseOpenings.toList.map fun o => o.siblingValues.getD t #[] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i < proof.commitPhaseOpenings.size := by simpa using h1
    unfold siblingsMulti
    rw [Array.getElem?_eq_getElem hi]

/-- **Multi-arity FRI commit-row alignment:** discharges
`CallsLogBridge.PcsCommitRowsAgreeMultiG` from `MirrorRosAgreeMultiG`,
`WireBridgeG.PcsMulti.ChalAgreeG`, and `WireBridge.WeightsAgree`. -/
theorem pcsCommitRowsAgreeMultiG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    {ch : TensorChallenges GoldilocksExt3}
    (hag : WireBridgeG.PcsMulti.ChalAgreeG G a ch)
    (hw : WeightsAgree params claims ch)
    (hros : MirrorRosAgreeMultiG G a params claims arities proof) :
    PcsCommitRowsAgreeMultiG G a params claims arities proof ch := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := WireBridgeG.EntryBuffers.pcsAcceptsG_spec G hacc
  have hn32 : a.logGmax ≤ 32 := by omega
  obtain ⟨-, hsibLen⟩ := WireBridgeG.PcsInputCommit.pcsFriVerifyG_counts G hacc
  have hlenIdx : bitListListLen (WireBridgeG.Struct.PcsArgs.indicesG G a) = a.numQueries :=
    WireBridgeG.Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = arities.length := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList,
      ← extractStepArities_length, har]
  intro boS1 boS2 boQ io3 p hio hprep hloop
  change LRel (RowsFromMulti 0)
    (u64List3ToList (WireBridgeG.Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
      boQ.openedValues p).allRows)
    ((pcsResultsMulti params claims arities proof ch).map (·.rows)).toList
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    (WireBridgeG.Struct.PcsArgs.initBucketsG G a) a.heightInfos
    (WireBridgeG.Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepIndices
    a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
    (WireBridgeG.Struct.PcsArgs.betaResG G a).vals a.opening.finalPoly a.pinning a.z0 a.prepOpt
    (WireBridgeG.Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop
  unfold WireBridgeG.Struct.PcsArgs.queryLoopOnG
  apply lrel_of_rowsAt
  · rw [hlenRows]
    simp [pcsResultsMulti, hlenIdx, hnq]
  · intro t ht
    have ht' : t < params.numQueries := by simpa [pcsResultsMulti] using ht
    have hgt : ((pcsResultsMulti params claims arities proof ch).map (·.rows)).toList[t] =
        (checkQueryTensorMulti (F := Goldilocks) params (claimShape claims) arities
          (pcsLevelsMulti params claims arities) (claimPoints claims) (claimValues claims) proof ch
          t (ch.indices.getD t 0)).rows := by
      simp only [Array.getElem_toList, Array.getElem_map, pcsResultsMulti, Array.getElem_ofFn]
    unfold RowsFromMulti
    rw [hgt, List.drop_zero, hnth t (by omega)]
    have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
      (WireBridgeG.Struct.PcsArgs.initBucketsG G a) a.heightInfos
      (WireBridgeG.Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepIndices
      a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
      (WireBridgeG.Struct.PcsArgs.betaResG G a).vals a.opening.finalPoly a.pinning a.z0 a.prepOpt
      (WireBridgeG.Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t (by omega)
    obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
    obtain ⟨h0, hroll, -⟩ :=
      hros ch hag hw boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
    have hbits : bitsAt (WireBridgeG.Struct.PcsArgs.indicesG G a) t =
        bitsOfNat a.logGmax (ch.indices.getD t 0) := by
      rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (WireBridgeG.Struct.PcsArgs.indicesG G a)
        ch.indices.toList hag.indices hag.valid t (by omega)]
      congr 1
      rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
    have hsib : LRel ExtListRel
        (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
        ((List.range arities.length).map fun i => siblingsMulti proof i t) := by
      rw [← hstepsLen, range_map_siblingsMulti']
      exact sibsAt_rel_multi' t _ _ hF.2.2.2.1 (fun st hst => by rw [hsibLen st hst]; omega)
    rw [verifyOneQuery_rows hq hrb]
    rw [hbits] at hvq ⊢
    change b0.ro = extGlOf ((reducedOpeningsTensorMulti (F := Goldilocks)
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      (pcsLevelsMulti params claims arities) ch.schedule (claimPoints claims) (claimValues claims)
      (queryRows proof t) (ch.indices.getD t 0)).getD 0 0) at h0
    change RollRel a.logGmax arities roRest ((reducedOpeningsTensorMulti (F := Goldilocks)
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      (pcsLevelsMulti params claims arities) ch.schedule (claimPoints claims) (claimValues claims)
      (queryRows proof t) (ch.indices.getD t 0)).toList.drop 1) at hroll
    rw [hn] at h0 hroll
    exact queryRowsMulti_of_mirror hn hn32 har h0 hroll hag.betas hsib hvq

/-! ## Section 2: Stream-Size Bounds and Reduced-Opening Callbacks -/

/-- Every `ofBytes bs` list consists strictly of canonical byte values (`< 256`). -/
theorem canonicalBytes_ofBytes : ∀ bs : List UInt8, VerifierEntries.canonicalBytes (ofBytes bs)
  | [] => trivial
  | b :: rest => ⟨UInt8.toNat_lt b, canonicalBytes_ofBytes rest⟩

/-- Three `ByteArray`s shorter than `2 ^ 40` satisfy `VerifierEntries.streamsFit`. -/
theorem streamsFit_of_size_lt {kb cb pb : ByteArray}
    (hkb : kb.size < 2 ^ 40) (hcb : cb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    VerifierEntries.streamsFit (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = true := by
  simp only [VerifierEntries.streamsFit, Bool.and_eq_true]
  refine ⟨⟨VerifierEntries.streamFits_of_len_lt ?_ (canonicalBytes_ofBytes _),
      VerifierEntries.streamFits_of_len_lt ?_ (canonicalBytes_ofBytes _)⟩,
    VerifierEntries.streamFits_of_len_lt ?_ (canonicalBytes_ofBytes _)⟩ <;>
    simpa only [byteListLen_ofBytes, Array.length_toList]

/-- Key and proof `ByteArray`s shorter than `2 ^ 40` satisfy `VerifierEntries.streamsFit` against
an empty claims stream (enough for all three challenger buffer bounds). -/
theorem streamsFit_of_key_proof_lt {kb pb : ByteArray}
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    VerifierEntries.streamsFit (ofBytes kb.data.toList) .nil (ofBytes pb.data.toList) = true :=
  streamsFit_of_size_lt (cb := ByteArray.empty) hkb (by decide) hpb

/-- First-batch challenger buffer bound directly from `kb.size < 2 ^ 40` and `pb.size < 2 ^ 40`. -/
theorem firstSize_of_size_lt (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned pb = some a) (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 :=
  WireBridgeG.EntryBuffers.firstSize_of_streamsFitG G hk hS ha (streamsFit_of_key_proof_lt hkb hpb)

/-- Post-pinning challenger buffer bound directly from `kb.size < 2 ^ 40` and `pb.size < 2 ^ 40`. -/
theorem pinnedSize_of_size_lt (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned pb = some a) (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64 :=
  WireBridgeG.EntryBuffers.pinnedSize_of_streamsFitG G hk hS ha
    (streamsFit_of_key_proof_lt hkb hpb)

/-- Per-shard challenger buffer bound directly from `kb.size < 2 ^ 40` and `pb.size < 2 ^ 40`. -/
theorem shardSize_of_size_lt (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch} {i : Nat}
    {Q : Cryptix.CertiFRI.P3.Wire.ShardProof}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (ha : decodeBatchPinned pb = some a) (hQ : a.batch.proofs[i]? = some Q)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
        (observeNat i))
      (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64 :=
  WireBridgeG.EntryBuffers.shardSize_of_streamsFitG G i hk hS ha (Array.mem_of_getElem? hQ)
    (streamsFit_of_key_proof_lt hkb hpb)

/-- Per-shard reduced-opening callback matching the exact hypothesis list of
`WireBridge.mirrorRosAgree_of_pinnedWith`, parameterized over an arbitrary oracle `G`. -/
abbrev ShardRosCallbackG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (S : Cryptix.CertiFRI.Stark.System Goldilocks Digest) (a : PcsArgs) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof)
    (ζ z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) : Prop :=
  WireBridgeG.Struct.PcsArgs.AcceptsG G a →
    a.pinning = 1 →
    S.fri.logBlowup = a.logBlowup →
    S.fri.logFinalPolyLen = 0 →
    S.fri.numQueries = a.numQueries →
    logMaxHeight S.fri.logBlowup (claimShape (openingClaimsPinned S Q ζ z0 pins)) = a.logGmax →
    ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned S Q ζ z0 pins)) →
    pcsLayoutOk a S.fri (openingClaimsPinned S Q ζ z0 pins) = true →
    ExtRel a.zeta ζ →
    ExtRel a.z0 z0 →
    Stark.shapeOkWith qlog S Q = true →
    S.FixedOk →
    Stark.shardPinsOk S Q.active pins = true →
    natListToList a.logDegrees = Q.logDegrees.toList →
    RoundRel a.stage2 Q.stage2Opened →
    RoundRel a.qOpened Q.quotientOpened →
    FriRel a.opening Q.openingProof →
    Stage1ClaimsRel a.stage1 S Q pins →
    FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned S Q ζ z0 pins).toList.drop 3) a.prepOpt →
    WireBridgeG.PcsInputCommit.MirrorRosAgreeG G a S.fri
      (openingClaimsPinned S Q ζ z0 pins) Q.openingProof

/-- Universal oracle-parametric `mirrorRosAgree_of_pinnedWith` callback. -/
abbrev PinnedRosAgreeHookG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat) :
    Prop :=
  ∀ {a : PcsArgs} {params : FriParams} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {Q : Cryptix.CertiFRI.P3.Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)},
    WireBridgeG.Struct.PcsArgs.AcceptsG G a →
    a.pinning = 1 →
    params.logBlowup = a.logBlowup →
    params.logFinalPolyLen = 0 →
    params.numQueries = a.numQueries →
    logMaxHeight params.logBlowup (claimShape (openingClaimsPinned S Q ζ z0 pins)) = a.logGmax →
    ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned S Q ζ z0 pins)) →
    pcsLayoutOk a params (openingClaimsPinned S Q ζ z0 pins) = true →
    ExtRel a.zeta ζ →
    ExtRel a.z0 z0 →
    Stark.shapeOkWith qlog S Q = true →
    S.FixedOk →
    Stark.shardPinsOk S Q.active pins = true →
    natListToList a.logDegrees = Q.logDegrees.toList →
    RoundRel a.stage2 Q.stage2Opened →
    RoundRel a.qOpened Q.quotientOpened →
    FriRel a.opening Q.openingProof →
    Stage1ClaimsRel a.stage1 S Q pins →
    FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned S Q ζ z0 pins).toList.drop 3) a.prepOpt →
    WireBridgeG.PcsInputCommit.MirrorRosAgreeG G a params
      (openingClaimsPinned S Q ζ z0 pins) Q.openingProof

/-- Per-batch reduced-opening hook supplying `ShardRosCallbackG` for every accepted shard of
`(m, mb, a)`. -/
abbrev BatchRosHookG (G : ByteOracleFn) (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (S : Cryptix.CertiFRI.Stark.System Goldilocks Digest)
    (m : SysKey) (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop :=
  ∀ (i : Nat) (h : StarkWire.ShardHeader) (p : StarkWire.ShardProof)
    (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
    (shardHeaderListToList mb.headers)[i]? = some h →
    (shardProofListToList mb.proofs)[i]? = some p →
    a.batch.proofs[i]? = some Q →
    ShardRel p Q →
    (verifyShardWithFloorG G 1 m h i p
      (WireBridgeG.FixedChild.challengeG G m mb).input
      (WireBridgeG.FixedChild.challengeG G m mb).lch
      (WireBridgeG.FixedChild.challengeG G m mb).fch
      (WireBridgeG.FixedChild.challengeG G m mb).z0
      (nextPins (restPinsN mb.pinned i))).ok = 1 →
    ShardRosCallbackG G qlog S (WireBridgeG.Struct.mirrorShardArgsG G m mb i p) Q
      (mainChallenges (challengerOf .v6Batch G)
        (WireBridgeG.Struct.shardStateG G k S a i) Q).zeta
      (WireBridgeG.Struct.zOfG G (v6BatchInit k) S a).1
      (a.pinned.getD i #[])

/-- Specialize a universal `PinnedRosAgreeHookG` to any batch. -/
theorem pinnedRosAgreeHookG_toBatch {G : ByteOracleFn}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (h : PinnedRosAgreeHookG G qlog) (k : Key) (S : Cryptix.CertiFRI.Stark.System Goldilocks Digest)
    (m : SysKey) (mb : StarkWire.BatchProof) (a : PinnedBatch) :
    BatchRosHookG G qlog k S m mb a :=
  fun _ _ _ _ _ _ _ _ _ => h

/-- Lift a direct per-shard `MirrorRosAgreeG` family into `BatchRosHookG`. -/
theorem batchRosHookG_of_mirrorRos {G : ByteOracleFn}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {m : SysKey} {mb : StarkWire.BatchProof} {a : PinnedBatch}
    (h : ∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some Q →
      WireBridgeG.PcsInputCommit.MirrorRosAgreeG G
        (WireBridgeG.Struct.mirrorShardArgsG G m mb i p) S.fri
        (WireBridgeG.Struct.shardClaimsG G k S a i Q) Q.openingProof) :
    BatchRosHookG G qlog k S m mb a :=
  fun i _ p Q _ hp hQ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => h i p Q hp hQ

/-! ## Section 3: Shard-to-PCS Wiring and Child/Leaf Query Coverage -/

/-- **Binary PCS query coverage at the `PcsArgs` level:** closes
`CallsLogBridge.pcsFriVerifyGWithLog_covers_verifyFromTensorM` from `mirrorShapeOk`,
`tensorCapOk`, `pcsLayoutOk`, `witnessBytesOk`, `pcsBufferOk`, `inputLayoutOk`, `openedBytesOk`,
and `MirrorRosAgreeG`. -/
theorem pcsFriVerifyGWithLog_covers_of_pcsArgs (G : ByteOracleFn) {a : PcsArgs}
    (hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G a)
    {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
    (hrel : ChallengerRel { input := a.postZetaInput, output := o } s)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hma : params.maxLogArity = a.maxLogArity) (hnq : params.numQueries = a.numQueries)
    (hcb : params.commitPowBits = a.commitPowBits) (hqb : params.queryPowBits = a.queryPowBits)
    (hcb32 : a.commitPowBits ≤ 32) (hqb32 : a.queryPowBits ≤ 32)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims)) (hne : a.logDegrees ≠ .nil)
    (htc : tensorCapOk params (claimShape claims) = true)
    (hlay : pcsLayoutOk a params claims = true) (hwb : witnessBytesOk a.opening = true)
    (hbuf : pcsBufferOk s params claims proof = true)
    (hinl : inputLayoutOk a params claims proof = true)
    (hbytes : openedBytesOk a.opening = true)
    (hros : WireBridgeG.PcsInputCommit.MirrorRosAgreeG G a params claims proof) :
    runQueries G (verifyFromTensorM .v6Batch s params (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof) ⊆
      (pcsTraceG G a).map Prod.fst := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hn, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hfp hma hsd hne
  obtain ⟨-, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hgm := logGmax_of_shape (logBlowup := a.logBlowup) hsch hf
  have hlay' := hlay
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay'
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay'
  have htc' := htc
  simp only [tensorCapOk, defaultTensorChallengeCap, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hkc : CompressWrapPure.tensorNumChallenges a.maxW =
      Fri.tensorNumChallenges (maxWidth (claimShape claims)) := by
    rw [hW]
    exact tensorNumChallenges_eq
      (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_right _ _) (of_decide_eq_true htc'.2)))
  have hko : CompressWrapPure.tensorNumChallenges a.maxOpen =
      Fri.tensorNumChallenges (maxOpeningsPerHeight params.logBlowup (claimShape claims)) := by
    rw [hO]
    exact tensorNumChallenges_eq
      (le_of_tensorNumChallenges_le (le_trans (Nat.le_add_left _ _) (of_decide_eq_true htc'.2)))
  obtain ⟨hwv, hqv⟩ := witnessBytesOk_spec hwb
  obtain ⟨-, hag⟩ := WireBridgeG.PcsBridgeRun.pcsChallengesG_agree G hacc hrel hF hshape hlb hfp
    hma hnq hcb hqb hcb32 hqb32 hsd hne htc hlay hwb hbuf
  have hcr := pcsCommitRowsAgreeG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hag
    (WireBridgeG.PcsBridgeRun.pcsChallengesG_weightsAgree G s params claims proof) hros
  exact pcsFriVerifyGWithLog_covers_verifyFromTensorM G hacc hrel hF hobs hvne hkc hko hR
    (by rw [hn, PcsArgs.logGmax, hgm]) hcb hqb hnq hcb32 hqb32
    (fun st hst => (hstepsB st hst).1) hwv hqv
    ((WireBridgeG.EntryBuffers.pcsBufferOk_eq_true_iff_G G s params claims proof).mp hbuf)
    hinl hbytes hcr

private theorem logDegrees_ne_nil_of_claimsShapeOk {p : StarkWire.ShardProof}
    {P : Cryptix.CertiFRI.P3.Wire.ShardProof} {params : FriParams} {claims : PcsClaims}
    (hsd : ShapeDegrees p.logDegrees (claimShape claims))
    (hcl : claimsShapeOk params P.logDegrees claims P.openingProof = true) :
    p.logDegrees ≠ .nil := by
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hcl
  have hf0 : (claimShape claims).flatten ≠ [] := by simpa using hflat
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hf0
  intro h0
  have := hsd.1 x hx
  rw [h0] at this
  simp [natListToList] at this

/-- **Shard-level binary PCS query coverage:** given an accepted `verifyShardWithFloorG G 1` shard,
key relation/bounds, weak (or general `qlog`) shape checks, `witnessBytesOk`, `pcsBufferOk`,
`openedBytesOk`, and `ShardRosCallbackG`, discharges `PcsCommitRowsAgreeG`, `FriRel`,
`pcsLayoutOk`, `proofLayoutOk`, `inputLayoutOk`, the challenger buffer bound, and all
schedule/count equalities to prove `verifyFromTensorM` query coverage on `shardPcsArgsG`. -/
theorem pcsFriVerifyGWithLog_covers_of_mirror (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {m : SysKey} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hS : k.toPinnedSystem = some S)
    (hrank : OptIdxRanked 0 m.prepIndices) (hfixed : S.FixedOk) (hp1 : m.params.pinning = 1)
    (hmw : Stark.Admissible.mainWidthOk S = true)
    (hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloorG G 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Cryptix.CertiFRI.P3.Wire.ShardProof} (hP : ShardRel p P) (hprep : PrepOk p.preprocessedOpened)
    {s : Cryptix.CertiFRI.P3.ChallengerState} (hch : ChallengerRel { input := input, output := .nil } s)
    (hsh : shard < 2 ^ 32)
    (hshBuf : ((challengerOf .v6Batch G).observeAll
      ((challengerOf .v6Batch G).observe s (observeNat shard))
      (secondMessage P)).input.size ≤ 1024 * 2 ^ 64)
    {z0 : GoldilocksExt3} (hz0 : ExtRel z0m z0)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    (hshape : Stark.shapeOkWith qlog S P = true)
    (hpins : Stark.shardPinsOk S P.active pins = true) (hfa : FixedActive S P.active)
    (hmshape : shardMirrorShapeOk m p = true)
    (htc : tensorCapOk S.fri (claimShape (openingClaimsPinned S P
      (mainChallenges (challengerOf .v6Batch G)
        ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pins)) = true)
    (hwb : witnessBytesOk p.openingProof = true)
    (hpcsBuf : pcsBufferOk (mainChallenges (challengerOf .v6Batch G)
      ((challengerOf .v6Batch G).observe s (observeNat shard)) P).state S.fri
      (openingClaimsPinned S P (mainChallenges (challengerOf .v6Batch G)
        ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pins)
      P.openingProof = true)
    (hbytes : openedBytesOk p.openingProof = true)
    (hros : ShardRosCallbackG G qlog S (WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pinsM)
      P (mainChallenges (challengerOf .v6Batch G)
        ((challengerOf .v6Batch G).observe s (observeNat shard)) P).zeta z0 pins) :
    let ch := mainChallenges (challengerOf .v6Batch G)
      ((challengerOf .v6Batch G).observe s (observeNat shard)) P
    let claims := openingClaimsPinned S P ch.zeta z0 pins
    runQueries G (verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
        (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) P.openingProof) ⊆
      (pcsTraceG G (WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pinsM)).map Prod.fst := by
  dsimp only
  set ch := mainChallenges (challengerOf .v6Batch G)
    ((challengerOf .v6Batch G).observe s (observeNat shard)) P
  set claims := openingClaimsPinned S P ch.zeta z0 pins
  set pa := WireBridgeG.Struct.shardPcsArgsG G m p input shard z0m pinsM
  have hsa := WireBridgeG.CoreSpec.verifyShardG_core_sound G hok
  have hacc : WireBridgeG.Struct.PcsArgs.AcceptsG G pa := hsa.pcs_accepted.raw_accepted
  obtain ⟨-, hz, ⟨o, hrelZ⟩⟩ := WireBridgeG.shardFiatShamirG_bridge G hch hsh hP.2.2.1 hP.2.2.2.1
    hP.2.2.2.2.1 hshBuf hsa.fs_ok
  have hfri := toPinnedSystem_fri hS
  have hlb : S.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : S.fri.logFinalPolyLen = m.params.logFinalPolyLen := by rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : S.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : S.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  have hcb : S.fri.commitPowBits = m.params.commitPowBits := by rw [hfri, hrel.1.2.2.2.2.2.1]; rfl
  have hqb : S.fri.queryPowBits = m.params.queryPowBits := by rw [hfri, hrel.1.2.2.2.2.2.2.1]; rfl
  have hlay : proofLayoutOk (claimShape claims) P.openingProof = true :=
    WireBridgeG.Struct.proofLayoutOk_of_shardG G hrel hchk hS hrank hfixed hp1 hok hP hpr hshape
      hpins hfa ch.zeta z0
  have hpcsLay : pcsLayoutOk pa S.fri claims = true :=
    WireBridgeG.Struct.pcsLayoutOk_of_shardG G hrel hchk hS hrank hp1 hmw hok hP hpr hshape hpins
      hfa ch.zeta z0
  have hinLay : inputLayoutOk pa S.fri claims P.openingProof = true :=
    WireBridgeG.FixedChild.inputLayoutOk_of_shardG G hrel hchk hS hrank hfixed hp1 hK hok hP hprep
      hpr hshape hpins hfa hmshape hlay hpcsBuf
  have hcl := claimsShapeOk_of_layoutWith hshape hfixed hpins hfa hlay
  have hsd := shapeDegrees_of_claimsShapeOk hP hcl
  have hne := logDegrees_ne_nil_of_claimsShapeOk hsd hcl
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hmshape
  have hlfa : pa.logFinalPolyLen = 0 := ((finalPolyConstOk_spec _ _).mp hf).1
  have hn : logMaxHeight S.fri.logBlowup (claimShape claims) = pa.logGmax := by
    rw [show S.fri.logBlowup = pa.logBlowup from hlb, logMaxHeight_of_treeDepthOk hsd hd]
    exact (logGmax_of_shape hsch hf).symm
  obtain ⟨hsc, hsp, -⟩ := WireBridgeG.Struct.verifyShardG_select G hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 : Stage1ClaimsRel pa.stage1 S P pins := by
    show Stage1ClaimsRel (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 S P pins
    rw [hp1]
    exact stage1ClaimsRel_of_pinnedWith hrel hchk hS hP hshape hsc hsp hpr hpins hpo
  have hFix : FixedClaimsRel pa.logDegrees pa.prepIndices ch.zeta z0 (claims.toList.drop 3)
      pa.prepOpt := by
    show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ch.zeta
      z0 (claims.toList.drop 3)
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact fixedClaimsRel_of_pinnedWith hrel hchk hS hrank hP hshape hfa hsc hsp
      hsa.prep_presence_match hpr hpins hpo ch.zeta z0
  have hrosM := hros hacc hp1 hlb (hlfp.trans hlfa) hnq hn hsd hpcsLay hz hz0 hshape hfixed hpins
    (lrel_eq hP.2.2.2.2.2.1) hP.2.2.2.2.2.2.2.2.2.2 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hS1 hFix
  exact pcsFriVerifyGWithLog_covers_of_pcsArgs G hacc hrelZ hP.2.2.2.2.2.2.1 hmshape hlb hlfp hmla
    hnq hcb hqb hsa.securityFloor.commitPow_le hsa.securityFloor.queryPow_le hsd hne htc hpcsLay
    hwb hpcsBuf hinLay hbytes hrosM

private theorem runKey_of_decodeKey' {b : ByteArray} {k : Key} (hk : decodeKey b = some k) :
    Decoder.run Cryptix.CertiFRI.P3.Wire.key b = some k := by
  unfold decodeKey at hk
  split at hk
  · rename_i k' hk'
    split at hk
    · cases hk; exact hk'
    · cases hk
  · cases hk

private theorem runQueries_allM_map_subset' {X : Type*} {Y : X → Type*} {γ : Type*}
    (G : ∀ x, Y x) (xs : List γ) (f : γ → OracleComp Y Bool) {qs : List X}
    (h : ∀ a ∈ xs, runQueries G (f a) ⊆ qs) :
    runQueries G (MerkleRO.allM (xs.map f)) ⊆ qs := by
  intro q hq
  obtain ⟨c, hc, hqc⟩ := runQueries_allM_subset G (xs.map f) q hq
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
  exact h a ha hqc

private theorem runQueries_ite_false_subset' {X : Type*} {Y : X → Type*} (G : ∀ x, Y x)
    (b : Bool) (c : OracleComp Y Bool) {qs : List X} (h : b = true → runQueries G c ⊆ qs) :
    runQueries G (if b then c else .pure false) ⊆ qs := by
  cases b
  · exact List.nil_subset _
  · exact h rfl

private theorem verifyBatch_parts_shard_pcs_covers (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hba1 : (readBatchProof 1 (ofBytes pb.data.toList)).ok = 1)
    (hrelB : PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hn65 : shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers ≤ 65536)
    (hplen : shardProofListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs =
      shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers)
    (hbch : (WireBridgeG.FixedChild.challengeG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok = 1)
    (hshs : (WireBridgeG.FixedChild.totalG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok = 1)
    (hrest : WireBridgeG.FixedChild.restDerivedBQG qlog G kb pb k = true)
    (hros : BatchRosHookG G qlog k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    ((challengerOf .v6Batch G).observeAll (v6BatchInit k)
      (batchFirstMessage S a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64 ∧
    ((challengerOf .v6Batch G).observeAll (WireBridgeG.zOfG G (v6BatchInit k) S a).2
      (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64 ∧
    (∀ (i : Nat) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      a.batch.proofs[i]? = some Q →
      ((challengerOf .v6Batch G).observeAll
        ((challengerOf .v6Batch G).observe (WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2
          (observeNat i))
        (secondMessage Q)).input.size ≤ 1024 * 2 ^ 64) ∧
    (∀ (i : Nat) (p : StarkWire.ShardProof) (Q : Cryptix.CertiFRI.P3.Wire.ShardProof),
      (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? = some p →
      a.batch.proofs[i]? = some Q →
      let pa := WireBridgeG.Struct.mirrorShardArgsG G (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p
      let ch := mainChallenges (challengerOf .v6Batch G)
        ((WireBridgeG.lcOfG G (v6BatchInit k) S a).2.2.observe3 (observeNat i)) Q
      let claims := openingClaimsPinned S Q ch.zeta
        (WireBridgeG.zOfG G (v6BatchInit k) S a).1 (a.pinned.getD i #[])
      runQueries G (verifyFromTensorM .v6Batch ch.state S.fri (claimShape claims)
          (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) Q.openingProof) ⊆
        (pcsTraceG G pa).map Prod.fst) := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, hadm, -, hmw⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have htb : tensorKeyOk S 3 = true := by
    simpa only [programKeyBoundsOk, hk, hS] using hbounds
  have hrel := readSystem_decodeKey kb hk hsys1
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hK : ∀ kc ∈ k.circuits.toList, kc.maxConstraintDegree ≤ 33 :=
    fun kc hkc => (keyCircuits_of_keyOk hk hkey kc hkc).2.2
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hcan := WireBridgeG.Struct.verifyShardsWithFloorG_canonical G htr _ _ _ _ _ _ _ _ _ hne0
  have hrest' := hrest
  simp only [WireBridgeG.FixedChild.restDerivedBQG, ha, hS, WireBridgeG.FixedChild.restDerivedAtBQG,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range] at hrest'
  obtain ⟨⟨⟨hfirst, hpinned⟩, hlenEq⟩, hall⟩ := hrest'
  have hbch' := hbch
  unfold WireBridgeG.FixedChild.challengeG at hbch'
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hp1 hbch'
  rw [hbeq] at hbch'
  obtain ⟨hz0, -, -, hch⟩ := WireBridgeG.pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hch hz0
  refine ⟨hfirst, hpinned, ?_, ?_⟩
  · intro i Q hQ
    have hi : i < (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length := by
      rw [hlenEq]; exact (Array.getElem?_eq_some_iff.mp hQ).1
    have hp := List.getElem?_eq_getElem hi
    have hcore := hall i hi
    change (match (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]?,
        a.batch.proofs[i]? with
      | some p, some P => WireBridgeG.FixedChild.shardCoreBQG qlog G k
          (readSystem (ofBytes kb.data.toList)).val S a i p P
      | _, _ => false) = true at hcore
    simp only [hp, hQ, WireBridgeG.FixedChild.shardCoreBQG, Bool.and_eq_true,
      decide_eq_true_eq] at hcore
    exact hcore.1.1.1.1.1.1.1
  · intro i p Q hp hQ
    have hi : i < (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
      (List.getElem?_eq_some_iff.mp hp).1
    have hcore := hall i hi
    change (match (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]?,
        a.batch.proofs[i]? with
      | some p, some P => WireBridgeG.FixedChild.shardCoreBQG qlog G k
          (readSystem (ofBytes kb.data.toList)).val S a i p P
      | _, _ => false) = true at hcore
    simp only [hp, hQ, WireBridgeG.FixedChild.shardCoreBQG, Bool.and_eq_true,
      decide_eq_true_eq] at hcore
    obtain ⟨⟨⟨⟨⟨⟨⟨hshBufI, hshapeI⟩, -⟩, -⟩, hmshapeI⟩, hwitI⟩, hpcsBufI⟩, hopenI⟩ := hcore
    have hih : i < (shardHeaderListToList
        (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
      rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
    have hh := List.getElem?_eq_getElem hih
    have hok := WireBridgeG.verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ hh hp
    rw [Nat.zero_add] at hok
    obtain ⟨Q', hQ', hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
    rw [Array.getElem?_toList, hQ] at hQ'
    cases hQ'
    obtain ⟨hpinsI, hfaI⟩ := WireBridgeG.FixedChild.pins_fixedActive_of_fixedG G hrel
      (decodeKey_check hk) hS hp1 hrelB hbch hh hp hQ hok
    have hprep : PrepOk p.preprocessedOpened := (hcan.2 p (List.mem_of_getElem? hp)).2.2
    have hsh : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
      omega
    have htc : tensorCapOk S.fri (claimShape (WireBridgeG.Struct.shardClaimsG G k S a i Q)) =
        true :=
      tensorCapOk_of_keyOk S Q htb hshapeI hfixed hheight _ _ _ hpinsI
    exact pcsFriVerifyGWithLog_covers_of_mirror G hrel (decodeKey_check hk) hS hrank hfixed hp1
      hmw hK hok hPrel hprep hch hsh hshBufI hz0 (pins_rel hrelB.2 i) hshapeI hpinsI hfaI hmshapeI
      htc hwitI hpcsBufI hopenI (hros i _ p Q hh hp hQ hPrel hok)

/-- Derive `WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0)` from the unpacked mirror acceptance
parts, key checks (`decodeKey`, `keyOk`, `programKeyBoundsOk`), and 40-bit key/proof size bounds. -/
theorem restDerivedBQG_weak_of_partsG (G : ByteOracleFn) {kb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hsys1 : (readSystem (ofBytes kb.data.toList)).ok = 1)
    (hba1 : (readBatchProof 1 (ofBytes pb.data.toList)).ok = 1)
    (hn65 : shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers ≤ 65536)
    (hplen : shardProofListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs =
      shardHeaderListLen (readBatchProof 1 (ofBytes pb.data.toList)).val.headers)
    (hbch : (WireBridgeG.FixedChild.challengeG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok = 1)
    (hshs : (WireBridgeG.FixedChild.totalG G (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true := by
  obtain ⟨hpin, -, S, hS, -, -, hadm, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hfixed, hheight, -⟩ := Cryptix.CertiFRI.Stark.System.admissible_sound hadm
  have htb : tensorKeyOk S 3 = true := by
    simpa only [programKeyBoundsOk, hk, hS] using hbounds
  have hrel := readSystem_decodeKey kb hk hsys1
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hrank := (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  have htr : ∀ c, (readSystem (ofBytes kb.data.toList)).val.prepCommit = .someCommit c →
      rankedCount (readSystem (ofBytes kb.data.toList)).val.prepIndices ≠ 0 := by
    intro c hc
    have ht := readSystem_trailer _ hsys1
    rw [hc] at ht
    exact rankedCount_of_trailerOk ht
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  have hcan := WireBridgeG.Struct.verifyShardsWithFloorG_canonical G htr _ _ _ _ _ _ _ _ _ hne0
  obtain ⟨a, ha, hrelB⟩ := readBatchProof_decodeBatchPinned pb hba1 hcan
  have hfit := streamsFit_of_key_proof_lt hkb hpb
  have hfirst := WireBridgeG.EntryBuffers.firstSize_of_streamsFitG G hk hS ha hfit
  have hpinned := WireBridgeG.EntryBuffers.pinnedSize_of_streamsFitG G hk hS ha hfit
  have hbch' := hbch
  unfold WireBridgeG.FixedChild.challengeG at hbch'
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hp1 hbch'
  rw [hbeq] at hbch'
  obtain ⟨hz0, -, -, hch⟩ := WireBridgeG.pinnedFiatShamirG_of_bytes G kb pb hk hS hsys1 hba1 hrelB
    hfirst hpinned hbch'
  rw [← hbeq] at hch hz0
  have hlen := hrelB.1.2.2.length_eq
  simp only [Array.length_toList] at hlen
  unfold WireBridgeG.FixedChild.restDerivedBQG
  rw [ha, hS]
  unfold WireBridgeG.FixedChild.restDerivedAtBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hfirst, hpinned⟩, hlen⟩, fun i hi => ?_⟩
  have hp := List.getElem?_eq_getElem hi
  obtain ⟨P, hP, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  rw [Array.getElem?_toList] at hP
  change (match (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]?,
      a.batch.proofs[i]? with
    | some p, some P => WireBridgeG.FixedChild.shardCoreBQG (fun _ => 0) G k
        (readSystem (ofBytes kb.data.toList)).val S a i p P
    | _, _ => false) = true
  simp only [hp, hP]
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]; exact hi
  have hsh : i < 2 ^ 32 := by
    have := shardHeaderListLen_eq (readBatchProof 1 (ofBytes pb.data.toList)).val.headers
    omega
  have hh := List.getElem?_eq_getElem hih
  have hok := WireBridgeG.verifyShardsG_at G _ _ _ _ _ _ _ _ _ hne0 i _ _ hh hp
  rw [Nat.zero_add] at hok
  obtain ⟨hpins, hfa⟩ := WireBridgeG.FixedChild.pins_fixedActive_of_fixedG G hrel
    (decodeKey_check hk) hS hp1 hrelB hbch hh hp hP hok
  have hshape := WireBridgeG.FixedChild.shapeOkWeak_of_verifyShardG G hrel hS (decodeKey_check hk)
    hkey hrank htr hok hPrel hfa
  have hmshape := WireBridgeG.FixedChild.shardMirrorShapeOk_of_verifyShardG G hrel hkey hok
  obtain ⟨hwit, hopen⟩ := WireBridge.cw_readBatchProof_bytesOk hba1 _ (List.mem_of_getElem? hp)
  have hbuf := WireBridgeG.EntryBuffers.shardSize_of_streamsFitG G i hk hS ha
    (Array.mem_of_getElem? hP) hfit
  have hcount : (activeIndices P.active).length ≤ P.logDegrees.size := by
    unfold shapeOkWith at hshape
    simp only [Bool.and_eq_true, beq_iff_eq] at hshape
    omega
  have hzeta := WireBridgeG.FixedChild.zetaOk_of_verifyShardG G hok hPrel hch hsh hbuf hcount
  have hpp : Stark.pinningPointOk S.fri.logBlowup P
      (WireBridgeG.zOfG G (v6BatchInit k) S a).1 = true := by
    have hsa := WireBridgeG.CoreSpec.verifyShardG_core_sound G hok
    have hpo := hsa.pinned_openings_ok
    rw [hp1] at hpo
    have hlb : S.fri.logBlowup = (readSystem (ofBytes kb.data.toList)).val.params.logBlowup := by
      rw [toPinnedSystem_fri hS, hrel.1.1]; rfl
    rw [hlb]
    exact pinningPointOk_bridge hz0 (lrel_eq hPrel.2.2.2.2.2.1) hcount
      (WireBridge.cw_pinningPointOk_of_pinnedOpenings hpo)
  have htc : tensorCapOk S.fri (claimShape (WireBridgeG.Struct.shardClaimsG G k S a i P)) = true :=
    tensorCapOk_of_keyOk S P htb hshape hfixed hheight _ _ _ hpins
  have hpcs := WireBridgeG.EntryBuffers.pcsBufferOk_of_streamsFitG G hk hS ha hP hfit hshape hfixed
    hpins htc
  unfold WireBridgeG.FixedChild.shardCoreBQG
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨⟨⟨⟨hbuf, hshape⟩, hzeta⟩, hpp⟩, hmshape⟩, hwit⟩, hpcs⟩, hopen⟩

private theorem coreG_parts (G : ByteOracleFn) {kb cb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1) :
    (readSystem (ofBytes kb.data.toList)).ok = 1 ∧
    (readBatchProof 1 (ofBytes pb.data.toList)).ok = 1 ∧
    (verifyBatchWithFloorG G 1 (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val).ok ≠ 0 ∧
    (∃ a, decodeBatchPinned pb = some a ∧
      PinnedBatchRel (readBatchProof 1 (ofBytes pb.data.toList)).val a) := by
  have hroot := WireBridgeG.CoreSpec.verifyRootBytesG_of_core G hacc
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpbDec, -⟩ := WireBridgeG.Struct.verifyRootBytesWithFloorG_decoders G hroot hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := WireBridgeG.Struct.verifyRootBytesWithFloorG_canonical G hroot
  rw [hp1] at hcan
  obtain ⟨hsys1, hba1, hvb, -⟩ := WireBridgeG.verifyRootBytesWithFloorG_assertClaims G hroot
  rw [hp1] at hba1 hvb
  exact ⟨hsys1, hba1, hvb, hpbDec hpin hcan⟩

/-- Derive `restDerivedBQG (fun _ => 0)` from an accepting `verifyBatchBytesCoreG G 1` call, key
checks, and `kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`. -/
theorem restDerivedBQG_weak_of_coreG (G : ByteOracleFn) {kb cb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true := by
  obtain ⟨hsys1, hba1, hvb, -⟩ := coreG_parts G hk hkey hacc
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
  exact restDerivedBQG_weak_of_partsG G hk hkey hbounds hsys1 hba1 hn65 hplen hbch hshs hkb hpb

/-- Derive `restDerivedBQG (fun _ => 0)` from an accepting `aggrVerifyChildBytesG G kind` call, key
checks, and `kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`. -/
theorem restDerivedBQG_weak_of_aggrChildG (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words} {kb cb pb : ByteArray} {k : Key}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40) :
    WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true :=
  restDerivedBQG_weak_of_coreG G hk hkey hbounds
    ((WireBridgeG.EntryBuffers.aggrVerifyChildBytesG_eq_one_iff G).mp hacc).2 hkb hpb

/-- Any key passing `Pinned.keyOk` induces a binary (`multiArity = false`) `aiurProfile`. -/
theorem aiurProfile_multiArity_eq_false {k : Key} (hkey : keyOk k = true) :
    (aiurProfile k).multiArity = false := by
  obtain ⟨-, -, -, hma, -, -, -⟩ := WireBridge.cw_keyOk_params hkey
  show decide (1 < k.params.toFriParams.maxLogArity) = false
  simp [KeyParams.toFriParams, hma]

/-- **Core byte-level verifier query coverage** from `verifyBatchBytesCoreG G 1`, key checks,
`restDerivedBQG qlog`, and `BatchRosHookG`. -/
theorem verifyBatchBytesCoreGWithLog_covers_of_rest (G : ByteOracleFn)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hrest : WireBridgeG.FixedChild.restDerivedBQG qlog G kb pb k = true)
    (hros : BatchRosHookG G qlog k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    pinnedBatchCheckQueries qlog P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hsys1, hba1, hvb, a', ha', hrelB⟩ := coreG_parts G hk hkey hacc
  cases ha.symm.trans ha'
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
  obtain ⟨hfirst, hpinned, hshBuf, hpcs⟩ := verifyBatch_parts_shard_pcs_covers G hk hkey hbounds hS
    ha hsys1 hba1 hrelB hn65 hplen hbch hshs hrest hros
  refine verifyBatchBytesCoreGWithLog_covers_pinnedBatchCheckQueries G hk hS hpin ha hacc hfirst
    hpinned hshBuf fun i p Q hp hQ _ _ => ?_
  simp only [hma, Bool.false_eq_true, ↓reduceIte]
  exact hpcs i p Q hp hQ

/-- **Core byte-level verifier query coverage** (weak `qlog = fun _ => 0`) from
`verifyBatchBytesCoreG G 1`, key checks, `kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`, and
`BatchRosHookG`. -/
theorem verifyBatchBytesCoreGWithLog_covers_of_accepted (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : verifyBatchBytesCoreG G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
      (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hros : BatchRosHookG G (fun _ => 0) k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (verifyBatchBytesCoreGWithLog G 1 (ofBytes kb.data.toList) (ofBytes cb.data.toList)
        (ofBytes pb.data.toList)).2.map Prod.fst :=
  verifyBatchBytesCoreGWithLog_covers_of_rest G hk hkey hbounds hS ha hma hacc
    (restDerivedBQG_weak_of_coreG G hk hkey hbounds hacc hkb hpb) hros

/-- **Child-verifier query coverage** from `aggrVerifyChildBytesG G kind`, key checks,
`restDerivedBQG (fun _ => 0)`, and `BatchRosHookG`. -/
theorem aggrVerifyChildBytesGWithLog_covers_of_rest (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hrest : WireBridgeG.FixedChild.restDerivedBQG (fun _ => 0) G kb pb k = true)
    (hros : BatchRosHookG G (fun _ => 0) k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  have hcore := ((WireBridgeG.EntryBuffers.aggrVerifyChildBytesG_eq_one_iff G).mp hacc).2
  obtain ⟨hsys1, hba1, hvb, a', ha', hrelB⟩ := coreG_parts G hk hkey hcore
  cases ha.symm.trans ha'
  obtain ⟨-, hn65, hplen, hbch, -, hshs⟩ := WireBridgeG.verifyBatchWithFloorG_parts G hvb
  obtain ⟨hfirst, hpinned, hshBuf, hpcs⟩ := verifyBatch_parts_shard_pcs_covers G hk hkey hbounds hS
    ha hsys1 hba1 hrelB hn65 hplen hbch hshs hrest hros
  refine aggrVerifyChildBytesGWithLog_covers_pinnedBatchCheckWeakQueries G hk hS hpin ha hacc hfirst
    hpinned hshBuf fun i p Q hp hQ _ _ => ?_
  simp only [hma, Bool.false_eq_true, ↓reduceIte]
  exact hpcs i p Q hp hQ

/-- **End-to-end child-verifier query coverage:** closes `aggrVerifyChildBytesGWithLog` against
`FixedCheckM.pinnedBatchCheckWeakQueries` from `aggrVerifyChildBytesG G kind = 1`, key checks
(`decodeKey`, `Pinned.keyOk`, `FixedTables.programKeyBoundsOk`), `P.multiArity = false`,
`kb.size < 2 ^ 40`, `pb.size < 2 ^ 40`, and the single `BatchRosHookG` callback. -/
theorem aggrVerifyChildBytesGWithLog_covers_of_childAccepted (G : ByteOracleFn) {kind : Nat}
    {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hros : BatchRosHookG G (fun _ => 0) k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
        (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2.map
        Prod.fst :=
  aggrVerifyChildBytesGWithLog_covers_of_rest G hk hkey hbounds hS ha hma hacc
    (restDerivedBQG_weak_of_aggrChildG G hk hkey hbounds hacc hkb hpb) hros

/-- Concatenated oracle trace emitted by the batch-challenge and shard-loop calls of a fixed-key
`WireBridgeG.FixedChild.RunG` execution. -/
abbrev runGTrace (G : ByteOracleFn) (kb pb : ByteArray) : OracleTrace :=
  let m := WireBridge.FixedChild.sys kb
  let mb := WireBridge.FixedChild.proof pb
  let bch := WireBridgeG.FixedChild.challengeG G m mb
  let mAcc := WireBridgeG.FixedChild.initialG G m mb
  (batchChallengesGWithLog G m mb.headers mb.messages mb.pinned).2 ++
    (verifyShardsWithFloorGWithLog G 1 m mb.headers mb.proofs mb.pinned 0 bch.input bch.lch bch.fch
      bch.z0 mAcc.lastAcc).2

/-- `runGTrace G kb pb` is always consistent with `G`. -/
theorem traceConsistent_runGTrace (G : ByteOracleFn) (kb pb : ByteArray) :
    TraceConsistent G (runGTrace G kb pb) :=
  traceConsistent_append_iff.mpr
    ⟨(batchChallengesGWithLog_tracks _ _ _ _).consistent G,
      (verifyShardsWithFloorGWithLog_tracks 1 _ _ _ _ _ _ _ _ _ _).consistent G⟩

/-- **Fixed-key leaf query coverage over `RunG`:** `runGTrace G kb pb` covers every query of
`FixedCheckM.pinnedBatchCheckWeakQueries` directly from `WireBridgeG.FixedChild.RunG`, key checks,
`P.multiArity = false`, and `BatchRosHookG`. -/
theorem runG_covers_pinnedBatchCheckWeakQueries (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (r : WireBridgeG.FixedChild.RunG G kb cb pb)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hros : BatchRosHookG G (fun _ => 0) k S (WireBridge.FixedChild.sys kb)
      (WireBridge.FixedChild.proof pb) a) :
    pinnedBatchCheckWeakQueries P k S G a ⊆ (runGTrace G kb pb).map Prod.fst := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨a', ha', hrelB, -⟩ := r.decoded
  cases ha.symm.trans ha'
  have hrelSys := readSystem_decodeKey kb hk r.keyRead
  have hp1 : (WireBridge.FixedChild.sys kb).params.pinning = 1 := by
    rw [hrelSys.1.2.2.2.2.2.2.2, hpin]; rfl
  have hrest := r.weakRest hk hkey hbounds
  obtain ⟨hfirst, hpinned, hshBuf, hpcs⟩ := verifyBatch_parts_shard_pcs_covers G hk hkey hbounds hS
    ha r.keyRead r.batchRead hrelB r.cap r.count r.challenges r.accepted hrest hros
  set m := WireBridge.FixedChild.sys kb
  set mb := WireBridge.FixedChild.proof pb
  set bch := WireBridgeG.FixedChild.challengeG G m mb
  set mAcc := WireBridgeG.FixedChild.initialG G m mb
  have hchOk : (batchChallengesG G m mb.headers mb.messages mb.pinned).ok = 1 := r.challenges
  obtain ⟨-, hbeq⟩ := WireBridgeG.batchChallengesG_pinned G hp1 hchOk
  have hfsOk : (pinnedFiatShamirG G m.transcriptLimbs (optCommitCap m.prepCommit) mb.headers
      mb.messages mb.pinned).ok = 1 := by
    rw [← hbeq]; exact hchOk
  have hkeyT := readSystem_transcript kb (runKey_of_decodeKey' hk) r.keyRead
    (pinnedSystem_spec hS).1
  have hfix := onto_fixed hrelSys.2.2.1 hS
  have hpbB := readBatchProof_preambleB 1 _ r.batchRead
  obtain ⟨-, -, -, hch⟩ := WireBridgeG.pinnedFiatShamirG_bridge G hkeyT hfix hrelB.1.1
    hrelB.1.2.1 hpbB hrelB.2 hfirst hpinned hfsOk
  rw [← hbeq] at hch
  have hbq := runQueries_pinnedBatch_eq_batchChallengesGWithLog G hp1 hkeyT hfix hrelB.1.1
    hrelB.1.2.1 hpbB hrelB.2 hfirst hpinned r.challenges
  dsimp only at hbq
  unfold pinnedBatchCheckWeakQueries pinnedBatchCheckQueries pinnedBatchCheckWithM
  refine runQueries_ite_false_subset' G _ _ fun _ => ?_
  unfold verifyBatchPinnedWithM
  dsimp only
  refine runQueries_ite_false_subset' G _ _ fun _ => ?_
  rw [runQueries_bind, run_sampleExtM, runQueries_bind, run_lookupChallengesM, ← List.append_assoc]
  rw [show (runGTrace G kb pb).map Prod.fst =
      (batchChallengesGWithLog G m mb.headers mb.messages mb.pinned).2.map Prod.fst ++
        (verifyShardsWithFloorGWithLog G 1 m mb.headers mb.proofs mb.pinned 0 bch.input bch.lch
          bch.fch bch.z0 mAcc.lastAcc).2.map Prod.fst from List.map_append]
  refine List.append_subset.mpr ⟨?_, ?_⟩
  · rw [hbq]
    exact List.subset_append_left _ _
  · refine runQueries_ite_false_subset' G _ _ fun _ => ?_
    refine runQueries_allM_map_subset' G _ _ fun ⟨⟨H, Q⟩, i⟩ hmem => ?_
    have hget := List.mem_zipIdx_iff_getElem?.mp hmem
    dsimp only at hget
    obtain ⟨hi, hgi⟩ := List.getElem?_eq_some_iff.mp hget
    rw [List.getElem_zip] at hgi
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hgi
    have hm := hi
    rw [List.length_zip, Array.length_toList, Array.length_toList] at hm
    obtain ⟨hi1, hi2⟩ := Nat.lt_min.mp hm
    have hHlen : (shardHeaderListToList mb.headers).length = a.batch.preamble.headers.size := by
      rw [hrelB.1.1.length_eq, Array.length_toList]
    have hPlen : (shardProofListToList mb.proofs).length = a.batch.proofs.size := by
      rw [hrelB.1.2.2.length_eq, Array.length_toList]
    have hih : i < (shardHeaderListToList mb.headers).length := by omega
    have hip : i < (shardProofListToList mb.proofs).length := by omega
    have hpRel : ShardRel (shardProofListToList mb.proofs)[i] a.batch.proofs[i] := by
      have := LRel.getElem hrelB.1.2.2 i hip (by simpa using hi2)
      simpa using this
    obtain ⟨hshOk, hshISub⟩ := verifyShardsWithFloorGWithLog_mem_at G mb.headers mb.proofs
      mb.pinned 0 _ _ _ _ _ (by rw [r.accepted]; decide) i
      (shardHeaderListToList mb.headers)[i] (shardProofListToList mb.proofs)[i]
      (List.getElem?_eq_getElem hih) (List.getElem?_eq_getElem hip)
    rw [Nat.zero_add] at hshOk hshISub
    have hi32 : i < 2 ^ 32 := by
      have := shardHeaderListLen_eq mb.headers
      have : shardHeaderListLen mb.headers ≤ 65536 := r.cap
      omega
    have hQget : a.batch.proofs[i]? = some a.batch.proofs.toList[i] := by
      rw [Array.getElem?_eq_getElem hi2]; simp
    exact List.Subset.trans
      (verifyShardWithFloorGWithLog_covers_shardOkPinnedWithM (qlog := fun _ => 0) G
        P.multiArity (H := a.batch.preamble.headers.toList[i]) (P := a.batch.proofs.toList[i])
        (pinsA := a.pinned.getD i #[]) hshOk hpRel hch hi32 (hshBuf i _ hQget) fun _ _ => by
          simp only [hma, Bool.false_eq_true, ↓reduceIte]
          exact hpcs i _ _ (List.getElem?_eq_getElem hip) hQget)
      (List.Subset.trans (map_fst_subset_of_subset hshISub) (List.subset_append_right _ _))

/-- **Fixed-key leaf twin:** `verifyBatchWithFloorGWithLog G 1` covers every query of
`FixedCheckM.pinnedBatchCheckWeakQueries` given `(verifyBatchWithFloorG G 1 ...).ok = 1`,
`WireBridgeG.FixedChild.RunG`, key checks, `P.multiArity = false`, and `BatchRosHookG`. -/
theorem verifyBatchWithFloorGWithLog_covers_of_fixedAccepted (G : ByteOracleFn)
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (r : WireBridgeG.FixedChild.RunG G kb cb pb)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys kb)
      (WireBridge.FixedChild.proof pb)).ok = 1)
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hros : BatchRosHookG G (fun _ => 0) k S (WireBridge.FixedChild.sys kb)
      (WireBridge.FixedChild.proof pb) a) :
    pinnedBatchCheckWeakQueries P k S G a ⊆
      (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys kb)
        (WireBridge.FixedChild.proof pb)).2.map Prod.fst := by
  obtain ⟨-, -, -, hbchSub, hshSub⟩ :=
    verifyBatchWithFloorGWithLog_decomp G (by rw [hok]; decide)
  refine List.Subset.trans
    (runG_covers_pinnedBatchCheckWeakQueries G r hk hkey hbounds hS ha hma hros) ?_
  exact map_fst_subset_of_subset (List.append_subset.mpr ⟨hbchSub, hshSub⟩)

/-! ## Section 4: Trace-Subset Logging and `FixedCheckM` Completeness -/

/-- If `tr` is consistent with `G`, `tr' ⊆ tr`, and `oracleTraceToLog tr` is logged in `l`, then
`oracleTraceToLog tr'` is logged in `l`. -/
theorem callsLogged_oracleTraceToLog_of_subset {G : ByteOracleFn} {tr' tr : OracleTrace}
    {l : Log ByteAns} (hc : TraceConsistent G tr) (hsub : ∀ e ∈ tr', e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    CallsLogged (oracleTraceToLog tr') l :=
  Ix.Cert.Aggr.FixedCheckM.callsLogged_trans
    (callsLogged_oracleTraceToLog_of_key_subset (traceConsistent_of_subset hsub hc) hc
      fun x ⟨d, hd⟩ => ⟨d, hsub (x, d) hd⟩)
    hlogged

/-- If `tr'` is consistent with `G`, `l` agrees with `G`, `tr' ⊆ tr`, and `oracleTraceToLog tr` is
logged in `l`, then `oracleTraceToLog tr'` is logged in `l` (without requiring `tr` itself to be
duplicate-free or functional). -/
theorem callsLogged_oracleTraceToLog_of_subset_of_agrees {G : ByteOracleFn} {tr' tr : OracleTrace}
    {l : Log ByteAns} (hc' : TraceConsistent G tr')
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hsub : ∀ e ∈ tr', e ∈ tr) (hlogged : CallsLogged (oracleTraceToLog tr) l) :
    CallsLogged (oracleTraceToLog tr') l := by
  intro x y hxy
  have hmem : (x, y) ∈ tr' := mem_of_dlookup_oracleTraceToLog_eq_some hxy
  obtain ⟨y', hy'⟩ := (dlookup_oracleTraceToLog_isSome_iff tr x).mpr ⟨y, hsub (x, y) hmem⟩
  have hly' : l.dlookup x = some y' := hlogged x y' hy'
  have heq : y' = y := (hG x y' hly').symm.trans (hc' (x, y) hmem)
  exact heq ▸ hly'

/-- **Zero-fresh-query completeness of `pinnedBatchCheckWeakM` from a containing trace `tr`:**
combines `aggrVerifyChildBytesGWithLog_covers_of_childAccepted` with
`callsLogged_oracleTraceToLog_of_subset_of_agrees` and `pinnedBatchCheckWeakM_complete_of_logged`. -/
theorem outcome_pinnedBatchCheckWeakM_of_trace_subset (G : ByteOracleFn)
    {l : Log ByteAns} {tr : OracleTrace}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {a : PinnedBatch}
    {kb cb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true)
    (hS : k.toPinnedSystem = some S) (ha : decodeBatchPinned pb = some a)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hros : BatchRosHookG G (fun _ => 0) k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val a)
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hweak : P.pinnedBatchCheckWeakOf k S G a = true) :
    Outcome (pinnedBatchCheckWeakM P k S a) l true l := by
  have hc := (aggrVerifyChildBytesGWithLog_tracks kind ixvmVkDigest selfVkDigest
    (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G
  have hlogChild := callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged
  have hcov := subset_map_fst_iff.mp
    (aggrVerifyChildBytesGWithLog_covers_of_childAccepted G hk hkey hbounds hS ha hma hacc hkb hpb
      hros)
  exact pinnedBatchCheckWeakM_complete_of_logged hG hlogChild
    (fun x hx => by
      obtain ⟨d, hd⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hd⟩)
    hweak

/-- Extract `decodeBatchPinned pb = some (pinnedBatchOf pb)` and `P.pinnedBatchCheckWeakOf` from
`P.verifyBytesPinnedWeakOf`. -/
private theorem pinnedBatch_of_verifyBytesPinnedWeakOf {P : Profile} {G : ByteOracleFn}
    {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {kb cb mb pb : ByteArray}
    (hk : decodeKey kb = some k) (hS : k.toPinnedSystem = some S)
    (hweak : P.verifyBytesPinnedWeakOf G kb cb mb pb = true) :
    decodeBatchPinned pb = some (pinnedBatchOf pb) ∧
      P.pinnedBatchCheckWeakOf k S G (pinnedBatchOf pb) = true := by
  obtain ⟨-, -, k', S', -, -, a, hk', hS', -, -, -, hb, -, hchk, -, -, -⟩ :=
    Profile.verifyBytesPinnedOf_acceptsWith (qlog := fun _ => 0) hweak
  cases Option.some.inj (hk'.symm.trans hk)
  cases Option.some.inj (hS'.symm.trans hS)
  have hpb : pinnedBatchOf pb = a := by simp [pinnedBatchOf, hb]
  rw [hpb]
  exact ⟨hb, hchk⟩

/-- Variant of `outcome_pinnedBatchCheckWeakM_of_trace_subset` starting from
`Profile.verifyBytesPinnedWeakOf G kb cb mb pb = true`. -/
theorem outcome_pinnedBatchCheckWeakM_of_verifyBytes_trace_subset (G : ByteOracleFn)
    {l : Log ByteAns} {tr : OracleTrace}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {P : Profile} {k : Key} {S : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {kb cb mb pb : ByteArray}
    (hk : decodeKey kb = some k) (hkey : keyOk k = true)
    (hbounds : programKeyBoundsOk kb = true) (hS : k.toPinnedSystem = some S)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : kb.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hros : BatchRosHookG G (fun _ => 0) k S (readSystem (ofBytes kb.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val (pinnedBatchOf pb))
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hweak : P.verifyBytesPinnedWeakOf G kb cb mb pb = true) :
    Outcome (pinnedBatchCheckWeakM P k S (pinnedBatchOf pb)) l true l := by
  obtain ⟨ha, hchk⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hk hS hweak
  exact outcome_pinnedBatchCheckWeakM_of_trace_subset G hk hkey hbounds hS ha hma hacc hkb hpb hros
    hsub hlogged hG hchk

/-- `programKeyBoundsOk` on `encodeKey (keyWith k₀ d)` follows from `tensorKeyOk sys 3`. -/
theorem programKeyBoundsOk_encodeKey_keyWith {k₀ : Key}
    {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e))
    (hsys : ∀ e, (keyWith k₀ e).toPinnedSystem = some (sys.withFixedCommit e))
    (htb : tensorKeyOk sys 3 = true) (d : Digest) :
    programKeyBoundsOk (encodeKey (keyWith k₀ d)) = true := by
  simp only [programKeyBoundsOk, hdec d, hsys d]
  exact htb

/-- `fixedCheckWeakM` accepts without fresh queries from an `aggrVerifyChildBytesG` child trace
contained in `tr`, extending a setup prefix `l₀ <+: l`. -/
theorem outcome_fixedCheckWeakM_of_trace_subset (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e))
    (hsys : ∀ e, (keyWith k₀ e).toPinnedSystem = some (sys.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {d : Digest}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    {vk cb mb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hvk : vk = encodeKey (keyWith k₀ d)) (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (hkey : keyOk (keyWith k₀ d) = true) (htb : tensorKeyOk sys 3 = true)
    (hma : P.multiArity = false)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes vk.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hkb : vk.size < 2 ^ 40) (hpb : pb.size < 2 ^ 40)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith k₀ d) (sys.withFixedCommit d)
      (readSystem (ofBytes vk.data.toList)).val
      (readBatchProof 1 (ofBytes pb.data.toList)).val (pinnedBatchOf pb))
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes vk.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hweak : P.verifyBytesPinnedWeakOf G vk cb mb pb = true) :
    Outcome (fixedCheckWeakM P k₀ sys T att) l true l := by
  have hk : decodeKey vk = some (keyWith k₀ d) := by rw [hvk]; exact hdec d
  have hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d) := hsys d
  have hbounds : programKeyBoundsOk vk = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdec hsys htb d
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hk hS hweak
  have hc := (aggrVerifyChildBytesGWithLog_tracks kind ixvmVkDigest selfVkDigest
    (ofBytes vk.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList)).consistent G
  have hcov := subset_map_fst_iff.mp
    (aggrVerifyChildBytesGWithLog_covers_of_childAccepted G hk hkey hbounds hS ha hma hacc hkb hpb
      hros)
  exact fixedCheckWeakM_complete_of_logged hdec hsys hsetup hpre hd hatt hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x (hatt ▸ hx)
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    (hvk ▸ hweak)

/-- `fixedCheckWeakM` accepts without fresh queries from a fixed-key leaf
`verifyBatchWithFloorG G 1` + `RunG` trace contained in `tr`, extending `l₀ <+: l`. -/
theorem outcome_fixedCheckWeakM_of_fixedTrace_subset (G : ByteOracleFn)
    {P : Profile} {k₀ : Key} {sys : Cryptix.CertiFRI.Stark.System Goldilocks Digest}
    {T : FixedTrace Goldilocks}
    (hdec : ∀ e, decodeKey (encodeKey (keyWith k₀ e)) = some (keyWith k₀ e))
    (hsys : ∀ e, (keyWith k₀ e).toPinnedSystem = some (sys.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {d : Digest}
    {vk cb mb pb : ByteArray} {att : Digest × PinnedBatch}
    (hsetup : Outcome (keygenRoot sys T) l₀ d l₀) (hpre : l₀ <+: l)
    (hvk : vk = encodeKey (keyWith k₀ d)) (hd : att.1 = d) (hatt : att.2 = pinnedBatchOf pb)
    (r : WireBridgeG.FixedChild.RunG G vk cb pb)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys vk)
      (WireBridge.FixedChild.proof pb)).ok = 1)
    (hkey : keyOk (keyWith k₀ d) = true) (htb : tensorKeyOk sys 3 = true)
    (hma : P.multiArity = false)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith k₀ d) (sys.withFixedCommit d)
      (WireBridge.FixedChild.sys vk) (WireBridge.FixedChild.proof pb) (pinnedBatchOf pb))
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys vk)
      (WireBridge.FixedChild.proof pb)).2, e ∈ tr)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hweak : P.verifyBytesPinnedWeakOf G vk cb mb pb = true) :
    Outcome (fixedCheckWeakM P k₀ sys T att) l true l := by
  have hk : decodeKey vk = some (keyWith k₀ d) := by rw [hvk]; exact hdec d
  have hS : (keyWith k₀ d).toPinnedSystem = some (sys.withFixedCommit d) := hsys d
  have hbounds : programKeyBoundsOk vk = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdec hsys htb d
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hk hS hweak
  have hc := (verifyBatchWithFloorGWithLog_tracks 1 (WireBridge.FixedChild.sys vk)
    (WireBridge.FixedChild.proof pb)).consistent G
  have hcov := subset_map_fst_iff.mp
    (verifyBatchWithFloorGWithLog_covers_of_fixedAccepted G r hok hk hkey hbounds hS ha hma hros)
  exact fixedCheckWeakM_complete_of_logged hdec hsys hsetup hpre hd hatt hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x (hatt ▸ hx)
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    (hvk ▸ hweak)

/-- **End-to-end aggregation-child acceptance in `twoKeyEntryRecSystemWeakM`:** given a setup log
`l₀ <+: l` from `twoKeySetup`, a child node `c` keyed to `encodeKey (keyWith kA k.1)`, an accepting
`aggrVerifyChildBytesG G kind` call whose trace is included in a logged trace `tr`, key checks,
40-bit size bounds, `BatchRosHookG`, weak verification, policy, and entry-claim acceptance,
`twoKeyEntryRecSystemWeakM` accepts `c` from `l` without making fresh queries. -/
theorem twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace (G : ByteOracleFn)
    {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecA : ∀ e, decodeKey (encodeKey (keyWith kA e)) = some (keyWith kA e))
    (hsysA : ∀ e, (keyWith kA e).toPinnedSystem = some (sysA.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvk : c.1 = encodeKey (keyWith kA k.1))
    (hkeyA : keyOk (keyWith kA k.1) = true) (htbA : tensorKeyOk sysA 3 = true)
    (hmaA : PA.multiArity = false)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith kA k.1) (sysA.withFixedCommit k.1)
      (readSystem (ofBytes c.1.data.toList)).val
      (readBatchProof 1 (ofBytes c.2.2.data.toList)).val (pinnedBatchOf c.2.2))
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hweak : PA.verifyBytesPinnedWeakOf G c.1 c.2.1 (msgsOf c.2.2) c.2.2 = true)
    (hpol : batchPolicyOk kA (msgsOf c.2.2) c.2.2 = true)
    (hentry : entryClaimOk idxA c = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kA k.1) := by rw [hvk]; exact hdecA k.1
  have hSc : (keyWith kA k.1).toPinnedSystem = some (sysA.withFixedCommit k.1) := hsysA k.1
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdecA hsysA htbA k.1
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hkc hSc hweak
  have hc := (aggrVerifyChildBytesGWithLog_tracks kind ixvmVkDigest selfVkDigest
    (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).consistent G
  have hcov := subset_map_fst_iff.mp
    (aggrVerifyChildBytesGWithLog_covers_of_childAccepted G hkc hkeyA hbounds hSc ha hmaA hacc
      hkb hpb hros)
  exact twoKeyEntryRecSystemWeakM_complete_of_aggr_logged hdecA hsysA hsetup hpre hvk hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    hweak hpol hentry

/-- **End-to-end IxVM-child acceptance in `twoKeyEntryRecSystemWeakM`** (via
`aggrVerifyChildBytesG G kind`): given `l₀ <+: l` from `twoKeySetup`, an `IsVmNode` child `c` keyed
to `encodeKey (keyWith kV k.2)`, an accepting `aggrVerifyChildBytesG G kind` call whose trace is
included in a logged trace `tr`, key checks, 40-bit size bounds, `BatchRosHookG`, weak
verification, and policy, `twoKeyEntryRecSystemWeakM` accepts `c` from `l` without fresh queries. -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_of_trace (G : ByteOracleFn)
    {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    {kind : Nat} {ixvmVkDigest selfVkDigest : Digest32Words}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (hkeyV : keyOk (keyWith kV k.2) = true) (htbV : tensorKeyOk sysV 3 = true)
    (hmaV : PV.multiArity = false)
    (hkb : c.1.size < 2 ^ 40) (hpb : c.2.2.size < 2 ^ 40)
    (hacc : aggrVerifyChildBytesG G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList) = 1)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith kV k.2) (sysV.withFixedCommit k.2)
      (readSystem (ofBytes c.1.data.toList)).val
      (readBatchProof 1 (ofBytes c.2.2.data.toList)).val (pinnedBatchOf c.2.2))
    (hsub : ∀ e ∈ (aggrVerifyChildBytesGWithLog G kind ixvmVkDigest selfVkDigest
      (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).2,
      e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hweak : PV.verifyBytesPinnedWeakOf G c.1 c.2.1 (msgsOf c.2.2) c.2.2 = true)
    (hpol : batchPolicyOk kV (msgsOf c.2.2) c.2.2 = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  have hSc : (keyWith kV k.2).toPinnedSystem = some (sysV.withFixedCommit k.2) := hsysV k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdecV hsysV htbV k.2
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hkc hSc hweak
  have hc := (aggrVerifyChildBytesGWithLog_tracks kind ixvmVkDigest selfVkDigest
    (ofBytes c.1.data.toList) (ofBytes c.2.1.data.toList) (ofBytes c.2.2.data.toList)).consistent G
  have hcov := subset_map_fst_iff.mp
    (aggrVerifyChildBytesGWithLog_covers_of_childAccepted G hkc hkeyV hbounds hSc ha hmaV hacc
      hkb hpb hros)
  exact twoKeyEntryRecSystemWeakM_complete_of_vm_logged hdecV hsysV hsetup hpre hvm hvk hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    hweak hpol

/-- **Fixed-key IxVM-leaf acceptance in `twoKeyEntryRecSystemWeakM`** (via
`verifyBatchWithFloorG G 1` and `WireBridgeG.FixedChild.RunG`). -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_of_fixedTrace (G : ByteOracleFn)
    {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (r : WireBridgeG.FixedChild.RunG G c.1 c.2.1 c.2.2)
    (hok : (verifyBatchWithFloorG G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).ok = 1)
    (hkeyV : keyOk (keyWith kV k.2) = true) (htbV : tensorKeyOk sysV 3 = true)
    (hmaV : PV.multiArity = false)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith kV k.2) (sysV.withFixedCommit k.2)
      (WireBridge.FixedChild.sys c.1) (WireBridge.FixedChild.proof c.2.2) (pinnedBatchOf c.2.2))
    (hsub : ∀ e ∈ (verifyBatchWithFloorGWithLog G 1 (WireBridge.FixedChild.sys c.1)
      (WireBridge.FixedChild.proof c.2.2)).2, e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hweak : PV.verifyBytesPinnedWeakOf G c.1 c.2.1 (msgsOf c.2.2) c.2.2 = true)
    (hpol : batchPolicyOk kV (msgsOf c.2.2) c.2.2 = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  have hSc : (keyWith kV k.2).toPinnedSystem = some (sysV.withFixedCommit k.2) := hsysV k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdecV hsysV htbV k.2
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hkc hSc hweak
  have hc := (verifyBatchWithFloorGWithLog_tracks 1 (WireBridge.FixedChild.sys c.1)
    (WireBridge.FixedChild.proof c.2.2)).consistent G
  have hcov := subset_map_fst_iff.mp
    (verifyBatchWithFloorGWithLog_covers_of_fixedAccepted G r hok hkc hkeyV hbounds hSc ha hmaV
      hros)
  exact twoKeyEntryRecSystemWeakM_complete_of_vm_logged hdecV hsysV hsetup hpre hvm hvk hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    hweak hpol

/-- **Fixed-key IxVM-leaf acceptance in `twoKeyEntryRecSystemWeakM`** directly from `RunG` and
`runGTrace` (without requiring the outer `verifyBatchWithFloorG` wrapper). -/
theorem twoKeyEntryRecSystemWeakM_accepts_vm_of_runGTrace (G : ByteOracleFn)
    {PA PV : Profile} {kA kV : Key} {msgsOf : ByteArray → ByteArray}
    {sysA sysV : Cryptix.CertiFRI.Stark.System Goldilocks Digest} {TA TV : FixedTrace Goldilocks}
    {idxA : Nat}
    {children : Log ByteAns → ByteNode → List ByteNode}
    {calls : Log ByteAns → ByteNode → ByteNode → Log ByteAns}
    (hdecV : ∀ e, decodeKey (encodeKey (keyWith kV e)) = some (keyWith kV e))
    (hsysV : ∀ e, (keyWith kV e).toPinnedSystem = some (sysV.withFixedCommit e))
    {l₀ l : Log ByteAns} {tr : OracleTrace} {k : Digest × Digest} {c : ByteNode}
    (hsetup : Outcome (twoKeySetup sysA TA sysV TV) [] k l₀) (hpre : l₀ <+: l)
    (hvm : IsVmNode kA kV c) (hvk : c.1 = encodeKey (keyWith kV k.2))
    (r : WireBridgeG.FixedChild.RunG G c.1 c.2.1 c.2.2)
    (hkeyV : keyOk (keyWith kV k.2) = true) (htbV : tensorKeyOk sysV 3 = true)
    (hmaV : PV.multiArity = false)
    (hros : BatchRosHookG G (fun _ => 0) (keyWith kV k.2) (sysV.withFixedCommit k.2)
      (WireBridge.FixedChild.sys c.1) (WireBridge.FixedChild.proof c.2.2) (pinnedBatchOf c.2.2))
    (hsub : ∀ e ∈ runGTrace G c.1 c.2.2, e ∈ tr)
    (hG : ∀ x y, l.dlookup x = some y → G x = y)
    (hlogged : CallsLogged (oracleTraceToLog tr) l)
    (hweak : PV.verifyBytesPinnedWeakOf G c.1 c.2.1 (msgsOf c.2.2) c.2.2 = true)
    (hpol : batchPolicyOk kV (msgsOf c.2.2) c.2.2 = true) :
    Outcome ((twoKeyEntryRecSystemWeakM PA PV kA kV msgsOf sysA sysV TA TV idxA children calls
      ).verifier.verifyM c) l true l := by
  have hkc : decodeKey c.1 = some (keyWith kV k.2) := by rw [hvk]; exact hdecV k.2
  have hSc : (keyWith kV k.2).toPinnedSystem = some (sysV.withFixedCommit k.2) := hsysV k.2
  have hbounds : programKeyBoundsOk c.1 = true := by
    rw [hvk]; exact programKeyBoundsOk_encodeKey_keyWith hdecV hsysV htbV k.2
  obtain ⟨ha, -⟩ := pinnedBatch_of_verifyBytesPinnedWeakOf hkc hSc hweak
  have hc := traceConsistent_runGTrace G c.1 c.2.2
  have hcov := subset_map_fst_iff.mp
    (runG_covers_pinnedBatchCheckWeakQueries G r hkc hkeyV hbounds hSc ha hmaV hros)
  exact twoKeyEntryRecSystemWeakM_complete_of_vm_logged hdecV hsysV hsetup hpre hvm hvk hG
    (callsLogged_oracleTraceToLog_of_subset_of_agrees hc hG hsub hlogged)
    (fun x hx => by
      obtain ⟨y, hy⟩ := hcov x hx
      exact ⟨G x, dlookup_oracleTraceToLog_eq_some_of_mem hc hy⟩)
    hweak hpol

/-! ## Section 5: Axiom Audits -/

/-- info: 'Oracle.CallsLog.pcsCommitRowsAgreeG_of_rosAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLog.pcsCommitRowsAgreeG_of_rosAgree

/-- info: 'Oracle.CallsLog.aggrVerifyChildBytesGWithLog_covers_of_childAccepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLog.aggrVerifyChildBytesGWithLog_covers_of_childAccepted

/-- info: 'Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_aggr_of_trace

/-- info: 'Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Oracle.CallsLog.twoKeyEntryRecSystemWeakM_accepts_vm_of_trace

end Oracle.CallsLog
