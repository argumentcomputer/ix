import IxCCAiur.Compression.Oracle.CompressWrapPureG
import IxCCAiur.Compression.Oracle.CompressWrapCoreSpecG
import IxCCAiur.Compression.Oracle.Wb.MmcsG
import IxCCAiur.Compression.Oracle.Wb.AcceptG
import IxCCAiur.Compression.Oracle.Wb.StructG
import IxCCAiur.Compression.Oracle.Wb.EntryBuffersG
import IxCCAiur.Compression.WireBridge.PcsInput
import IxCCAiur.Compression.WireBridge.PcsCommit
import IxCCAiur.Compression.WireBridge.PcsCommitsAgree
import IxCCAiur.Compression.WireBridge.PcsQueriesAgree

/-! # Oracle-Parametric PCS Input, Commit, and Query-Agreement Bridges (`WireBridgeG.PcsInputCommit`)

Lifts every oracle-touching (hasher, MMCS, challenger, and `CompressWrapPureG`-mirror) declaration
of `WireBridge.PcsInput`, `WireBridge.PcsCommit`, and `WireBridge.PcsCommitsAgree` — together with
the matching oracle-parametric bridge for `WireBridge.PcsQueriesAgree` — from concrete Protocol `v6`
keyed BLAKE3 to an arbitrary byte-level oracle `G : CompressWrapPureG.ByteOracleFn`
(`Cryptix.CertiFRI.P3.DomainSep.KeyedInput → Cryptix.CertiFRI.P3.Digest`).

All hash-free definitions and lemmas (`PcsArgs`, `prepCount`, `batchCap`, `prepDepth`,
`batchHeights`, `batchDepth`, `batchLayoutOk`, `inputLayoutOk`, `openedBytesOk`, `pcsLayoutOk`,
`witnessBytesOk`, `pcsResults`, `WeightsAgree`, `PrepRows`, `pcsLevels`, `coords3`, `flatDims`,
`flatRows`, `widthsMatch_flat`, `rowsRel_flatten2`, `verifyQueryMulti_rows`, `queryRows_of_mirror`,
`queryLoop_rows`, `verifyOneQuery_rows`, `RowsFrom`, `peelRoundRows_rel`, `lrel_rowsRel_round`,
`widths_round`, `lrel_of_rowsAt`, etc.) are reused directly from `WireBridge.*` without duplication.

## Contents

1. **Transparent oracle-parametric predicates (`abbrev`):** `batchIndicesG`, `ChalAgreeG`,
   `PcsInputAgreeG`, `PcsQueriesAgreeG`, `PcsQueriesAgreeWG`, `PcsCommitsAgreeG`,
   `PcsCommitsAgreeWG`, `MirrorRosAgreeAtG`, `MirrorRosAgreeG`, and `PcsTailG`, stated directly over
   `WireBridgeG.Struct.PcsArgs.*G`, `WireBridgeG.v6InputMmcsOf`, `WireBridgeG.v6FriMmcsOf`, and
   `CertiFri` so sibling modules unify them definitionally.
2. **Input commitments (`WireBridge.PcsInput`):** `acceptsG_inputs`, `mirror_batchG`,
   `batch_prunedMmcsG`, pointwise `inputChecksG_of_checks`, and `pcsInputAgreeG_of_checks`.
3. **Commit-phase opening (`WireBridge.PcsCommit`):** `ext3HasherOf_eq_flatMap`,
   `prunedMmcs_ext3Of`, and `commitRound_prunedMmcsG`.
4. **Query and commit-phase agreement (`WireBridge.PcsQueriesAgree`, `WireBridge.PcsCommitsAgree`):**
   `verifyCommitMultiG_sibs`, `pcsFriVerifyG_counts`, `verifyCommitMultiG_rounds`,
   `acceptsG_queryLoop_commit`, pointwise `queriesOkG_of_rosAgree` and `commitChecksG_of_rosAgree`,
   `pcsQueriesAgreeWG_of_rosAgree`, `pcsCommitsAgreeWG_of_rosAgree`, and the `AcceptG.PcsRunOf G`
   closure (`pcsChallengesG_agree`, `pcsChallengesOf_weightsAgree`, `pcsRunOf_of_agree`,
   `pcsRunOf_of_agreeW`, `pcsTailG_of_agree`, `pcsTailG_of_agreeW`, `pcsRunOf_of_rosAgree`).
5. **Definitional compatibility & `keyedDigest` specialization** lemmas plus inline `#print axioms`
   guards on the headline theorems.
-/

set_option autoImplicit false

namespace WireBridgeG.PcsInputCommit

open StarkWire CompressWrapPure CompressWrapSpec CompressWrapPureG CompressWrapCoreSpecG WireBridge
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Section 1: Transparent Oracle-Parametric Predicates and Compatibility -/

/-- The mirror's query indices into input batch `b` under oracle `G`. -/
abbrev batchIndicesG (G : ByteOracleFn) (a : PcsArgs) (b : Nat) : BitListList :=
  if b < 3 then Struct.PcsArgs.indicesG G a
  else dropIndexBits (Struct.PcsArgs.indicesG G a) (a.logGmax - prepDepth a)

/-- Transparent oracle-parametric counterpart of `WireBridge.ChalAgree`: column, opening, and
folding challenges match those sampled by `pcsFriVerifyG G`, and query indices match the valid
`a.logGmax`-bit query indices of `pcsFriVerifyG G`. -/
abbrev ChalAgreeG (G : ByteOracleFn) (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) : Prop :=
  LRel ExtRel (extGlListToList (Struct.PcsArgs.colResG G a).vals) ch.schedule.colChallenges.toList ∧
    LRel ExtRel (extGlListToList (Struct.PcsArgs.openResG G a).vals)
      ch.schedule.openChallenges.toList ∧
    LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList ∧
    LRel (fun bits i => bitsToNum bits = i) (bitListListToList (Struct.PcsArgs.indicesG G a))
      ch.indices.toList ∧
    ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a)

/-- Oracle-parametric `WireBridge.PcsInputAgree`: at any challenges agreeing with `pcsFriVerifyG G`,
CertiFRI's `inputChecks (WireBridgeG.v6InputMmcsOf G)` passes. -/
abbrev PcsInputAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    inputChecks (WireBridgeG.v6InputMmcsOf G) params (claimShape claims)
      (claims.map (·.commitment)) proof.inputOpenings ch.indices = true

/-- Oracle-parametric `WireBridge.PcsQueriesAgree`: at any challenges agreeing with
`pcsFriVerifyG G`, every query passes CertiFRI's `checkQueryTensor`. -/
abbrev PcsQueriesAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- Oracle-parametric `WireBridge.PcsQueriesAgreeW`: at any challenges agreeing with
`pcsFriVerifyG G` whose schedule weights satisfy `WeightsAgree`, every query passes. -/
abbrev PcsQueriesAgreeWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch → WeightsAgree params claims ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- Oracle-parametric `WireBridge.PcsCommitsAgree`: at any challenges agreeing with
`pcsFriVerifyG G`, CertiFRI's `commitChecks (WireBridgeG.v6FriMmcsOf G)` passes. -/
abbrev PcsCommitsAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch →
    commitChecks (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

/-- Oracle-parametric `WireBridge.PcsCommitsAgreeW`: at any challenges agreeing with
`pcsFriVerifyG G` whose schedule weights satisfy `WeightsAgree`, CertiFRI's
`commitChecks (WireBridgeG.v6FriMmcsOf G)` passes. -/
abbrev PcsCommitsAgreeWG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch → WeightsAgree params claims ch →
    commitChecks (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

/-- Pointwise reduced-opening agreement at a single CertiFRI challenge tuple `ch` under oracle `G`
(the body of `WireBridge.MirrorRosAgree` lifted to `Struct.PcsArgs.*G`). -/
abbrev MirrorRosAgreeAtG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
      a.pinning a.z0).ok ≠ 0 →
  ∀ (b0 : RollBucket) (roRest : RollBucketList),
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) (Struct.PcsArgs.initBucketsG G a)
      (Struct.PcsArgs.colWeightsG G a) a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices
      a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt (Struct.PcsArgs.indicesG G a) t) a.logGmax a.logBlowup a.zeta
      a.pinning a.z0).rollBuckets
      = .cons b0 roRest →
    b0.ro = extGlOf ((queryRos params (claimShape claims) (pcsLevels params claims) ch.schedule
      (claimPoints claims) (claimValues claims) proof t (ch.indices.getD t 0)).getD 0 0) ∧
    RollRel a.logGmax (List.replicate (numRounds params (claimShape claims)) 1) roRest
      ((queryRos params (claimShape claims) (pcsLevels params claims) ch.schedule
        (claimPoints claims) (claimValues claims) proof t (ch.indices.getD t 0)).toList.drop 1) ∧
    (pointRefs params.logBlowup (claimShape claims)).zipIdx.all (fun (q, pointIdx) =>
      !((claimPoints claims).getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup (claimShape claims))
          (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)
          (ch.indices.getD t 0 >>>
            (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)) == 0)) = true

/-- Oracle-parametric `WireBridge.MirrorRosAgree`. -/
abbrev MirrorRosAgreeG (G : ByteOracleFn) (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgreeG G a ch → WeightsAgree params claims ch →
    MirrorRosAgreeAtG G a params claims proof ch

/-- Oracle-parametric `WireBridge.PcsTail`: the three non-PoW conjuncts of `AcceptG.PcsRunOf G` at
CertiFRI's own `AcceptG.pcsChallengesOf G`, conditioned on `ChalAgreeG`. -/
abbrev PcsTailG (G : ByteOracleFn) (a : PcsArgs) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) : Prop :=
  ChalAgreeG G a (AcceptG.pcsChallengesOf G s params claims proof) →
    inputChecks (WireBridgeG.v6InputMmcsOf G) params (claimShape claims)
        (claims.map (·.commitment)) proof.inputOpenings
        (AcceptG.pcsChallengesOf G s params claims proof).indices = true ∧
      (pcsResults params claims proof
        (AcceptG.pcsChallengesOf G s params claims proof)).all (·.ok) = true ∧
      commitChecks (WireBridgeG.v6FriMmcsOf G) params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims))
        (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
        (AcceptG.pcsChallengesOf G s params claims proof).indices
        ((pcsResults params claims proof
          (AcceptG.pcsChallengesOf G s params claims proof)).map (·.rows)) = true

theorem pcsQueriesAgreeG_toW {G : ByteOracleFn} {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (h : PcsQueriesAgreeG G a params claims proof) :
    PcsQueriesAgreeWG G a params claims proof :=
  fun ch hag _ => h ch hag

theorem pcsCommitsAgreeG_toW {G : ByteOracleFn} {a : PcsArgs} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (h : PcsCommitsAgreeG G a params claims proof) :
    PcsCommitsAgreeWG G a params claims proof :=
  fun ch hag _ => h ch hag

/-- Definitional agreement between `WireBridgeG.Struct.PcsArgs.AcceptsG` and
`WireBridgeG.EntryBuffers.pcsAcceptsG`. -/
theorem acceptsG_eq_pcsAcceptsG (G : ByteOracleFn) (a : PcsArgs) :
    Struct.PcsArgs.AcceptsG G a = EntryBuffers.pcsAcceptsG G a :=
  rfl

/-- Definitional agreement between `WireBridgeG.v6InputMmcsOf` and
`WireBridgeG.AcceptG.v6InputMmcsOf`. -/
theorem v6InputMmcsOf_eq_acceptG (G : ByteOracleFn) :
    WireBridgeG.v6InputMmcsOf G = AcceptG.v6InputMmcsOf G :=
  rfl

/-- Definitional agreement between `WireBridgeG.v6FriMmcsOf` and
`WireBridgeG.AcceptG.v6FriMmcsOf`. -/
theorem v6FriMmcsOf_eq_acceptG (G : ByteOracleFn) :
    WireBridgeG.v6FriMmcsOf G = AcceptG.v6FriMmcsOf G :=
  rfl

/-! ## Section 2: Unpacking `pcsFriVerifyG` and Input Commitments (`WireBridge.PcsInput`) -/

private theorem acceptsG_unfold (G : ByteOracleFn) {a : PcsArgs} (hok : Struct.PcsArgs.AcceptsG G a) :
    ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      PrepRows a.prepOpt io3 p ∧
      mmcsVerifyMultiG G a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boS1.openingProof a.logGmax = 1 ∧
      mmcsVerifyMultiG G a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boS2.openingProof a.logGmax = 1 ∧
      mmcsVerifyMultiG G a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boQ.openingProof a.logGmax = 1 ∧
      (∀ boP, io3 = .cons boP .nil →
        mmcsVerifyMultiG G a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits (Struct.PcsArgs.indicesG G a)
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 1) ∧
      (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues p).ok
        ≠ 0 ∧
      verifyCommitMultiG G a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
        (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues
          p).allRows (Struct.PcsArgs.indicesG G a) a.logGmax a.maxLogArity = 1 := by
  unfold Struct.PcsArgs.AcceptsG pcsFriVerifyG at hok
  dsimp only at hok
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → ¬ c ∧ t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact ⟨hc, h⟩
  have hok := (hstep (hstep (hstep (hstep (hstep hok).2).2).2).2).2
  generalize hcolEq : sampleExtNG G _ _ = colRes at hok
  have hcolA : Struct.PcsArgs.colResG G a = colRes := hcolEq
  have hok := (hstep hok).2
  generalize hopenEq : sampleExtNG G colRes.state _ = openRes at hok
  have hopenA : Struct.PcsArgs.openResG G a = openRes := by rw [← hopenEq, ← hcolA]; rfl
  have hok := (hstep hok).2
  generalize hbetaEq : pcsBetasG G openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at hok
  have hbetaA : Struct.PcsArgs.betaResG G a = betaRes := by rw [← hbetaEq, ← hopenA]
  have hok := (hstep hok).2
  generalize hqpwEq : pcsCheckWitnessG G _ a.opening.queryPowWitness a.queryPowBits = qpwRes at hok
  have hqpwA : Struct.PcsArgs.qpwResG G a = qpwRes := by rw [← hqpwEq, ← hbetaA]
  have hok := (hstep hok).2
  have hidxA : sampleQueryIndicesG G qpwRes.state a.numQueries a.logGmax =
      Struct.PcsArgs.indicesG G a := by
    rw [← hqpwA]
  rw [show sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
    (a.logBlowup + a.logFinalPolyLen) = a.logGmax from rfl] at hok
  have hok := (hstep (hstep hok).2).2
  rw [hidxA] at hok
  cases hio : a.opening.inputOpenings with
  | nil => rw [hio] at hok; cases hok
  | cons boS1 io1 =>
  cases io1 with
  | nil => rw [hio] at hok; cases hok
  | cons boS2 io2 =>
  cases io2 with
  | nil => rw [hio] at hok; cases hok
  | cons boQ io3 =>
  rw [hio] at hok
  dsimp only at hok
  obtain ⟨hs1, hok⟩ := hstep hok
  obtain ⟨hs2, hok⟩ := hstep hok
  obtain ⟨hsq, hok⟩ := hstep hok
  have hm1 := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa using hs1)
  have hm2 := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa using hs2)
  have hmq := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
    (by simpa using hsq)
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hok
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      refine ⟨boS1, boS2, boQ, .nil, .nil, rfl, ⟨rfl, rfl⟩, hm1, hm2, hmq,
        (fun _ h => nomatch h), ?_⟩
      unfold Struct.PcsArgs.queryLoopOnG Struct.PcsArgs.initBucketsG WireBridge.PcsArgs.heightInfos
        Struct.PcsArgs.colWeightsG Struct.PcsArgs.openWeightsG WireBridge.PcsArgs.heights
        WireBridge.PcsArgs.maxW WireBridge.PcsArgs.maxOpen
      rw [hcolA, hopenA, hbetaA, hpo]
      exact ⟨fun hz => by simp [hz] at hok, (hstep (hstep hok).2).2⟩
  | somePreprocessed round =>
    rw [hpo] at hok
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      obtain ⟨hsp, hok⟩ := hstep hok
      have hmp := (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left
        (by simpa using hsp)
      refine ⟨boS1, boS2, boQ, .cons boP .nil, boP.openedValues, rfl, ⟨boP, rfl, rfl⟩,
        hm1, hm2, hmq, (fun boP' h => by cases h; exact hmp), ?_⟩
      unfold Struct.PcsArgs.queryLoopOnG Struct.PcsArgs.initBucketsG WireBridge.PcsArgs.heightInfos
        Struct.PcsArgs.colWeightsG Struct.PcsArgs.openWeightsG WireBridge.PcsArgs.heights
        WireBridge.PcsArgs.maxW WireBridge.PcsArgs.maxOpen
      rw [hcolA, hopenA, hbetaA, hpo]
      exact ⟨fun hz => by simp [hz] at hok, (hstep hok).2⟩

/-- **The input openings of an accepted oracle-parametric mirror PCS check** (lifts
`WireBridge.accepts_inputs` to `Struct.PcsArgs.AcceptsG G` and `mmcsVerifyMultiG G`). -/
theorem acceptsG_inputs (G : ByteOracleFn) {a : PcsArgs} (h : Struct.PcsArgs.AcceptsG G a) :
    ∃ boS1 boS2 boQ io3,
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      mmcsVerifyMultiG G a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boS1.openingProof a.logGmax = 1 ∧
      mmcsVerifyMultiG G a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boS2.openingProof a.logGmax = 1 ∧
      mmcsVerifyMultiG G a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
        (Struct.PcsArgs.indicesG G a) boQ.openingProof a.logGmax = 1 ∧
      (a.prepOpt = .noPreprocessed → io3 = .nil) ∧
      (∀ r, a.prepOpt = .somePreprocessed r → ∃ boP, io3 = .cons boP .nil ∧
        mmcsVerifyMultiG G a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits (Struct.PcsArgs.indicesG G a)
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 1) := by
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, h1, h2, h3, h4, -, -⟩ := acceptsG_unfold G h
  refine ⟨boS1, boS2, boQ, io3, hio, h1, h2, h3, ?_, ?_⟩
  · intro hpo
    rw [hpo] at hprep
    exact hprep.1
  · intro r hpo
    rw [hpo] at hprep
    obtain ⟨boP, hboP, -⟩ := hprep
    exact ⟨boP, hboP, h4 boP hboP⟩

/-- Indexed lookup of an accepted input batch under oracle `G` (lifts `WireBridge.mirror_batch`). -/
theorem mirror_batchG (G : ByteOracleFn) {a : PcsArgs} (h : Struct.PcsArgs.AcceptsG G a) {b : Nat}
    (hb : b < 3 + prepCount a.prepOpt) :
    ∃ bo, (batchOpeningListToList a.opening.inputOpenings)[b]? = some bo ∧
      mmcsVerifyMultiG G (batchCap a b) bo.openedValues (batchHeights a b) (batchIndicesG G a b)
        bo.openingProof (batchDepth a b) = 1 := by
  obtain ⟨boS1, boS2, boQ, io3, hio, h1, h2, h3, -, hsp⟩ := acceptsG_inputs G h
  rw [hio]
  match b, hb with
  | 0, _ => exact ⟨boS1, by simp [batchOpeningListToList], h1⟩
  | 1, _ => exact ⟨boS2, by simp [batchOpeningListToList], h2⟩
  | 2, _ => exact ⟨boQ, by simp [batchOpeningListToList], h3⟩
  | b + 3, hb =>
    cases hpo : a.prepOpt with
    | noPreprocessed => rw [hpo] at hb; simp [prepCount] at hb
    | somePreprocessed r =>
      rw [hpo] at hb
      simp only [prepCount] at hb
      obtain ⟨boP, rfl, hP⟩ := hsp r hpo
      have hb0 : b = 0 := by omega
      subst hb0
      exact ⟨boP, by simp [batchOpeningListToList], hP⟩

/-- **One accepted input batch passes `prunedMmcs (v6HasherOf G)`** (lifts
`WireBridge.batch_prunedMmcs`). -/
theorem batch_prunedMmcsG (G : ByteOracleFn) {cap : DigestBytesList} {rows : U64List3}
    {lhs : NatList} {Ind : BitListList} {mproof : DigestBytesList} {L : Nat} {root : Digest}
    {dims : Array Dimensions} {chIdx : Array Nat} {nq k : Nat}
    {opened : Array (Array (Array Goldilocks))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root) (hl : HeightsRel lhs dims.toList) (hne : dims.size ≠ 0)
    (htop : Merkle.maxLogHeight dims.toList = L)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rows) opened.toList)
    (hwidths : ∀ r ∈ opened.toList, Merkle.widthsMatch dims.toList r.toList = true)
    (hbound : ∀ r ∈ opened.toList, 8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64)
    (hvIdx : ValidQueryIndices L Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rows lhs Ind mproof L = 1) :
    (prunedMmcs (WireBridgeG.v6HasherOf G)).verifyMultiBatch root dims
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) opened pp = true := by
  refine WireBridgeG.mmcsVerifyMultiG_prunedMmcs G hcap hl hne htop ?_ hrows hwidths hbound hvIdx
    hpp hok
  have heq : (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k).toList =
      chIdx.toList.map (· >>> k) := by
    subst hnq
    apply List.ext_getElem
    · simp
    · intro t h1 h2
      simp
  rw [heq]
  exact LRel.map_right (· >>> k) (fun _ _ h => h) hI

/-- Pointwise form of `pcsInputAgreeG_of_checks` for any query-index array matching
`Struct.PcsArgs.indicesG G a`. -/
theorem inputChecksG_of_checks (G : ByteOracleFn) {a : PcsArgs} (hacc : Struct.PcsArgs.AcceptsG G a)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    (hnq : params.numQueries = a.numQueries)
    (hlay : inputLayoutOk a params claims proof = true) (hbytes : openedBytesOk a.opening = true)
    {chIdx : Array Nat}
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (Struct.PcsArgs.indicesG G a)) chIdx.toList)
    (hval : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a)) :
    inputChecks (WireBridgeG.v6InputMmcsOf G) params (claimShape claims)
      (claims.map (·.commitment)) proof.inputOpenings chIdx = true := by
  simp only [inputLayoutOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hlay
  obtain ⟨⟨⟨hsz, hn⟩, hprep⟩, hbat⟩ := hlay
  unfold inputChecks
  simp only [List.all_eq_true, List.mem_range]
  intro b hb
  have hb' : b < claims.size := by simpa [claimShape] using hb
  have hbc := hbat b hb'
  rcases hc : claims[b]? with _ | c
  · simp [hc] at hbc
  rcases ho : proof.inputOpenings[b]? with _ | o
  · simp [hc, ho] at hbc
  simp only [hc, ho] at hbc
  have hcm : (claims.map (·.commitment))[b]? = some c.commitment := by simp [hc]
  simp only [hcm]
  obtain ⟨bo, hbo, hmok⟩ := mirror_batchG G hacc (b := b) (by omega)
  obtain ⟨o', ho', hrel⟩ := LRel.getElem?_some hF.2.2.1 hbo
  rw [Array.getElem?_toList, ho] at ho'
  cases ho'
  simp only [batchLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq,
    Array.all_eq_true_iff_forall_mem] at hbc
  obtain ⟨⟨⟨⟨hcap, hne⟩, hheights⟩, hdepth⟩, hrowsOk⟩ := hbc
  have hlen : chIdx.size = params.numQueries := by
    have := hidx.length_eq
    rw [length_bitListListToList, Struct.PcsArgs.indicesG,
      Struct.bitListListLen_sampleQueryIndicesG] at this
    simp only [Array.length_toList] at this
    omega
  have hshift : logMaxHeight params.logBlowup (claimShape claims) -
      Merkle.maxLogHeight (batchDims params.logBlowup ((claimShape claims).getD b [])).toList =
      a.logGmax - batchDepth a b := by
    rw [hn, hdepth]
  rw [hshift]
  have hrows : LRel RowsRel (u64List3ToList bo.openedValues) o.openedValues.toList := by
    have hbm : bo ∈ batchOpeningListToList a.opening.inputOpenings := List.mem_of_getElem? hbo
    simp only [openedBytesOk, List.all_eq_true] at hbytes
    exact LRel.imp_mem hrel.1 fun q r hq hqr => rowsRel_of_words2Rel
      (fun w hw x hx => validU64Bytes_of_wordBytesOk (hbytes bo hbm q hq w hw x hx)) hqr
  have hI : LRel (fun bits i => bitsToNum bits = i >>> (a.logGmax - batchDepth a b))
      (bitListListToList (batchIndicesG G a b)) chIdx.toList := by
    by_cases hb3 : b < 3
    · simp only [batchIndicesG, batchDepth, hb3, ↓reduceIte, Nat.sub_self, Nat.shiftRight_zero]
      exact hidx
    · simp only [batchIndicesG, batchDepth, hb3, ↓reduceIte]
      exact lrel_dropIndexBits _ _ _ hval hidx
  have hvIdx : ValidQueryIndices (batchDepth a b) (batchIndicesG G a b) := by
    by_cases hb3 : b < 3
    · simp only [batchIndicesG, batchDepth, hb3, ↓reduceIte]
      exact hval
    · simp only [batchIndicesG, batchDepth, hb3, ↓reduceIte]
      have := dropIndexBits_valid (a.logGmax - prepDepth a) (Struct.PcsArgs.indicesG G a) hval
      rwa [show a.logGmax - (a.logGmax - prepDepth a) = prepDepth a by omega] at this
  split
  · rename_i root opening hr hop
    have h2 : proof.inputOpenings[b]? = some opening := hop
    rw [ho] at h2
    cases h2
    cases hr
    exact batch_prunedMmcsG G hcap hheights.symm hne hdepth hI hlen hrows
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).1)
      (fun r hr => (hrowsOk r (Array.mem_toList_iff.mp hr)).2) hvIdx hrel.2 hmok
  · rename_i hnot
    exact absurd ho (hnot _ _ rfl)

/-- **`PcsInputAgreeG` from an accepted oracle-parametric mirror PCS check** (lifts
`WireBridge.pcsInputAgree_of_checks` to arbitrary `G`). -/
theorem pcsInputAgreeG_of_checks (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hF : FriRel a.opening proof) (hnq : params.numQueries = a.numQueries)
    (hlay : inputLayoutOk a params claims proof = true) (hbytes : openedBytesOk a.opening = true) :
    PcsInputAgreeG G a params claims proof :=
  fun _ hag => inputChecksG_of_checks G hacc hF hnq hlay hbytes hag.2.2.2.1 hag.2.2.2.2

/-! ## Section 3: One Commit-Phase Opening (`WireBridge.PcsCommit`) -/

/-- `ByteOracle.ext3HasherOf sep G` hashes flattened cubic-extension rows via
`ByteOracle.baseHasherOf sep G` and shares its node compression (lifts
`WireBridge.ext3HasherSep_eq_flatMap`). -/
theorem ext3HasherOf_eq_flatMap (sep : DomainSep) (G : ByteOracleFn) :
    ByteOracle.ext3HasherOf sep G =
      ⟨fun xs => (ByteOracle.baseHasherOf sep G).hashRows
          (xs.flatMap fun e => #[e.c0, e.c1, e.c2]),
        (ByteOracle.baseHasherOf sep G).compress⟩ := by
  have hrows : (ByteOracle.ext3HasherOf sep G).hashRows =
      fun xs => (ByteOracle.baseHasherOf sep G).hashRows
        (xs.flatMap fun e => #[e.c0, e.c1, e.c2]) := by
    funext xs
    have h := CompressWrapCoreSpecG.hashRows_flatOf sep G xs.toList
    rw [Array.toArray_toList] at h
    rw [h]
    congr 1
    apply Array.toList_inj.mp
    simp [coords3, Array.toList_flatMap]
  cases hE : ByteOracle.ext3HasherOf sep G with
  | mk hr cp =>
    rw [hE] at hrows
    simp only at hrows
    subst hrows
    have hc : cp = (ByteOracle.baseHasherOf sep G).compress := by
      have : (ByteOracle.ext3HasherOf sep G).compress =
          (ByteOracle.baseHasherOf sep G).compress := rfl
      rw [hE] at this
      exact this
    rw [hc]

/-- **CertiFRI's pruned check of extension rows is its pruned check of the flattened rows** under
arbitrary `sep` and `G` (lifts `WireBridge.prunedMmcs_ext3`). -/
theorem prunedMmcs_ext3Of (sep : DomainSep) (G : ByteOracleFn) (root : Digest)
    (dims : Array Dimensions) (idxs : Array Nat)
    (opened : Array (Array (Array GoldilocksExt3))) (pp : PrunedPaths Digest) :
    (prunedMmcs (ByteOracle.ext3HasherOf sep G)).verifyMultiBatch root dims idxs opened pp =
      (prunedMmcs (ByteOracle.baseHasherOf sep G)).verifyMultiBatch root
        (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp := by
  have hdims : dims.map (Exec.scaleWidth 3) = (flatDims dims.toList).toArray := by
    apply Array.toList_inj.mp
    simp [flatDims, Exec.scaleWidth, Nat.mul_comm]
  have hrowsEq : (opened.map fun r => r.map fun row => row.flatMap fun e => #[e.c0, e.c1, e.c2]) =
      opened.map fun r => (flatRows r.toList).toArray := by
    apply Array.toList_inj.mp
    simp only [Array.toList_map, flatRows]
    apply List.map_congr_left
    intro a _
    apply Array.toList_inj.mp
    simp [Encoding.flatten3]
  have hr : restorePaths (ByteOracle.ext3HasherOf sep G) dims idxs opened pp =
      restorePaths (ByteOracle.baseHasherOf sep G) (flatDims dims.toList).toArray idxs
        (opened.map fun r => (flatRows r.toList).toArray) pp := by
    rw [ext3HasherOf_eq_flatMap, Exec.Stark.restorePaths_flatMap (w := 3), hdims, hrowsEq]
  unfold prunedMmcs
  dsimp only
  rw [hr]
  cases restorePaths (ByteOracle.baseHasherOf sep G) (flatDims dims.toList).toArray idxs
    (opened.map fun r => (flatRows r.toList).toArray) pp with
  | none => rfl
  | some paths =>
    dsimp only
    rw [CompressWrapCoreSpecG.verifyOpenings_ext3Of]

/-- **One commit-phase opening under arbitrary `G`** (lifts `WireBridge.commitRound_prunedMmcs` to
`mmcsVerifyMultiG G` and `WireBridgeG.v6FriMmcsOf G`). -/
theorem commitRound_prunedMmcsG (G : ByteOracleFn) {cap : DigestBytesList} {rr : U64List3}
    {lh : Nat} {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr) (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨2, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMultiG G cap rr (.cons lh .nil) Ind mproof lh = 1) :
    (WireBridgeG.v6FriMmcsOf G).verifyMultiBatch root #[⟨2, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true := by
  show (prunedMmcs (ByteOracle.ext3HasherOf .v6Batch G)).verifyMultiBatch root #[⟨2, lh⟩] _ rows pp
    = true
  rw [prunedMmcs_ext3Of]
  have hfd : (flatDims (#[⟨2, lh⟩] : Array Dimensions).toList).toArray = #[⟨6, lh⟩] := by
    simp [flatDims]
  rw [hfd]
  have hwid' : ∀ r ∈ (rows.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (#[⟨6, lh⟩] : Array Dimensions).toList r.toList = true ∧
        8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hw := hwid r0 hr0
    have hwf := (widthsMatch_flat [⟨2, lh⟩] r0.toList).trans hw
    simp only [flatDims, List.map_cons, List.map_nil] at hwf
    refine ⟨by simpa using hwf, ?_⟩
    rcases hrl : flatRows r0.toList with _ | ⟨row, _ | ⟨_, _⟩⟩ <;> rw [hrl] at hwf
    · simp [Merkle.widthsMatch] at hwf
    · simp [Merkle.widthsMatch] at hwf ⊢; omega
    · simp [Merkle.widthsMatch] at hwf
  exact batch_prunedMmcsG G hcap (by simp [HeightsRel, natListToList]) (by simp)
    (by simp [Merkle.maxLogHeight]) hI hnq hrows (fun r hr => (hwid' r hr).1)
    (fun r hr => (hwid' r hr).2) hvIdx hpp hok

/-! ## Section 4: Commit-Phase Rounds, Queries, and `PcsRunOf`
(`WireBridge.PcsQueriesAgree`, `WireBridge.PcsCommitsAgree`) -/

/-- Every step accepted by `verifyCommitMultiG G` has one sibling row per query index (lifts
`WireBridge.verifyCommitMulti_sibs`). -/
theorem verifyCommitMultiG_sibs (G : ByteOracleFn) : ∀ (steps : CommitPhaseMultiStepList)
    (comms : MerkleCapList) (rows : U64List3) (indices : BitListList) (logCur maxLogArity : Nat),
    verifyCommitMultiG G steps comms rows indices logCur maxLogArity = 1 →
    ∀ st ∈ commitStepListToList steps, extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _ => by simp [commitStepListToList]
  | .cons _ _, .nil, _, _, _, _, h => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, rows, indices, logCur, mla, h => by
    intro st' hst'
    simp only [verifyCommitMultiG] at h
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) || decide (logCur < st.logArity))
      = true
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : ((peelRoundRows rows).ok == 0) = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows rows).roundRows
        (.cons (logCur - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (logCur - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [commitStepListToList, List.mem_cons] at hst'
    rcases hst' with rfl | hst'
    · simpa using h2
    · rw [verifyCommitMultiG_sibs G srest crest _ _ _ _ h st' hst', bitListListLen_dropIndexBits]

/-- **The query loop and commit phase of an accepted `pcsFriVerifyG G`** (lifts
`WireBridge.accepts_queryLoop_commit`). -/
theorem acceptsG_queryLoop_commit (G : ByteOracleFn) {a : PcsArgs}
    (hok : Struct.PcsArgs.AcceptsG G a) :
    ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      PrepRows a.prepOpt io3 p ∧
      (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues p).ok
        ≠ 0 ∧
      verifyCommitMultiG G a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
        (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues
          p).allRows (Struct.PcsArgs.indicesG G a) a.logGmax a.maxLogArity = 1 := by
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, -, -, -, -, hloop, hcomm⟩ := acceptsG_unfold G hok
  exact ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop, hcomm⟩

/-- **The counts of an accepted `pcsFriVerifyG G`**: every input batch has rows for `numQueries`
queries, and every commit-phase step has `numQueries` sibling rows (lifts
`WireBridge.pcsFriVerify_counts`). -/
theorem pcsFriVerifyG_counts (G : ByteOracleFn) {a : PcsArgs} (hok : Struct.PcsArgs.AcceptsG G a) :
    (∀ o ∈ batchOpeningListToList a.opening.inputOpenings, u64List3Len o.openedValues = a.numQueries)
      ∧ ∀ st ∈ commitStepListToList a.opening.commitPhaseOpenings,
        extGlListListLen st.siblingValues = a.numQueries := by
  obtain ⟨boS1, boS2, boQ, io3, _p, hio, hprep, h1, h2, h3, h4, -, hcomm⟩ := acceptsG_unfold G hok
  have hlen : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  refine ⟨?_, fun st hst => (verifyCommitMultiG_sibs G _ _ _ _ _ _ hcomm st hst).trans hlen⟩
  intro o ho
  rw [hio] at ho
  simp only [batchOpeningListToList, List.mem_cons] at ho
  rcases ho with rfl | rfl | rfl | ho
  · exact (WireBridgeG.mmcsVerifyMultiG_len G (by rw [h1]; decide)).trans hlen
  · exact (WireBridgeG.mmcsVerifyMultiG_len G (by rw [h2]; decide)).trans hlen
  · exact (WireBridgeG.mmcsVerifyMultiG_len G (by rw [h3]; decide)).trans hlen
  · cases hpo : a.prepOpt with
    | noPreprocessed =>
      rw [hpo] at hprep
      rw [hprep.1] at ho
      cases ho
    | somePreprocessed _ =>
      rw [hpo] at hprep
      obtain ⟨boP, hboP, -⟩ := hprep
      rw [hboP] at ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      subst ho
      exact (WireBridgeG.mmcsVerifyMultiG_len G (by rw [h4 o hboP]; decide)).trans
        ((bitListListLen_dropIndexBits _ _).trans hlen)

/-- **The rounds of an accepted `verifyCommitMultiG G`** on a binary schedule (lifts
`WireBridge.verifyCommitMulti_rounds`). -/
theorem verifyCommitMultiG_rounds (G : ByteOracleFn) {proof : PcsProof} {n nq mla : Nat}
    {chIdx : Array Nat} (hnq : chIdx.size = nq)
    {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))} (hrc : rowsC.size = nq) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      (∀ st ∈ commitStepListToList steps, st.logArity = 1) →
      LRel (fun bits idx => bitsToNum bits = idx >>> i) (bitListListToList indices)
        chIdx.toList →
      ValidQueryIndices (n - i) indices →
      LRel (RowsFrom i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMultiG G steps comms allRows indices (n - i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          (WireBridgeG.v6FriMmcsOf G).verifyMultiBatch root #[⟨2, n - (i + k) - 1⟩]
            (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> (i + k + 1))
            (Array.ofFn (n := nq) fun t =>
              #[#[((rowsC.getD t.val []).getD (i + k) (0, 0)).1,
                ((rowsC.getD t.val []).getD (i + k) (0, 0)).2]])
            opening.openingProof = true
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMultiG] at h
  | .cons st srest, .cons c crest, allRows, indices, i, hst, hcap, hbin, hidx, hval, hrows, h,
      k, hk => by
    generalize hdo : proof.commitPhaseOpenings.toList.drop i = dos at hst
    generalize hdc : proof.commitPhaseCommits.toList.drop i = dcs at hcap
    cases dos with
    | nil => exact hst.elim
    | cons o os =>
    cases dcs with
    | nil => exact hcap.elim
    | cons root roots =>
    obtain ⟨hso, hst⟩ := hst
    obtain ⟨hcr, hcap⟩ := hcap
    have hla : st.logArity = 1 := hbin st (by simp [commitStepListToList])
    simp only [verifyCommitMultiG] at h
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) || decide (n - i < st.logArity))
      = true
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : ((peelRoundRows allRows).ok == 0) = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows
        (.cons (n - i - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (n - i - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    rw [hla] at h4 h
    have hpeel : (peelRoundRows allRows).ok ≠ 0 := by simpa using h3
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel i allRows rowsC.toList hrows hpeel
    have hmm : mmcsVerifyMultiG G c (peelRoundRows allRows).roundRows (.cons (n - i - 1) .nil)
        (dropIndexBits indices 1) st.openingProof (n - i - 1) = 1 :=
      (WireBridgeG.mmcsVerifyMultiG_zero_or_one G _ _ _ _ _ _).resolve_left (by simpa using h4)
    have hidx' := lrel_dropIndexBits_shift 1 i indices chIdx.toList hval hidx
    have hval' := dropIndexBits_valid 1 indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      exact commitRound_prunedMmcsG G hcr hidx' hnq (lrel_rowsRel_round hrc hround) widths_round
        hval' hso.2.2 hmm
    | succ k =>
      have hdo' : proof.commitPhaseOpenings.toList.drop (i + 1) = os := drop_succ_of _ i o os hdo
      have hdc' : proof.commitPhaseCommits.toList.drop (i + 1) = roots :=
        drop_succ_of _ i root roots hdc
      have ih := verifyCommitMultiG_rounds G hnq hrc srest crest (peelRoundRows allRows).remRows
        (dropIndexBits indices 1) (i + 1) (by rw [hdo']; exact hst) (by rw [hdc']; exact hcap)
        (fun st' h' => hbin st' (by simp [commitStepListToList, h'])) hidx'
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact hval') hrem
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact h) k
        (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih

/-- Pointwise oracle-parametric query-check agreement at a single challenge tuple `ch` (lifts the
body of `WireBridge.pcsQueriesAgreeW_of_rosAgree` without forcing a specific `ChalAgree` wrapper). -/
theorem queriesOkG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hF : FriRel a.opening proof) {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (Struct.PcsArgs.indicesG G a)) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a))
    (hin : inputChecks (WireBridgeG.v6InputMmcsOf G) params (claimShape claims)
      (claims.map (·.commitment)) proof.inputOpenings ch.indices = true)
    (hros : MirrorRosAgreeAtG G a params claims proof ch) :
    (pcsResults params claims proof ch).all (·.ok) = true := by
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
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  have hn32 : proofNumRounds a.opening + params.logBlowup ≤ 32 := by omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop⟩ := Struct.acceptsG_queryLoop G hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerifyG_counts G hacc
  obtain ⟨-, hcnt, hsteps⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList, hcnt]
  unfold pcsResults
  rw [Array.all_eq_true]
  intro t ht
  have ht' : t < params.numQueries := by simpa using ht
  rw [Array.getElem_ofFn]
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t
    (by omega)
  obtain ⟨hqb, hfin, b0, roRest, hrb, hb0h, hvq, hfinal⟩ := verifyOneQuery_spec hq
  have hz := finalizeBuckets_zeroAt _ _ _ _ _ _ _ _ hfin
  rw [hrb] at hz
  obtain ⟨h0, hroll, hdis⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
  have hbits : bitsAt (Struct.PcsArgs.indicesG G a) t =
      bitsOfNat (proofNumRounds a.opening + params.logBlowup) (ch.indices.getD t 0) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (Struct.PcsArgs.indicesG G a) ch.indices.toList hidx
      hval t (by omega), hgm, hlb]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hsib : LRel ExtListRel
      (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
      ((List.range (proofNumRounds a.opening)).map fun i => #[sibling proof i t]) := by
    rw [← hstepsLen, range_map_sibling]
    exact sibsAt_rel t _ _ hF.2.2.2.1 (fun st hst => (hsteps st hst).2)
      (fun st hst => by rw [hsibLen st hst]; omega)
  have hwid := Ix.Cert.MultiStark.widthsOk_of_inputChecks_prunedMmcs hin ht'
  simp only [hbits, hgm, ← hlb, hlfa, Nat.add_zero] at hvq hfinal
  simp only [hgm, ← hlb] at hb0h hroll
  rw [hRn] at hroll
  rw [← hlb] at hz
  exact checkQueryTensor_ok_of_mirror hn hn32 hlf (arities_of_foldScheduleOk hsch) hb0h h0 hroll
    hz hbet hsib hF.2.2.2.2.1 hvq hfinal hwid hdis

/-- **`PcsQueriesAgreeWG` from an accepted oracle-parametric mirror PCS check** (lifts
`WireBridge.pcsQueriesAgreeW_of_rosAgree` to arbitrary `G`). -/
theorem pcsQueriesAgreeWG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hF : FriRel a.opening proof) {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hin : PcsInputAgreeG G a params claims proof)
    (hros : MirrorRosAgreeG G a params claims proof) :
    PcsQueriesAgreeWG G a params claims proof :=
  fun ch hag hw => queriesOkG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hag.2.2.1 hag.2.2.2.1
    hag.2.2.2.2 (hin ch hag) (hros ch hag hw)

/-- Pointwise oracle-parametric commit-phase opening agreement at a single challenge tuple `ch`
(lifts the body of `WireBridge.pcsCommitsAgreeW_of_rosAgree`). -/
theorem commitChecksG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hF : FriRel a.opening proof) {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList (Struct.PcsArgs.betaResG G a).vals) ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i)
      (bitListListToList (Struct.PcsArgs.indicesG G a)) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax (Struct.PcsArgs.indicesG G a))
    (hros : MirrorRosAgreeAtG G a params claims proof ch) :
    commitChecks (WireBridgeG.v6FriMmcsOf G) params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true := by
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
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := EntryBuffers.pcsAcceptsG_spec G hacc
  have hn32 : proofNumRounds a.opening + params.logBlowup ≤ 32 := by omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop, hcomm⟩ := acceptsG_queryLoop_commit G hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerifyG_counts G hacc
  obtain ⟨-, hcnt, hsteps⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hlenIdx : bitListListLen (Struct.PcsArgs.indicesG G a) = a.numQueries :=
    Struct.bitListListLen_sampleQueryIndicesG G _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList, hcnt]
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
    a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop
  have hrowsRel : LRel (RowsFrom 0)
      (u64List3ToList (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues
        boQ.openedValues p).allRows) ((pcsResults params claims proof ch).map (·.rows)).toList := by
    unfold Struct.PcsArgs.queryLoopOnG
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
        (Struct.PcsArgs.initBucketsG G a) a.heightInfos (Struct.PcsArgs.colWeightsG G a) a.stage1
        a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
        (a.logBlowup + a.logFinalPolyLen) a.maxLogArity (Struct.PcsArgs.betaResG G a).vals
        a.opening.finalPoly a.pinning a.z0 a.prepOpt (Struct.PcsArgs.indicesG G a) _ _ _ _ _ hloop t
        (by omega)
      obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
      obtain ⟨h0, hroll, -⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
      have hbits : bitsAt (Struct.PcsArgs.indicesG G a) t =
          bitsOfNat (proofNumRounds a.opening + params.logBlowup) (ch.indices.getD t 0) := by
        rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) (Struct.PcsArgs.indicesG G a) ch.indices.toList
          hidx hval t (by omega), hgm, hlb]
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
  have hrc : ((pcsResults params claims proof ch).map (·.rows)).size = params.numQueries := by
    simp [pcsResults]
  have hci : ch.indices.size = params.numQueries := by
    rw [← Array.length_toList, hidxLen, hnq]
  have hcomm' : verifyCommitMultiG G a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
      (Struct.PcsArgs.queryLoopOnG G a boS1.openedValues boS2.openedValues boQ.openedValues
        p).allRows (Struct.PcsArgs.indicesG G a)
      (logMaxHeight params.logBlowup (claimShape claims) - 0) a.maxLogArity = 1 := by
    rw [Nat.sub_zero, hn, hlb, ← hgm]
    exact hcomm
  have hrounds := verifyCommitMultiG_rounds G (proof := proof)
    (n := logMaxHeight params.logBlowup (claimShape claims)) hci hrc
    a.opening.commitPhaseOpenings a.opening.commitPhaseCommits _ (Struct.PcsArgs.indicesG G a) 0
    (by rw [List.drop_zero]; exact hF.2.2.2.1) (by rw [List.drop_zero]; exact hF.1)
    (fun st hst => (hsteps st hst).1) (by simpa using hidx)
    (by rw [Nat.sub_zero, hn, hlb, ← hgm]; exact hval) hrowsRel hcomm'
  unfold commitChecks
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range, hRn, ← hcnt] at hi
  obtain ⟨root, op, h1, h2, h3⟩ := hrounds i hi
  rw [Nat.zero_add] at h1 h2 h3
  split
  · rename_i r o hr ho
    obtain rfl : r = root := Option.some.inj (hr.symm.trans h1)
    obtain rfl : o = op := Option.some.inj (ho.symm.trans h2)
    exact h3
  · rename_i hne
    exact (hne root op h1 h2).elim

/-- **`PcsCommitsAgreeWG` from an accepted oracle-parametric mirror PCS check** (lifts
`WireBridge.pcsCommitsAgreeW_of_rosAgree` to arbitrary `G`). -/
theorem pcsCommitsAgreeWG_of_rosAgree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hF : FriRel a.opening proof) {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hros : MirrorRosAgreeG G a params claims proof) :
    PcsCommitsAgreeWG G a params claims proof :=
  fun ch hag hw => commitChecksG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hag.2.2.1 hag.2.2.2.1
    hag.2.2.2.2 (hros ch hag hw)

/-- **The challenges of CertiFRI's PCS run under oracle `G` satisfy `WeightsAgree`** (lifts
`WireBridge.pcsChallenges_weightsAgree`). -/
theorem pcsChallengesOf_weightsAgree (G : ByteOracleFn) (s : Cryptix.CertiFRI.P3.ChallengerState)
    (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    WeightsAgree params claims (AcceptG.pcsChallengesOf G s params claims proof) :=
  ⟨rfl, rfl⟩

/-- **The challenges of an accepted `pcsFriVerifyG G` agree with `AcceptG.pcsChallengesOf G`**
(lifts `WireBridge.pcsChallenges_agree` via `EntryBuffers.pcsChallengesG_bridge`). -/
theorem pcsChallengesG_agree (G : ByteOracleFn) {a : PcsArgs}
    (hacc : Struct.PcsArgs.AcceptsG G a) {s : Cryptix.CertiFRI.P3.ChallengerState} {o : ByteList}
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
    (hbuf : pcsBufferOk s params claims proof = true) :
    (AcceptG.pcsChallengesOf G s params claims proof).powOk = true ∧
      ChalAgreeG G a (AcceptG.pcsChallengesOf G s params claims proof) := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hn, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hfp hma hsd hne
  obtain ⟨-, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hgm := logGmax_of_shape (logBlowup := a.logBlowup) hsch hf
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨hobs, hvne⟩, hW⟩, hO⟩ := hlay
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
  exact EntryBuffers.pcsChallengesG_bridge G hacc hrel hF hobs hvne hkc hko hR
    (by rw [hn, PcsArgs.logGmax, hgm]) hcb hqb hnq hcb32 hqb32
    (fun st hst => (hstepsB st hst).1) hwv hqv
    ((EntryBuffers.pcsBufferOk_eq_true_iff_G G s params claims proof).mp hbuf)

/-- Derive `PcsTailG` from the three unweighted agreement predicates. -/
theorem pcsTailG_of_agree {G : ByteOracleFn} {a : PcsArgs} {s : Cryptix.CertiFRI.P3.ChallengerState}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hin : PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeG G a params claims proof)
    (hc : PcsCommitsAgreeG G a params claims proof) :
    PcsTailG G a s params claims proof :=
  fun hag => ⟨hin _ hag, hq _ hag, hc _ hag⟩

/-- Derive `PcsTailG` from the input and weight-conditioned query/commit agreement predicates. -/
theorem pcsTailG_of_agreeW {G : ByteOracleFn} {a : PcsArgs} {s : Cryptix.CertiFRI.P3.ChallengerState}
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    (hin : PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeWG G a params claims proof)
    (hc : PcsCommitsAgreeWG G a params claims proof) :
    PcsTailG G a s params claims proof :=
  fun hag => ⟨hin _ hag, hq _ hag (pcsChallengesOf_weightsAgree G s params claims proof),
    hc _ hag (pcsChallengesOf_weightsAgree G s params claims proof)⟩

/-- Derive `AcceptG.PcsRunOf G` from `pcsFriVerifyG G` acceptance and the weight-conditioned
agreement predicates (lifts `WireBridge.pcsRun_of_agreeW`). -/
theorem pcsRunOf_of_agreeW (G : ByteOracleFn) {a : PcsArgs} (hacc : Struct.PcsArgs.AcceptsG G a)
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
    (hin : PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeWG G a params claims proof)
    (hc : PcsCommitsAgreeWG G a params claims proof) :
    AcceptG.PcsRunOf G s params claims proof := by
  obtain ⟨hpow, hag⟩ := pcsChallengesG_agree G hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32
    hqb32 hsd hne htc hlay hwb hbuf
  obtain ⟨hi, hq', hc'⟩ := pcsTailG_of_agreeW hin hq hc hag
  exact ⟨hpow, hi, hq', hc'⟩

/-- Derive `AcceptG.PcsRunOf G` from `pcsFriVerifyG G` acceptance and the unweighted agreement
predicates (lifts `WireBridge.pcsRun_of_agree`). -/
theorem pcsRunOf_of_agree (G : ByteOracleFn) {a : PcsArgs} (hacc : Struct.PcsArgs.AcceptsG G a)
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
    (hin : PcsInputAgreeG G a params claims proof)
    (hq : PcsQueriesAgreeG G a params claims proof)
    (hc : PcsCommitsAgreeG G a params claims proof) :
    AcceptG.PcsRunOf G s params claims proof :=
  pcsRunOf_of_agreeW G hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd hne htc hlay
    hwb hbuf hin (pcsQueriesAgreeG_toW hq) (pcsCommitsAgreeG_toW hc)

/-- **`AcceptG.PcsRunOf G` from an accepted `pcsFriVerifyG G`, given `PcsInputAgreeG` and
`MirrorRosAgreeG`** (lifts `WireBridge.pcsRun_of_rosAgree` to arbitrary `G`). -/
theorem pcsRunOf_of_rosAgree (G : ByteOracleFn) {a : PcsArgs} (hacc : Struct.PcsArgs.AcceptsG G a)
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
    (hin : PcsInputAgreeG G a params claims proof)
    (hros : MirrorRosAgreeG G a params claims proof) :
    AcceptG.PcsRunOf G s params claims proof :=
  pcsRunOf_of_agreeW G hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd hne htc hlay
    hwb hbuf hin (pcsQueriesAgreeWG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hin hros)
    (pcsCommitsAgreeWG_of_rosAgree G hacc hF hshape hlb hfp hnq hsd hros)

/-! ## Section 5: Specialization to Concrete `keyedDigest` -/

theorem batchIndicesG_keyedDigest (a : PcsArgs) (b : Nat) :
    batchIndicesG keyedDigest a b = batchIndices a b := by
  unfold batchIndicesG batchIndices
  rw [show Struct.PcsArgs.indicesG keyedDigest a = EntryBuffers.pcsIndicesG keyedDigest a from rfl,
    EntryBuffers.pcsIndicesG_keyedDigest]

theorem chalAgreeG_keyedDigest_iff (a : PcsArgs) (ch : TensorChallenges GoldilocksExt3) :
    ChalAgreeG keyedDigest a ch ↔ ChalAgree a ch := by
  have hc : Struct.PcsArgs.colResG keyedDigest a = a.colRes :=
    EntryBuffers.pcsColResG_keyedDigest a
  have ho : Struct.PcsArgs.openResG keyedDigest a = a.openRes :=
    EntryBuffers.pcsOpenResG_keyedDigest a
  have hb : Struct.PcsArgs.betaResG keyedDigest a = a.betaRes :=
    EntryBuffers.pcsBetaResG_keyedDigest a
  have hi : Struct.PcsArgs.indicesG keyedDigest a = a.indices :=
    EntryBuffers.pcsIndicesG_keyedDigest a
  unfold ChalAgreeG
  rw [hc, ho, hb, hi]
  exact ⟨fun ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun h => ⟨h.col, h.open_, h.betas, h.indices, h.valid⟩⟩

theorem pcsInputAgreeG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsInputAgreeG keyedDigest a params claims proof ↔ PcsInputAgree a params claims proof := by
  unfold PcsInputAgreeG PcsInputAgree
  show (∀ ch, ChalAgreeG keyedDigest a ch →
      inputChecks (prunedMmcs (WireBridgeG.v6HasherOf keyedDigest)) params (claimShape claims)
        (claims.map (·.commitment)) proof.inputOpenings ch.indices = true) ↔ _
  rw [WireBridgeG.v6HasherOf_keyedDigest]
  exact forall_congr' fun ch => imp_congr_left (chalAgreeG_keyedDigest_iff a ch)

theorem pcsQueriesAgreeWG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsQueriesAgreeWG keyedDigest a params claims proof ↔ PcsQueriesAgreeW a params claims proof := by
  unfold PcsQueriesAgreeWG PcsQueriesAgreeW
  exact forall_congr' fun ch => imp_congr_left (chalAgreeG_keyedDigest_iff a ch)

theorem pcsCommitsAgreeG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsCommitsAgreeG keyedDigest a params claims proof ↔ PcsCommitsAgree a params claims proof := by
  unfold PcsCommitsAgreeG PcsCommitsAgree
  show (∀ ch, ChalAgreeG keyedDigest a ch →
      commitChecks (prunedMmcs (WireBridgeG.v6Ext3HasherOf keyedDigest)) params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims))
        (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
        ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true) ↔ _
  rw [WireBridgeG.v6Ext3HasherOf_keyedDigest]
  exact forall_congr' fun ch => imp_congr_left (chalAgreeG_keyedDigest_iff a ch)

theorem pcsCommitsAgreeWG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    PcsCommitsAgreeWG keyedDigest a params claims proof ↔ PcsCommitsAgreeW a params claims proof := by
  unfold PcsCommitsAgreeWG PcsCommitsAgreeW
  show (∀ ch, ChalAgreeG keyedDigest a ch → WeightsAgree params claims ch →
      commitChecks (prunedMmcs (WireBridgeG.v6Ext3HasherOf keyedDigest)) params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims))
        (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
        ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true) ↔ _
  rw [WireBridgeG.v6Ext3HasherOf_keyedDigest]
  exact forall_congr' fun ch => imp_congr_left (chalAgreeG_keyedDigest_iff a ch)

theorem mirrorRosAgreeG_keyedDigest_iff (a : PcsArgs) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    MirrorRosAgreeG keyedDigest a params claims proof ↔ MirrorRosAgree a params claims proof := by
  have hc : Struct.PcsArgs.colWeightsG keyedDigest a = a.colWeights := by
    show CompressWrapPure.tensorWeights (EntryBuffers.pcsColResG keyedDigest a).vals a.maxW = _
    rw [EntryBuffers.pcsColResG_keyedDigest]; rfl
  have hi : Struct.PcsArgs.initBucketsG keyedDigest a = a.initBuckets := by
    show buildInitBuckets a.heights
      (CompressWrapPure.tensorWeights (EntryBuffers.pcsOpenResG keyedDigest a).vals a.maxOpen) = _
    rw [EntryBuffers.pcsOpenResG_keyedDigest]; rfl
  have hidx : Struct.PcsArgs.indicesG keyedDigest a = a.indices :=
    EntryBuffers.pcsIndicesG_keyedDigest a
  unfold MirrorRosAgreeG MirrorRosAgreeAtG MirrorRosAgree
  rw [hc, hi, hidx]
  exact forall_congr' fun ch => imp_congr_left (chalAgreeG_keyedDigest_iff a ch)

/-! ## Section 6: Axiom Checks -/

/-- info: 'WireBridgeG.PcsInputCommit.pcsInputAgreeG_of_checks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsInputAgreeG_of_checks

/-- info: 'WireBridgeG.PcsInputCommit.commitRound_prunedMmcsG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms commitRound_prunedMmcsG

/-- info: 'WireBridgeG.PcsInputCommit.pcsQueriesAgreeWG_of_rosAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsQueriesAgreeWG_of_rosAgree

/-- info: 'WireBridgeG.PcsInputCommit.pcsCommitsAgreeWG_of_rosAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsCommitsAgreeWG_of_rosAgree

/-- info: 'WireBridgeG.PcsInputCommit.pcsRunOf_of_rosAgree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pcsRunOf_of_rosAgree

end WireBridgeG.PcsInputCommit
