import IxCCAiur.Compression.WireBridge.PcsQueries

/-! # The mirror's queries one by one (`WireBridge.PcsQueryLoop`)

The mirror's `queryLoop` walks the query indices, the opened rows of every input batch and the
commit-phase siblings together, peeling one query off each at every step. `queryLoop_nth`
states what an accepted loop gives for query `t`: `verifyOneQuery` accepts on the `t`-th index
bits, the `t`-th rows of every batch and the `t`-th sibling row of every commit-phase step.

`verifyOneQuery_spec` then opens one accepted query: the four batch openings (`queryBuckets`)
and the finalization of their buckets accept, the first finalized bucket is at `logGmax`, and
the fold chain from it accepts and ends on the final polynomial's value.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## The `t`-th entry of the mirror's lists -/

/-- The `t`-th index bits (none past the end). -/
def bitsAt : BitListList → Nat → BitList
  | .nil, _ => .nil
  | .cons b _, 0 => b
  | .cons _ rest, t + 1 => bitsAt rest t

/-- The `t`-th query's rows of one batch (none past the end). -/
def rowsAt : U64List3 → Nat → U64ListList
  | .nil, _ => .nil
  | .cons r _, 0 => r
  | .cons _ rest, t + 1 => rowsAt rest t

/-- The `t`-th query's sibling row of one commit-phase step (none past the end). -/
def sibAt : ExtGlListList → Nat → ExtGlList
  | .nil, _ => .nil
  | .cons s _, 0 => s
  | .cons _ rest, t + 1 => sibAt rest t

/-- The `t`-th query's sibling rows, one per commit-phase step. -/
def sibsAt : OpenedRound → Nat → ExtGlListList
  | .nil, _ => .nil
  | .cons s rest, t => .cons (sibAt s t) (sibsAt rest t)

/-- The `t`-th query's fixed-trace rows: none without a fixed round. -/
def prepRowAt (prepOpt : PreprocessedOpt) (prows : U64List3) (t : Nat) : U64ListList :=
  match prepOpt with
  | .noPreprocessed => .nil
  | .somePreprocessed _ => rowsAt prows t

theorem peelStepSibs_spec : ∀ s : OpenedRound, (peelStepSibs s).ok ≠ 0 →
    (peelStepSibs s).qSibs = sibsAt s 0 ∧ ∀ t, sibsAt (peelStepSibs s).rem t = sibsAt s (t + 1)
  | .nil, _ => ⟨rfl, fun _ => rfl⟩
  | .cons sibs rest, h => by
    cases sibs with
    | nil => exact absurd rfl h
    | cons qSib sibsRest =>
      have ih := peelStepSibs_spec rest (by simpa [peelStepSibs] using h)
      refine ⟨?_, fun t => ?_⟩
      · simp only [peelStepSibs, sibsAt, sibAt, ih.1]
      · simp only [peelStepSibs, sibsAt, sibAt, ih.2 t]

/-! ## An accepted query loop, query by query -/

section Loop

variable (arities : NatList) (initBuckets : BucketList) (heightInfos : HeightInfoList)
  (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound)
  (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
  (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
  (pinning : Nat) (z0 : ExtGl)

/-- **Every query of an accepted query loop**, at its position: `verifyOneQuery` accepts the
`t`-th index bits with the `t`-th rows and sibling rows. -/
theorem queryLoop_nth :
    ∀ (prepOpt : PreprocessedOpt) (indices : BitListList) (s1rows s2rows qrows prows : U64List3)
      (stepSibs : OpenedRound),
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        maxLogArity betas finalPoly pinning z0).ok ≠ 0 →
      ∀ t, t < bitListListLen indices →
        (verifyOneQuery (bitsAt indices t) (rowsAt s1rows t) (rowsAt s2rows t) (rowsAt qrows t)
          (prepRowAt prepOpt prows t) (sibsAt stepSibs t) arities initBuckets heightInfos colWs
          stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
          maxLogArity betas finalPoly pinning z0).ok ≠ 0
  | _, .nil, _, _, _, _, _, _, t, ht => by simp [bitListListLen] at ht
  | prepOpt, .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, h, t, ht => by
    cases s1rows with
    | nil => simp [queryLoop] at h
    | cons rS1 s1rest =>
    cases s2rows with
    | nil => simp [queryLoop] at h
    | cons rS2 s2rest =>
    cases qrows with
    | nil => simp [queryLoop] at h
    | cons rQ qrest =>
    have hpeel : (peelStepSibs stepSibs).ok ≠ 0 := by
      intro hz; apply h
      cases prepOpt with
      | noPreprocessed => simp [queryLoop, hz]
      | somePreprocessed _ => cases prows <;> simp [queryLoop, hz]
    obtain ⟨hq0, hqs⟩ := peelStepSibs_spec stepSibs hpeel
    have hlen : bitListListLen (.cons idxBits irest) = bitListListLen irest + 1 := by
      simp only [bitListListLen]; omega
    rw [hlen] at ht
    cases prepOpt with
    | noPreprocessed =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hz]
      have ht' : (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hz]; split <;> rfl
      cases t with
      | zero => rw [hq0] at hq; exact hq
      | succ t =>
        have := queryLoop_nth .noPreprocessed irest s1rest s2rest qrest prows _ ht' t (by omega)
        rw [hqs t] at this
        exact this
    | somePreprocessed round =>
      cases prows with
      | nil => exfalso; apply h; simp [queryLoop]
      | cons rp rpr =>
        have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hz]
        have ht' : (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hz]; split <;> rfl
        cases t with
        | zero => rw [hq0] at hq; exact hq
        | succ t =>
          have := queryLoop_nth (.somePreprocessed round) irest s1rest s2rest qrest rpr _ ht' t
            (by omega)
          rw [hqs t] at this
          exact this

end Loop


/-! ## One accepted query -/

/-- The buckets of one query after the four batch openings of `verifyOneQuery` (the main trace
at two or three points, the lookup trace, the quotient, the fixed traces), stopping at the
first that rejects. -/
def queryBuckets (rowsS1 rowsS2 rowsQ rowsP : U64ListList) (initBuckets : BucketList)
    (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt)
    (prepIndices : OptIdxList) (logDegrees : NatList) (logBlowup pinning : Nat) : OpenBatchOut :=
  let b1 := if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
  if b1.ok == 0 then b1 else
  let b2 := openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs
  if b2.ok == 0 then b2 else
  let b3 := openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs
  if b3.ok == 0 then b3 else
  openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs pinning

/-- **One accepted query, opened**: the batch openings and the finalization of their buckets
accept, the first finalized bucket is at `logGmax`, and the fold chain from it through the
other buckets accepts and ends on the value of the final polynomial at the final point. -/
theorem verifyOneQuery_spec {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0) :
    (queryBuckets rowsS1 rowsS2 rowsQ rowsP initBuckets colWs stage1 stage2 qOpened prepOpt
      prepIndices logDegrees logBlowup pinning).ok ≠ 0 ∧
    (finalizeBuckets (queryBuckets rowsS1 rowsS2 rowsQ rowsP initBuckets colWs stage1 stage2
      qOpened prepOpt prepIndices logDegrees logBlowup pinning).buckets heightInfos idxBits logGmax
      logBlowup zeta pinning z0).ok ≠ 0 ∧
    ∃ (b0 : RollBucket) (roRest : RollBucketList),
      (finalizeBuckets (queryBuckets rowsS1 rowsS2 rowsQ rowsP initBuckets colWs stage1 stage2
        qOpened prepOpt prepIndices logDegrees logBlowup pinning).buckets heightInfos idxBits
        logGmax logBlowup zeta pinning z0).rollBuckets = .cons b0 roRest ∧
      b0.height = logGmax ∧
      (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
        maxLogArity).ok ≠ 0 ∧
      extEq (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
          maxLogArity).folded
        (evalFinalPoly finalPoly (glExpByBits (glTwoAdicGen logFinal)
          (bitListRevOnto (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest
            logFinal maxLogArity).remBits .nil))) = 1 := by
  unfold verifyOneQuery at h
  unfold queryBuckets
  dsimp only at h ⊢
  generalize (if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs) = b1 at h ⊢
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  rw [ite_eq_right (show ¬ (b1.ok == 0) = true by simpa using c1)] at h ⊢
  generalize openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h ⊢
  by_cases c2 : b2.ok = 0
  · simp [c2] at h
  rw [ite_eq_right (show ¬ (b2.ok == 0) = true by simpa using c2)] at h ⊢
  generalize openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h ⊢
  by_cases c3 : b3.ok = 0
  · simp [c3] at h
  rw [ite_eq_right (show ¬ (b3.ok == 0) = true by simpa using c3)] at h ⊢
  generalize openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs
    pinning = b4 at h ⊢
  by_cases c4 : b4.ok = 0
  · simp [c4] at h
  rw [ite_eq_right (show ¬ (b4.ok == 0) = true by simpa using c4)] at h
  generalize finalizeBuckets b4.buckets heightInfos idxBits logGmax logBlowup zeta pinning z0
    = fin at h ⊢
  by_cases c5 : fin.ok = 0
  · simp [c5] at h
  rw [ite_eq_right (show ¬ (fin.ok == 0) = true by simpa using c5)] at h
  refine ⟨c4, c5, ?_⟩
  cases hrb : fin.rollBuckets with
  | nil => simp [hrb] at h
  | cons b0 roRest =>
    simp only [hrb] at h
    by_cases c6 : b0.height = logGmax
    · rw [ite_eq_right (show ¬ (b0.height != logGmax) = true by simpa using c6)] at h
      by_cases c7 : (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
          maxLogArity).ok = 0
      · simp [c7] at h
      · rw [ite_eq_right (show ¬ ((verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax
            roRest logFinal maxLogArity).ok == 0) = true by simpa using c7)] at h
        refine ⟨b0, roRest, rfl, c6, c7, ?_⟩
        by_contra c8
        rw [ite_eq_right (show ¬ (extEq _ _ == 1) = true by simpa using c8)] at h
        exact h rfl
    · simp [c6] at h


/-! ## The query loop of an accepted PCS check -/

namespace PcsArgs

/-- The column weights. -/
def colWeights (a : PcsArgs) : ExtGlList := CompressWrapPure.tensorWeights a.colRes.vals a.maxW

/-- The opening weights. -/
def openWeights (a : PcsArgs) : ExtGlList := CompressWrapPure.tensorWeights a.openRes.vals a.maxOpen

/-- The distinct heights, tallest first. -/
def heights (a : PcsArgs) : NatList := collectHeightsDesc a.logDegrees a.logBlowup .nil

/-- The initial buckets: one per height, every opening weight remaining. -/
def initBuckets (a : PcsArgs) : BucketList := buildInitBuckets a.heights a.openWeights

/-- The point data of every height. -/
def heightInfos (a : PcsArgs) : HeightInfoList := buildHeightInfos a.heights a.logBlowup a.zeta

/-- The query loop of the mirror's PCS check, on the opened rows `s1 s2 q p` of the input
batches. -/
def queryLoopOn (a : PcsArgs) (s1 s2 q p : U64List3) : QueryLoopOut :=
  queryLoop a.indices s1 s2 q p (extractStepSibs a.opening.commitPhaseOpenings)
    (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets a.heightInfos a.colWeights
    a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.zeta a.logBlowup a.logGmax
    (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals a.opening.finalPoly a.pinning
    a.z0

end PcsArgs

/-- The opened rows of the fixed-trace batch that an accepted query loop reads: none without a
fixed round, else the rows of the one batch after the first three. -/
def PrepRows (prepOpt : PreprocessedOpt) (io3 : BatchMultiOpeningList) (p : U64List3) : Prop :=
  match prepOpt with
  | .noPreprocessed => io3 = .nil ∧ p = .nil
  | .somePreprocessed _ => ∃ boP, io3 = .cons boP .nil ∧ p = boP.openedValues

/-- **The query loop of an accepted PCS check**: the opening proof has the three trace batches
and, with a fixed round, one fixed batch, and the query loop on their rows accepts. -/
theorem accepts_queryLoop {a : PcsArgs} (hok : a.Accepts) :
    ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      PrepRows a.prepOpt io3 p ∧
      (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues p).ok ≠ 0 := by
  unfold PcsArgs.Accepts pcsFriVerify at hok
  dsimp only at hok
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact h
  have hok := hstep (hstep (hstep (hstep (hstep hok))))
  generalize hcolEq : sampleExtN _ _ = colRes at hok
  have hcolA : a.colRes = colRes := hcolEq
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at hok
  generalize hopenEq : sampleExtN colRes.state _ = openRes at hok
  have hopenA : a.openRes = openRes := by rw [← hopenEq, ← hcolA]; rfl
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at hok
  generalize hbetaEq : pcsBetas openRes.state.input a.opening.commitPhaseCommits
    a.opening.commitPowWitnesses a.commitPowBits = betaRes at hok
  have hbetaA : a.betaRes = betaRes := by rw [← hbetaEq, ← hopenA]; rfl
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
  generalize hqpwEq : pcsCheckWitness _ a.opening.queryPowWitness a.queryPowBits = qpwRes at hok
  have hqpwA : a.qpwRes = qpwRes := by rw [← hqpwEq, ← hbetaA]; rfl
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
  have hidxA : a.indices = sampleQueryIndices qpwRes.state a.numQueries a.logGmax := by
    rw [← hqpwA]; rfl
  rw [show sumNatList (extractStepArities a.opening.commitPhaseOpenings) +
    (a.logBlowup + a.logFinalPolyLen) = a.logGmax from rfl] at hok
  by_cases hgm : a.logGmax ≥ 33
  · rw [ite_eq_left hgm] at hok; cases hok
  rw [ite_eq_right hgm] at hok
  by_cases hhf : heightsFit a.logDegrees a.logBlowup a.logGmax = 0
  · simp [hhf] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at hok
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
  refine ⟨boS1, boS2, boQ, io3, ?_⟩
  by_cases hs1 : mmcsVerifyMulti a.s1c boS1.openedValues (heightsAll a.logDegrees a.logBlowup)
      (sampleQueryIndices qpwRes.state a.numQueries a.logGmax) boS1.openingProof a.logGmax = 0
  · simp [hs1] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
  by_cases hs2 : mmcsVerifyMulti a.s2c boS2.openedValues (heightsAll a.logDegrees a.logBlowup)
      (sampleQueryIndices qpwRes.state a.numQueries a.logGmax) boS2.openingProof a.logGmax = 0
  · simp [hs2] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
  by_cases hsq : mmcsVerifyMulti a.qc boQ.openedValues (heightsAll a.logDegrees a.logBlowup)
      (sampleQueryIndices qpwRes.state a.numQueries a.logGmax) boQ.openingProof a.logGmax = 0
  · simp [hsq] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at hok
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hok
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      refine ⟨.nil, rfl, ⟨rfl, rfl⟩, ?_⟩
      unfold PcsArgs.queryLoopOn PcsArgs.initBuckets PcsArgs.heightInfos PcsArgs.colWeights
        PcsArgs.openWeights PcsArgs.heights PcsArgs.maxW PcsArgs.maxOpen
      rw [hidxA, hcolA, hopenA, hbetaA, hpo]
      intro hz
      simp [hz] at hok
  | somePreprocessed round =>
    rw [hpo] at hok
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      refine ⟨boP.openedValues, rfl, ⟨boP, rfl, rfl⟩, ?_⟩
      unfold PcsArgs.queryLoopOn PcsArgs.initBuckets PcsArgs.heightInfos PcsArgs.colWeights
        PcsArgs.openWeights PcsArgs.heights PcsArgs.maxW PcsArgs.maxOpen
      rw [hidxA, hcolA, hopenA, hbetaA, hpo]
      intro hz
      by_cases hp0 : mmcsVerifyMulti a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits (sampleQueryIndices qpwRes.state a.numQueries a.logGmax)
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 0
      · simp [hp0] at hok
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      simp [hz] at hok

end WireBridge
