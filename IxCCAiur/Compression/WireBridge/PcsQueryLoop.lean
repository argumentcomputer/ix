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
open CertiFri CertiFri.Fri CertiFri.Stark CertiFri.P3 CertiFri.P3.Wire CertiFri.P3.Encoding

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

end WireBridge
