import IxCCAiur.Compression.WireBridge.PcsQueriesAgree

/-! # Multi-arity CertiFRI query checks from the mirror (`WireBridge.PcsQueriesMulti`)

This module generalizes `WireBridge.PcsQueries` and `WireBridge.PcsQueriesAgree` from the binary
schedule `List.replicate R 1` and constant final polynomial (`logFinalPolyLen = 0`) to an
arbitrary folding schedule `arities : List Nat` and arbitrary `logFinalPolyLen`:

* `queryRosMulti`, `pcsLevelsMulti`, and `pcsResultsMulti` are the exact multi-arity reduced
  openings, round-boundary opening lists (indexed by `cumLogArity arities r`), and query results
  inside CertiFRI's `checkQueryTensorMulti` and `verifyWithTensorMulti`.
* `checkQueryTensorMulti_ok_of_mirror` derives `checkQueryTensorMulti ... |>.ok = true` directly
  from `verifyQueryMulti_foldChainMulti`, `xFinal_eq_domainPoint`, `evalFinalPoly_eq_horner`, and
  (when `logFinalPolyLen = 0`) `certiFriConstOk_of_rollRel`, for any `arities` and any
  `logFinalPolyLen` (when `logFinalPolyLen ≠ 0`, `constOk` holds directly).
* `sibsAt_relMulti` and `range_map_siblingsMulti` match the mirror's `t`-th sibling row per
  commit-phase step against CertiFRI's `siblingsMulti proof i t` without restricting sibling width
  to `1`.
* `MirrorRosAgreeMulti` and `PcsQueriesAgreeMultiW` are the multi-arity counterparts of
  `MirrorRosAgree` and `PcsQueriesAgreeW`; `pcsQueriesAgreeMultiW_of_rosAgree` combines an
  accepted mirror PCS check (`accepts_queryLoop`, `queryLoop_nth`, `verifyOneQuery_spec`) with
  `PcsInputAgree` and `MirrorRosAgreeMulti` to close every query of `pcsResultsMulti`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Multi-arity query quantities -/

/-- CertiFRI's reduced openings of query `t` at index `index`, one per folding-round boundary of
`arities`, as `checkQueryTensorMulti` computes them. -/
def queryRosMulti (params : FriParams) (shape : ClaimShape) (arities : List Nat)
    (levels : Nat → List OpeningRef) (sched : TensorSchedule GoldilocksExt3)
    (points values : Array GoldilocksExt3) (proof : PcsProof) (t index : Nat) :
    Array GoldilocksExt3 :=
  reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
    arities levels sched points values (queryRows proof t) index

/-- The opening groups of every folding-round boundary of CertiFRI's claims under `arities`, as
`verifyWithTensorMulti` and `pcsResultsMulti` read them. -/
def pcsLevelsMulti (params : FriParams) (claims : PcsClaims) (arities : List Nat) :
    Nat → List OpeningRef :=
  fun r => (Array.ofFn (n := arities.length + 1) fun r =>
    levelOpenings params.logBlowup (claimShape claims)
      (logMaxHeight params.logBlowup (claimShape claims)) (cumLogArity arities r.val)).getD r []

/-- The results of CertiFRI's multi-arity query checks under `arities` at the challenges `ch`,
matching the `results` array inside `verifyWithTensorMulti`. -/
def pcsResultsMulti (params : FriParams) (claims : PcsClaims) (arities : List Nat)
    (proof : PcsProof) (ch : TensorChallenges GoldilocksExt3) :
    Array (QueryResultMulti GoldilocksExt3) :=
  Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params (claimShape claims) arities
      (pcsLevelsMulti params claims arities)
      (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)

/-! ## One multi-arity query -/

/-- **One query of `checkQueryTensorMulti` from the mirror's.** Take a query the mirror accepts on
the schedule `arities` from a first domain of log-size `n ≤ 32` down to `params.logFinalHeight`:
its fold chain `verifyQueryMulti` from the first bucket `b0` through `roRest`, at the bits of
`index`, under folding challenges and sibling rows related to CertiFRI's, accepts and ends on the
final polynomial's value, and when `params.logFinalPolyLen = 0` no bucket at height
`params.logBlowup` carries a nonzero reduced opening. If CertiFRI's reduced openings agree with
the buckets (`b0` carries `ros[0]`, `RollRel` for the rest), the opened rows have their matrices'
widths, and no opening point is the query's point, then `checkQueryTensorMulti` accepts. -/
theorem checkQueryTensorMulti_ok_of_mirror {params : FriParams} {shape : ClaimShape}
    {arities : List Nat} {levels : Nat → List OpeningRef}
    {points values : Array GoldilocksExt3} {proof : PcsProof}
    {ch : TensorChallenges GoldilocksExt3} {t index n : Nat}
    (hn : logMaxHeight params.logBlowup shape = n) (hn32 : n ≤ 32)
    {b0 : RollBucket} {roRest : RollBucketList} {betasM finalPolyM : ExtGlList}
    {qSibs : ExtGlListList} {las : NatList} {maxLogArity : Nat}
    (hlas : natListToList las = arities)
    (hb0h : b0.height = n)
    (h0 : b0.ro = extGlOf ((queryRosMulti params shape arities levels ch.schedule points values
      proof t index).getD 0 0))
    (hroll : RollRel n arities roRest ((queryRosMulti params shape arities levels ch.schedule
      points values proof t index).toList.drop 1))
    (hz : params.logFinalPolyLen = 0 → ZeroAt params.logBlowup (.cons b0 roRest))
    (hbet : LRel ExtRel (extGlListToList betasM) ch.betas.toList)
    (hsib : LRel ExtListRel (extGlListListToList qSibs)
      ((List.range arities.length).map fun i => siblingsMulti proof i t))
    (hfp : ExtListRel finalPolyM proof.finalPoly)
    (hvq : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index) n roRest
      params.logFinalHeight maxLogArity).ok ≠ 0)
    (hfin : extEq (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index) n roRest
        params.logFinalHeight maxLogArity).folded
      (evalFinalPoly finalPolyM (glExpByBits (glTwoAdicGen params.logFinalHeight)
        (bitListRevOnto (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index) n roRest
          params.logFinalHeight maxLogArity).remBits .nil))) = 1)
    (hwid : (openingRefs params.logBlowup shape).all (fun o =>
      (openedRow (queryRows proof t) o.batch o.matrix).size == o.width) = true)
    (hdis : (pointRefs params.logBlowup shape).zipIdx.all (fun (p, pointIdx) =>
      !(points.getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          (logMaxHeight params.logBlowup shape - p.logHeight)
          (index >>> (logMaxHeight params.logBlowup shape - p.logHeight)) == 0)) = true) :
    (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch
      t index).ok = true := by
  set ros := queryRosMulti params shape arities levels ch.schedule points values proof t index
  set sibs : Nat → Array GoldilocksExt3 := fun i => siblingsMulti proof i t with hsibs
  have hok1 : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index) n roRest
      params.logFinalHeight maxLogArity).ok = 1 :=
    (verifyQueryMulti_ok01 qSibs b0.ro betasM las (bitsOfNat n index) n roRest
      params.logFinalHeight maxLogArity).resolve_left hvq
  have hc0 : cumLogArity arities 0 = 0 := rfl
  have hf0 : (foldChainMulti (F := Goldilocks) n arities ros sibs ch.betas index 0).1 =
      ros.getD 0 0 := rfl
  obtain ⟨hfold, hrem, hsum⟩ := verifyQueryMulti_foldChainMulti n index params.logFinalHeight
    maxLogArity hn32 arities ros sibs ch.betas arities.length 0 qSibs betasM las roRest
    (Nat.zero_add _) (by rw [hc0]; exact Nat.zero_le _) (by rw [List.drop_zero]; exact hlas)
    (by rw [List.drop_zero]; exact hbet) (by simpa [hsibs] using hsib)
    (by rw [hc0, Nat.sub_zero]; exact hroll)
    (by rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0]; exact hok1)
  rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0] at hfold hrem
  rw [hfold, hrem,
    xFinal_eq_domainPoint n arities.sum params.logFinalHeight (index >>> arities.sum) hsum hn32,
    evalFinalPoly_eq_horner finalPolyM proof.finalPoly hfp] at hfin
  have hfinM := (toF3_eq_iff _ _).mpr hfin
  rw [toF3_extGlOf, toF3_extGlOf] at hfinM
  have hconst : (params.logFinalPolyLen != 0 || ros.getD arities.length 0 == 0) = true := by
    by_cases hlf : params.logFinalPolyLen = 0
    · exact certiFriConstOk_of_rollRel hlf (hz hlf) hb0h h0 hroll
        (by simpa [FriParams.logFinalHeight, hlf] using hsum)
    · simp [hlf]
  unfold checkQueryTensorMulti
  dsimp only
  rw [show reducedOpeningsTensorMulti (F := Goldilocks) (logMaxHeight params.logBlowup shape)
    arities levels ch.schedule points values (queryRows proof t) index = ros from rfl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hwid, hdis⟩, hconst⟩, ?_⟩
  rw [hn]
  exact (GoldilocksExt3.beq_iff_toModel _ _).mpr hfinM

/-! ## Multi-arity sibling rows and schedules -/

/-- The `t`-th sibling row of every commit-phase step, against CertiFRI's, for arbitrary arities. -/
theorem sibsAt_relMulti (t : Nat) : ∀ (steps : CommitPhaseMultiStepList)
    (ps : List (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
    LRel StepRel (commitStepListToList steps) ps →
    (∀ st ∈ commitStepListToList steps, t < extGlListListLen st.siblingValues) →
    LRel ExtListRel (extGlListListToList (sibsAt (extractStepSibs steps) t))
      (ps.map fun o => o.siblingValues.getD t #[])
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, h, _ => absurd h id
  | .cons _ _, [], h, _ => absurd h id
  | .cons st rest, o :: ps, ⟨hst, hrest⟩, hlen => by
    refine ⟨?_, sibsAt_relMulti t rest ps hrest
      (fun st' h => hlen st' (List.mem_cons_of_mem _ h))⟩
    have hlt : t < (extGlListListToList st.siblingValues).length := by
      rw [len_extGlListListToList]; exact hlen st List.mem_cons_self
    have hlt' : t < o.siblingValues.toList.length := by
      rw [← hst.2.1.length_eq]; exact hlt
    have hrel := lrel_getElem hst.2.1 t hlt hlt'
    have hget : o.siblingValues.getD t #[] = o.siblingValues.toList[t] := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt',
        Option.getD_some]
    show ExtListRel (sibAt st.siblingValues t) (o.siblingValues.getD t #[])
    rw [sibAt_eq_getD, List.getD_eq_getElem _ _ hlt, hget]
    exact hrel

/-- CertiFRI's sibling rows of query `t`, one per round, are those of its commit-phase steps. -/
theorem range_map_siblingsMulti (proof : PcsProof) (t : Nat) :
    (List.range proof.commitPhaseOpenings.size).map (fun i => siblingsMulti proof i t) =
      proof.commitPhaseOpenings.toList.map fun o => o.siblingValues.getD t #[] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i < proof.commitPhaseOpenings.size := by simpa using h1
    unfold siblingsMulti
    rw [Array.getElem?_eq_getElem hi]

private theorem len_extractStepArities : ∀ steps : CommitPhaseMultiStepList,
    (natListToList (extractStepArities steps)).length = commitStepListLen steps
  | .nil => rfl
  | .cons _ rest => by
    simp only [extractStepArities, natListToList, List.length_cons, commitStepListLen,
      len_extractStepArities rest]
    omega

/-! ## Every multi-arity query -/

/-- **The multi-arity queries at the mirror's challenges**, for CertiFRI challenges that agree
with the mirror's and whose weights are the tensor weights of their challenges. -/
def PcsQueriesAgreeMultiW (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch → WeightsAgree params claims ch →
    (pcsResultsMulti params claims arities proof ch).all (·.ok) = true

/-- **The mirror's finalized buckets carry CertiFRI's multi-arity reduced openings.** At CertiFRI
challenges that agree with the mirror's (challenges and weights), for the opened rows of the
mirror's input batches and every query `t`: when the mirror's batch openings and finalization
accept, the first finalized bucket carries CertiFRI's reduced opening at round `0`, the remaining
buckets are related to CertiFRI's reduced openings at rounds `1 .. arities.length` by `RollRel`
along `arities`, and no opening point of CertiFRI's claims is the query's point on its matrix's
coset. -/
def MirrorRosAgreeMulti (a : PcsArgs) (params : FriParams) (claims : PcsClaims)
    (arities : List Nat) (proof : PcsProof) : Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch → WeightsAgree params claims ch →
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
      a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
      a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning a.z0).ok ≠ 0 →
  ∀ (b0 : RollBucket) (roRest : RollBucketList),
    (finalizeBuckets (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
      a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).buckets
      a.heightInfos (bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning a.z0).rollBuckets
      = .cons b0 roRest →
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

/-- **Every query of CertiFRI's multi-arity tensor check from an accepted mirror PCS check.**
For an accepted mirror PCS check, CertiFRI parameters sharing `logBlowup`, `logFinalPolyLen`, and
`numQueries`, a schedule `arities` matching the proof's extracted step arities with
`logMaxHeight = a.logGmax`, the input commitments at the mirror's challenges (`PcsInputAgree`),
and agreement of the reduced openings (`MirrorRosAgreeMulti`), every query passes
`checkQueryTensorMulti` at agreeing challenges with matching tensor weights. -/
theorem pcsQueriesAgreeMultiW_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hin : PcsInputAgree a params claims proof)
    (hros : MirrorRosAgreeMulti a params claims arities proof) :
    PcsQueriesAgreeMultiW a params claims arities proof := by
  intro ch hag hw
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  have hlfh : params.logFinalHeight = a.logBlowup + a.logFinalPolyLen := by
    rw [FriParams.logFinalHeight, hlb, hfp]
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop⟩ := accepts_queryLoop hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerify_counts hacc
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = arities.length := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList,
      ← len_extractStepArities, har]
  unfold pcsResultsMulti
  rw [Array.all_eq_true]
  intro t ht
  have ht' : t < params.numQueries := by simpa using ht
  rw [Array.getElem_ofFn]
  have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
    a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
    a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
    a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop t (by omega)
  obtain ⟨hqb, hfin, b0, roRest, hrb, hb0h, hvq, hfinal⟩ := verifyOneQuery_spec hq
  have hz := finalizeBuckets_zeroAt _ _ _ _ _ _ _ _ hfin
  rw [hrb] at hz
  obtain ⟨h0, hroll, hdis⟩ := hros ch hag hw boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0
    roRest hrb
  have hbits : bitsAt a.indices t = bitsOfNat a.logGmax (ch.indices.getD t 0) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hag.indices hag.valid t
      (by omega)]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hsib : LRel ExtListRel
      (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
      ((List.range arities.length).map fun i => siblingsMulti proof i t) := by
    rw [← hstepsLen, range_map_siblingsMulti]
    exact sibsAt_relMulti t _ _ hF.2.2.2.1 (fun st hst => by rw [hsibLen st hst]; omega)
  have hwid := Ix.Cert.MultiStark.widthsOk_of_inputChecks_prunedMmcs (hin ch hag) ht'
  rw [hbits, ← hlfh] at hvq hfinal
  exact checkQueryTensorMulti_ok_of_mirror hn (by omega) har hb0h h0 hroll
    (fun _ => by rwa [hlb]) hag.betas hsib hF.2.2.2.2.1 hvq hfinal hwid hdis

end WireBridge
