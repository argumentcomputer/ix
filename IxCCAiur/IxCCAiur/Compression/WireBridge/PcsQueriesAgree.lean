import IxCCAiur.Compression.WireBridge.PcsQueryLoop
import Ix.Cert.MultiStark.VerifierRefinement.Pcs

/-! # Every query of CertiFRI's tensor check from the mirror's (`WireBridge.PcsQueriesAgree`)

`pcsQueriesAgreeW_of_rosAgree` derives `PcsQueriesAgreeW` from an accepted mirror PCS check,
its shape checks and the input commitments (`PcsInputAgree`), given `MirrorRosAgree`: at every
query, the mirror's finalized buckets carry CertiFRI's reduced openings and no opening point of
CertiFRI's claims is the query's point.

Query `t` of the mirror's loop (`accepts_queryLoop`, `queryLoop_nth`, `verifyOneQuery_spec`)
reads the `t`-th index bits, which are the bits of CertiFRI's `t`-th index
(`bitsAt_eq_bitsOfNat`), and the `t`-th sibling of every commit-phase step, which is CertiFRI's
`sibling proof i t` (`sibsAt_rel`). The widths of the opened rows come from the input
commitments (`widthsOk_of_inputChecks_prunedMmcs`); the rest is
`checkQueryTensor_ok_of_mirror`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Positions in related lists -/

theorem lrel_getElem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, LRel R xs ys →
      ∀ (t : Nat) (h1 : t < xs.length) (h2 : t < ys.length), R xs[t] ys[t]
  | [], [], _, _, h1, _ => absurd h1 (Nat.not_lt_zero _)
  | [], _ :: _, h, _, _, _ => absurd h id
  | _ :: _, [], h, _, _, _ => absurd h id
  | _ :: _, _ :: _, ⟨hr, _⟩, 0, _, _ => hr
  | _ :: _, _ :: _, ⟨_, hrs⟩, t + 1, h1, h2 =>
    lrel_getElem hrs t (by simpa using h1) (by simpa using h2)

theorem bitsAt_eq_getD : ∀ (L : BitListList) (t : Nat),
    bitsAt L t = (bitListListToList L).getD t .nil
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, t + 1 => by
    simp only [bitsAt, bitListListToList, List.getD_cons_succ, bitsAt_eq_getD rest t]

theorem sibAt_eq_getD : ∀ (s : ExtGlListList) (t : Nat),
    sibAt s t = (extGlListListToList s).getD t .nil
  | .nil, _ => rfl
  | .cons _ _, 0 => rfl
  | .cons _ rest, t + 1 => by
    simp only [sibAt, extGlListListToList, List.getD_cons_succ, sibAt_eq_getD rest t]

/-- **The mirror's `t`-th index bits are CertiFRI's `t`-th index**, read in `lg` bits. -/
theorem bitsAt_eq_bitsOfNat {lg : Nat} : ∀ (L : BitListList) (l : List Nat),
    LRel (fun bits i => bitsToNum bits = i) (bitListListToList L) l → ValidQueryIndices lg L →
    ∀ t, t < l.length → bitsAt L t = bitsOfNat lg (l.getD t 0)
  | .nil, [], _, _, t, ht => absurd ht (Nat.not_lt_zero _)
  | .nil, _ :: _, h, _, _, _ => absurd h id
  | .cons _ _, [], h, _, _, _ => absurd h id
  | .cons bits rest, i :: l, ⟨hb, hrest⟩, ⟨hv, hlen, hvr⟩, t, ht => by
    cases t with
    | zero =>
      simp only [bitsAt, List.getD_cons_zero]
      rw [← hb, ← hlen, bitsOfNat_bitsToNum bits hv]
    | succ t =>
      simp only [bitsAt, List.getD_cons_succ]
      exact bitsAt_eq_bitsOfNat rest l hrest hvr t (by simpa using ht)

/-- The `t`-th sibling of every binary commit-phase step, against CertiFRI's. -/
theorem sibsAt_rel (t : Nat) : ∀ (steps : CommitPhaseMultiStepList)
    (ps : List (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
    LRel StepRel (commitStepListToList steps) ps →
    (∀ st ∈ commitStepListToList steps, ∀ s ∈ extGlListListToList st.siblingValues,
      ∃ e, s = .cons e .nil) →
    (∀ st ∈ commitStepListToList steps, t < extGlListListLen st.siblingValues) →
    LRel ExtListRel (extGlListListToList (sibsAt (extractStepSibs steps) t))
      (ps.map fun o => #[(o.siblingValues.getD t #[]).getD 0 0])
  | .nil, [], _, _, _ => trivial
  | .nil, _ :: _, h, _, _ => absurd h id
  | .cons _ _, [], h, _, _ => absurd h id
  | .cons st rest, o :: ps, ⟨hst, hrest⟩, hbin, hlen => by
    refine ⟨?_, sibsAt_rel t rest ps hrest (fun st' h => hbin st' (List.mem_cons_of_mem _ h))
      (fun st' h => hlen st' (List.mem_cons_of_mem _ h))⟩
    have hlt : t < (extGlListListToList st.siblingValues).length := by
      rw [len_extGlListListToList]; exact hlen st List.mem_cons_self
    have hlt' : t < o.siblingValues.toList.length := by
      rw [← hst.2.1.length_eq]; exact hlt
    have hrel := lrel_getElem hst.2.1 t hlt hlt'
    obtain ⟨e, he⟩ := hbin st List.mem_cons_self _ (List.getElem_mem hlt)
    rw [sibAt_eq_getD, List.getD_eq_getElem _ _ hlt, he]
    rw [he] at hrel
    have hget : o.siblingValues.getD t #[] = o.siblingValues.toList[t] := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt',
        Option.getD_some]
    show ExtListRel _ #[(o.siblingValues.getD t #[]).getD 0 0]
    rw [hget]
    generalize o.siblingValues.toList[t] = arr at hrel
    rcases arr with ⟨l⟩
    cases l with
    | nil => exact absurd hrel (by simp [ExtListRel, extGlListToList, LRel])
    | cons x l =>
      cases l with
      | cons _ _ => exact absurd hrel (by simp [ExtListRel, extGlListToList, LRel])
      | nil =>
        obtain ⟨hx, -⟩ := hrel
        exact ⟨hx, trivial⟩

/-- CertiFRI's siblings of query `t`, one per round, are those of its commit-phase steps. -/
theorem range_map_sibling (proof : PcsProof) (t : Nat) :
    (List.range proof.commitPhaseOpenings.size).map (fun i => #[sibling proof i t]) =
      proof.commitPhaseOpenings.toList.map
        fun o => #[(o.siblingValues.getD t #[]).getD 0 0] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i < proof.commitPhaseOpenings.size := by simpa using h1
    unfold sibling
    rw [Array.getElem?_eq_getElem hi]

theorem len_bitListListToList : ∀ l : BitListList,
    (bitListListToList l).length = bitListListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [bitListListToList, bitListListLen, List.length_cons, len_bitListListToList r]
    omega

/-! ## The reduced openings at every query -/

/-- The opening groups of every level of CertiFRI's claims, as `pcsResults` reads them. -/
def pcsLevels (params : FriParams) (claims : PcsClaims) : Nat → List OpeningRef :=
  fun j => (Array.ofFn (n := numRounds params (claimShape claims) + 1) fun j =>
    levelOpenings params.logBlowup (claimShape claims)
      (logMaxHeight params.logBlowup (claimShape claims)) j.val).getD j []

/-- **The mirror's finalized buckets carry CertiFRI's reduced openings.** At CertiFRI challenges
that agree with the mirror's (challenges and weights), for the opened rows of the mirror's input
batches and every query `t`: when the mirror's batch openings of the query and the finalization
of their buckets accept, the first finalized bucket carries CertiFRI's reduced opening of the
first level, the other buckets are related to CertiFRI's reduced openings of the other levels by
`RollRel` along the binary schedule, and no opening point of CertiFRI's claims is the query's
point on its matrix's coset. -/
def MirrorRosAgree (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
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

/-- **Every query of CertiFRI's tensor check from an accepted mirror PCS check.** Under the
mirror's shape checks, CertiFRI parameters with the key's `logBlowup`, `logFinalPolyLen` and
query count, claims with the mirror's log-degrees, the input commitments at the mirror's
challenges (`PcsInputAgree`) and the agreement of the reduced openings (`MirrorRosAgree`),
every query passes `checkQueryTensor` at CertiFRI challenges that agree with the mirror's. -/
theorem pcsQueriesAgreeW_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hin : PcsInputAgree a params claims proof) (hros : MirrorRosAgree a params claims proof) :
    PcsQueriesAgreeW a params claims proof := by
  intro ch hag hw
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
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  have hn32 : proofNumRounds a.opening + params.logBlowup ≤ 32 := by omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop⟩ := accepts_queryLoop hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerify_counts hacc
  obtain ⟨-, hcnt, hsteps⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList, hcnt]
  unfold pcsResults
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
  have hbits : bitsAt a.indices t =
      bitsOfNat (proofNumRounds a.opening + params.logBlowup) (ch.indices.getD t 0) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hag.indices hag.valid t
      (by omega), hgm, hlb]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  have hsib : LRel ExtListRel
      (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
      ((List.range (proofNumRounds a.opening)).map fun i => #[sibling proof i t]) := by
    rw [← hstepsLen, range_map_sibling]
    exact sibsAt_rel t _ _ hF.2.2.2.1 (fun st hst => (hsteps st hst).2)
      (fun st hst => by rw [hsibLen st hst]; omega)
  have hwid := Ix.Cert.MultiStark.widthsOk_of_inputChecks_prunedMmcs (hin ch hag) ht'
  simp only [hbits, hgm, ← hlb, hlfa, Nat.add_zero] at hvq hfinal
  simp only [hgm, ← hlb] at hb0h hroll
  rw [hRn] at hroll
  rw [← hlb] at hz
  exact checkQueryTensor_ok_of_mirror hn hn32 hlf (arities_of_foldScheduleOk hsch) hb0h h0 hroll
    hz hag.betas hsib hF.2.2.2.2.1 hvq hfinal hwid hdis

end WireBridge
