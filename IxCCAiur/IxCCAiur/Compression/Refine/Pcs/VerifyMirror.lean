import IxCCAiur.Compression.Refine.Pcs.VerifyLeaves
import IxCCAiur.Compression.Refine.Pcs.OpenHeights

/-! # The mirror's PCS entry at the deployed parameters (`Refine.Pcs.VerifyMirror`)

The deployed verifier fixes `log_final_poly_len = 0` and `max_log_arity = 1`
(`StarkVerifier::verify_shard` asserts both) and asserts every commit-phase arity to be `1`
(`Pcs::verify_commit_multi`). At these values the mirror's `pcsFriVerify` reads the arities
only as their number: the observed arity words are one word `1` per round (`obsOnes`), their
sum is the number of rounds, and the final polynomial is a single coefficient. The lemmas here
state these facts about the mirror's functions, and `PcsWf` the length bounds of the data the
entry receives. -/

set_option autoImplicit false

namespace Refine.Pcs

open StarkWire CompressWrapPure

/-- **The bounds of the entry's data**: every list of the rounds, the FRI proof and the log
degrees has fewer than `2^56` elements (`ProofDeserialize`'s count bound), every element is
represented with canonical coordinates. -/
def PcsWf (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (opening : FriProof)
    (logDegrees : NatList) : Prop :=
  ProofDes.OpenedRoundWf ProofDes.countBound stage1 ∧
    ProofDes.OpenedRoundWf ProofDes.countBound stage2 ∧
    ProofDes.OpenedRoundWf ProofDes.countBound qOpened ∧
    ProofDes.PrepWf ProofDes.countBound prepOpt ∧
    ProofDes.FriProofWf ProofDes.countBound opening ∧
    ProofDes.U8ListWf ProofDes.countBound logDegrees

/-- Every arity is `1`. -/
def AritiesOne (steps : CommitPhaseMultiStepList) : Prop := ∀ st ∈ steps.toL, st.logArity = 1

theorem aritiesOne_tail {st : CommitPhaseMultiStep} {steps : CommitPhaseMultiStepList}
    (h : AritiesOne (.cons st steps)) : st.logArity = 1 ∧ AritiesOne steps :=
  ⟨h st (by simp [CommitPhaseMultiStepList.toL]),
    fun s hs => h s (by simp [CommitPhaseMultiStepList.toL, hs])⟩

theorem obsLogArities_eq : ∀ (steps : CommitPhaseMultiStepList) (input : ByteList)
    (comms : MerkleCapList), AritiesOne steps → commitStepListLen steps = merkleCapListLen comms →
    obsLogArities input steps = obsOnes input comms
  | .nil, input, .nil, _, _ => by simp [obsLogArities, obsOnes]
  | .nil, _, .cons _ _, _, hl => by simp only [commitStepListLen, merkleCapListLen] at hl; omega
  | .cons _ _, _, .nil, _, hl => by simp only [commitStepListLen, merkleCapListLen] at hl; omega
  | .cons st steps, input, .cons _ comms, ha, hl => by
    obtain ⟨h1, ha'⟩ := aritiesOne_tail ha
    simp only [obsLogArities, obsOnes, h1]
    exact obsLogArities_eq steps _ comms ha' (by simp [commitStepListLen, merkleCapListLen] at hl; omega)

theorem sum_arities : ∀ (steps : CommitPhaseMultiStepList), AritiesOne steps →
    sumNatList (extractStepArities steps) = commitStepListLen steps
  | .nil, _ => by simp [sumNatList, extractStepArities, commitStepListLen]
  | .cons st steps, ha => by
    obtain ⟨h1, ha'⟩ := aritiesOne_tail ha
    simp only [extractStepArities, sumNatList, commitStepListLen, h1, sum_arities steps ha']

theorem arities_one : ∀ (steps : CommitPhaseMultiStepList), AritiesOne steps →
    ∀ a ∈ (extractStepArities steps).toL, a = 1
  | .nil, _ => by simp [extractStepArities, NatList.toL]
  | .cons st steps, ha => by
    obtain ⟨h1, ha'⟩ := aritiesOne_tail ha
    intro a hmem
    simp only [extractStepArities, NatList.toL, List.mem_cons] at hmem
    rcases hmem with rfl | hmem
    · exact h1
    · exact arities_one steps ha' a hmem

theorem arities_len : ∀ (steps : CommitPhaseMultiStepList),
    natListLen (extractStepArities steps) = commitStepListLen steps
  | .nil => by simp [extractStepArities, natListLen, commitStepListLen]
  | .cons _ steps => by
    simp only [extractStepArities, natListLen, commitStepListLen, arities_len steps]

theorem sibs_len : ∀ (steps : CommitPhaseMultiStepList),
    openedRoundLen (extractStepSibs steps) = commitStepListLen steps
  | .nil => by simp [extractStepSibs, openedRoundLen, commitStepListLen]
  | .cons _ steps => by
    simp only [extractStepSibs, openedRoundLen, commitStepListLen, sibs_len steps]

theorem pcsBetas_len : ∀ (input : ByteList) (comms : MerkleCapList) (ws : U64List) (bits : Nat),
    (pcsBetas input comms ws bits).ok = 1 →
    extGlListLen (pcsBetas input comms ws bits).vals = merkleCapListLen comms
  | input, .nil, .nil, bits, _ => by simp [pcsBetas, extGlListLen, merkleCapListLen]
  | input, .nil, .cons _ _, bits, h => by simp [pcsBetas] at h
  | input, .cons c rest, .nil, bits, h => by simp [pcsBetas] at h
  | input, .cons c rest, .cons w wrest, bits, h => by
    unfold pcsBetas at h ⊢
    by_cases h1 : (pcsCheckWitness (snocCap input c) w bits).ok = 0
    · simp [h1] at h
    · by_cases h2 : (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).ok = 0
      · simp [h1, h2] at h
      · have h' : (pcsBetas (chSampleExt (pcsCheckWitness (snocCap input c) w bits).state).state.input
            rest wrest bits).ok = 1 := by simpa [h1, h2] using h
        simp [h1, h2, extGlListLen, merkleCapListLen, pcsBetas_len _ rest wrest bits h']

/-! ## The bounds of the entry's data -/

theorem extsL_eq : ∀ xs : ExtGlList, ProofDes.extsL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.extsL, ExtGlList.toL, extsL_eq xs]

theorem extssL_eq : ∀ xs : ExtGlListList, ProofDes.extssL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.extssL, ExtGlListList.toL, extssL_eq xs]

theorem roundL_eq : ∀ xs : OpenedRound, ProofDes.roundL xs = xs.toL
  | .nil => rfl
  | .cons x xs => by simp [ProofDes.roundL, OpenedRound.toL, roundL_eq xs]

theorem extGlListLen_toL : ∀ xs : ExtGlList, extGlListLen xs = xs.toL.length
  | .nil => rfl
  | .cons _ xs => by
    simp only [extGlListLen, ExtGlList.toL, List.length_cons, extGlListLen_toL xs]
    omega

/-- The rows of a bounded round are shorter than the bound. -/
theorem rows_lt {L : Nat} {r : OpenedRound} (h : ProofDes.OpenedRoundWf L r) :
    ∀ mat ∈ r.toL, ∀ row ∈ mat.toL, extGlListLen row < L := by
  intro mat hm row hr
  obtain ⟨-, hall⟩ := h
  rw [roundL_eq] at hall
  obtain ⟨-, hall'⟩ := hall mat hm
  rw [extssL_eq] at hall'
  obtain ⟨hl, -⟩ := hall' row hr
  rw [extsL_eq] at hl
  rw [extGlListLen_toL]
  exact hl

theorem countBound_lt_p : ProofDes.countBound < Refine.p := by
  show 2 ^ 56 < 18446744069414584321
  decide

/-! ## The mirror accepts -/

/-- `n` ones. -/
def onesList : Nat → NatList
  | 0 => .nil
  | n + 1 => .cons 1 (onesList n)

theorem arities_eq_ones : ∀ (steps : CommitPhaseMultiStepList), AritiesOne steps →
    extractStepArities steps = onesList (commitStepListLen steps)
  | .nil, _ => rfl
  | .cons st steps, ha => by
    obtain ⟨h1, ha'⟩ := aritiesOne_tail ha
    simp only [extractStepArities, commitStepListLen, h1, arities_eq_ones steps ha']
    rw [Nat.add_comm]
    rfl

theorem onesList_one : ∀ n, ∀ a ∈ (onesList n).toL, a = 1
  | 0 => by simp [onesList, NatList.toL]
  | n + 1 => by
    intro a ha
    simp only [onesList, NatList.toL, List.mem_cons] at ha
    rcases ha with rfl | ha
    · rfl
    · exact onesList_one n a ha

theorem onesList_len : ∀ n, natListLen (onesList n) = n
  | 0 => rfl
  | n + 1 => by simp only [onesList, natListLen, onesList_len n]; omega

/-- The preprocessed opening of the input openings: none (and no rows) without a preprocessed
round, else exactly one, whose rows are `prows` and which passes `chk`. -/
def PrepRows (po : PreprocessedOpt) (io3 : BatchMultiOpeningList) (prows : U64List3)
    (chk : BatchMultiOpening → Prop) : Prop :=
  match po with
  | .noPreprocessed => io3 = .nil ∧ prows = .nil
  | .somePreprocessed _ => ∃ boP, io3 = .cons boP .nil ∧ prows = boP.openedValues ∧ chk boP

/-- **The mirror's PCS entry accepts** when each of its checks passes, at the deployed
parameters. The intermediate values are named by their defining equations. -/
theorem pcsFriVerify_one {pzi : ByteList} {s1 s2 q : OpenedRound} {po : PreprocessedOpt}
    {opening : FriProof} {s1c s2c qc pc : DigestBytesList} {pis : OptIdxList} {lds : NatList}
    {zeta z0 : ExtGl} {lb nq cpb qpb pin : Nat}
    {colRes openRes betaRes : SampleExtNOut} {qpwRes : PowCheckOut} {indices : BitListList}
    {boS1 boS2 boQ : BatchMultiOpening} {io3 : BatchMultiOpeningList} {prows : U64List3}
    {qLoop : QueryLoopOut}
    (hcolD : colRes = sampleExtN { input := byteListAppend pzi (pcsObs s1 s2 q po), output := .nil }
      (tensorNumChallenges (pcsMaxW s1 s2 q po)))
    (hopenD : openRes = sampleExtN colRes.state (tensorNumChallenges (pcsMaxOpen lds lb po pis pin)))
    (hbetaD : betaRes = pcsBetas openRes.state.input opening.commitPhaseCommits
      opening.commitPowWitnesses cpb)
    (hqpwD : qpwRes = pcsCheckWitness (obsLogArities (byteListAppend betaRes.state.input
      (extRowOnto opening.finalPoly .nil)) opening.commitPhaseOpenings) opening.queryPowWitness qpb)
    (hidxD : indices = sampleQueryIndices qpwRes.state nq
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)))
    (h1 : u64ListLen opening.commitPowWitnesses = merkleCapListLen opening.commitPhaseCommits)
    (h2 : batchOpeningListLen opening.inputOpenings =
      3 + prepCnt po)
    (h3 : commitStepListLen opening.commitPhaseOpenings = merkleCapListLen opening.commitPhaseCommits)
    (h4 : extGlListLen opening.finalPoly = 1)
    (hk : tensorNumChallenges (pcsMaxW s1 s2 q po) + tensorNumChallenges (pcsMaxOpen lds lb po pis pin) < 33)
    (hcol : colRes.ok = 1) (hopen : openRes.ok = 1) (hbeta : betaRes.ok = 1) (hqpw : qpwRes.ok = 1)
    (hg : sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) < 33)
    (hfit : heightsFit lds lb (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hio : opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)))
    (hm1 : mmcsVerifyMulti s1c boS1.openedValues (heightsAll lds lb) indices boS1.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm2 : mmcsVerifyMulti s2c boS2.openedValues (heightsAll lds lb) indices boS2.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hm3 : mmcsVerifyMulti qc boQ.openedValues (heightsAll lds lb) indices boQ.openingProof
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) = 1)
    (hprep : PrepRows po io3 prows fun boP =>
          mmcsVerifyMulti pc boP.openedValues (heightsPrep lds lb pis)
            (dropIndexBits indices
              (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) -
                heightsMax (heightsPrep lds lb pis)))
            boP.openingProof (heightsMax (heightsPrep lds lb pis)) = 1)
    (hqlD : qLoop = queryLoop indices boS1.openedValues boS2.openedValues boQ.openedValues prows
      (extractStepSibs opening.commitPhaseOpenings) (extractStepArities opening.commitPhaseOpenings)
      (buildInitBuckets (collectHeightsDesc lds lb .nil)
        (tensorWeights openRes.vals (pcsMaxOpen lds lb po pis pin)))
      (buildHeightInfos (collectHeightsDesc lds lb .nil) lb zeta)
      (tensorWeights colRes.vals (pcsMaxW s1 s2 q po)) s1 s2 q po pis lds zeta lb
      (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) (lb + 0) 1
      betaRes.vals opening.finalPoly pin z0)
    (hql : qLoop.ok = 1)
    (hvc : verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits qLoop.allRows
      indices (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0)) 1 = 1) :
    pcsFriVerify pzi s1 s2 q po opening s1c s2c qc pc pis lds zeta lb 0 1 nq cpb qpb pin z0 = 1 := by
  subst hcolD hopenD hbetaD hqpwD hidxD hqlD
  have hg' : ¬ (sumNatList (extractStepArities opening.commitPhaseOpenings) + (lb + 0) ≥ 33) := by
    omega
  have hk' : ¬ (tensorNumChallenges (pcsMaxW s1 s2 q po) + tensorNumChallenges (pcsMaxOpen lds lb po pis pin) ≥ 33) := by
    omega
  have hcpo : commitStepListLen opening.commitPhaseOpenings =
      merkleCapListLen opening.commitPhaseCommits := h3
  unfold pcsFriVerify
  simp only [pcsObs, pcsMaxW, pcsMaxOpen] at hk' hcol hopen hbeta hqpw hm1 hm2 hm3 hprep hql hvc
  cases po with
  | noPreprocessed =>
    obtain ⟨rfl, rfl⟩ : io3 = .nil ∧ prows = .nil := hprep
    rw [hio] at h2
    simp only [h1, h2, hcpo, h4, pow2NatSmall, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio, hm1, hm2,
      hm3, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]
  | somePreprocessed rd =>
    simp only [PrepRows] at hprep
    obtain ⟨boP, rfl, rfl, hmp⟩ := hprep
    rw [hio] at h2
    simp only [h1, h2, hcpo, h4, pow2NatSmall, prepCnt, hk', hcol, hopen, hbeta, hqpw, hg', hfit, hio, hm1, hm2,
      hm3, hmp, hql, hvc, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Nat.one_ne_zero, beq_iff_eq]

end Refine.Pcs
