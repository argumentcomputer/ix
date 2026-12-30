import IxCCAiur.Compression.WireBridge.TensorWeights
import CryptixProofs.CertiFRI.Exec.Stark.VerifierZkBin

/-! # One query of CertiFRI's tensor check from the mirror's (`WireBridge.PcsQueries`)

CertiFRI's `checkQueryTensor` accepts a query when four checks pass: the opened rows have their
matrices' widths (`widthsOk`), no opening point is the query's point (`distinct`), a constant
final polynomial meets a zero reduced opening at the final height (`constOk`), and the fold
chain ends on the final polynomial's value (`finalOk`).

`checkQueryTensor_ok_of_mirror` derives the last two from a query the mirror accepts, folding by
two from its first bucket through its roll-in buckets, when CertiFRI's reduced openings `ros`
of that query agree with the mirror's finalized buckets: the first bucket carries `ros[0]` and
the roll-in buckets are related to the rest by `RollRel`. The fold chain is then
`verifyQueryMulti_foldChainMulti` on the binary schedule, which is CertiFRI's `foldChain`
(`foldChainMulti_replicate_one`); the final value is `evalFinalPoly_eq_horner` at
`xFinal_eq_domainPoint`; `constOk` is `certiFriConstOk_of_rollRel`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Index bits -/

/-- Valid index bits are the low bits of their value. -/
theorem bitsOfNat_bitsToNum : ∀ bits : BitList, ValidBits bits →
    bitsOfNat (bitListLen bits) (bitsToNum bits) = bits
  | .nil, _ => rfl
  | .cons b rest, ⟨hb, hrest⟩ => by
    have ih := bitsOfNat_bitsToNum rest hrest
    have hl : bitListLen (.cons b rest) = bitListLen rest + 1 := by
      simp only [bitListLen]; omega
    rw [hl, bitsOfNat]
    simp only [bitsToNum]
    have h2 : (b + bitsToNum rest + bitsToNum rest) % 2 = b := by omega
    have h3 : (b + bitsToNum rest + bitsToNum rest) / 2 = bitsToNum rest := by omega
    rw [h2, h3, ih]

/-! ## The mirror's fold chain accepts with `ok = 1` -/

theorem verifyQueryMulti_ok01 : ∀ (openings : ExtGlListList) (folded : ExtGl) (betas : ExtGlList)
    (arities : NatList) (domIdx : BitList) (logCur : Nat) (roRest : RollBucketList)
    (logFinal maxLogArity : Nat),
    (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal
      maxLogArity).ok = 0 ∨
    (verifyQueryMulti folded betas openings arities domIdx logCur roRest logFinal
      maxLogArity).ok = 1
  | .nil, folded, betas, arities, domIdx, logCur, roRest, logFinal, maxLogArity => by
    unfold verifyQueryMulti
    iterate 8 (all_goals ((try dsimp only); (try split)))
    all_goals first | exact Or.inl rfl | exact Or.inr rfl
  | .cons sibs rest, folded, betas, arities, domIdx, logCur, roRest, logFinal, maxLogArity => by
    unfold verifyQueryMulti
    iterate 8 (all_goals ((try dsimp only); (try split)))
    all_goals first
      | exact Or.inl rfl
      | exact verifyQueryMulti_ok01 rest _ _ _ _ _ _ _ _

/-! ## One query -/

/-- CertiFRI's reduced openings of query `t` at index `index`, one per level, as
`checkQueryTensor` computes them. -/
def queryRos (params : FriParams) (shape : ClaimShape) (levels : Nat → List OpeningRef)
    (sched : TensorSchedule GoldilocksExt3) (points values : Array GoldilocksExt3)
    (proof : PcsProof) (t index : Nat) : Array GoldilocksExt3 :=
  reducedOpeningsTensor (F := Goldilocks) (logMaxHeight params.logBlowup shape)
    (numRounds params shape) levels sched points values (queryRows proof t) index

theorem sum_replicate_one (R : Nat) : (List.replicate R 1).sum = R := by
  simp

theorem getD_singleton_zero (x : GoldilocksExt3) : (#[x] : Array GoldilocksExt3).getD 0 0 = x :=
  rfl

/-- **One query of `checkQueryTensor` from the mirror's.** Take a query the mirror accepts on
the binary schedule of `R` rounds from the first domain of log-size `R + logBlowup` down to
`logBlowup` (`logFinalPolyLen = 0`): its fold chain `verifyQueryMulti` from the first bucket
`b0` through the roll-in buckets `roRest`, at the bits of `index`, under folding challenges and
sibling values related to CertiFRI's, accepts and ends on the value of the final polynomial,
and no bucket at height `logBlowup` carries a nonzero reduced opening. If CertiFRI's reduced
openings of the query agree with the buckets (`b0` carries `ros[0]`, `RollRel` for the rest),
the opened rows have their widths and no opening point is the query's point, CertiFRI accepts
the query. -/
theorem checkQueryTensor_ok_of_mirror {params : FriParams} {shape : ClaimShape}
    {levels : Nat → List OpeningRef} {points values : Array GoldilocksExt3} {proof : PcsProof}
    {ch : TensorChallenges GoldilocksExt3} {t index R : Nat}
    (hn : logMaxHeight params.logBlowup shape = R + params.logBlowup)
    (hn32 : R + params.logBlowup ≤ 32) (hlf : params.logFinalPolyLen = 0)
    {b0 : RollBucket} {roRest : RollBucketList} {betasM finalPolyM : ExtGlList}
    {qSibs : ExtGlListList} {las : NatList} {maxLogArity : Nat}
    (hlas : natListToList las = List.replicate R 1)
    (hb0h : b0.height = R + params.logBlowup)
    (h0 : b0.ro = extGlOf
      ((queryRos params shape levels ch.schedule points values proof t index).getD 0 0))
    (hroll : RollRel (R + params.logBlowup) (List.replicate R 1) roRest
      ((queryRos params shape levels ch.schedule points values proof t index).toList.drop 1))
    (hz : ZeroAt params.logBlowup (.cons b0 roRest))
    (hbet : LRel ExtRel (extGlListToList betasM) ch.betas.toList)
    (hsib : LRel ExtListRel (extGlListListToList qSibs)
      ((List.range R).map fun i => #[sibling proof i t]))
    (hfp : ExtListRel finalPolyM proof.finalPoly)
    (hvq : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat (R + params.logBlowup) index)
      (R + params.logBlowup) roRest params.logBlowup maxLogArity).ok ≠ 0)
    (hfin : extEq (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat (R + params.logBlowup) index)
        (R + params.logBlowup) roRest params.logBlowup maxLogArity).folded
      (evalFinalPoly finalPolyM (glExpByBits (glTwoAdicGen params.logBlowup)
        (bitListRevOnto (verifyQueryMulti b0.ro betasM qSibs las
          (bitsOfNat (R + params.logBlowup) index) (R + params.logBlowup) roRest
          params.logBlowup maxLogArity).remBits .nil))) = 1)
    (hwid : (openingRefs params.logBlowup shape).all (fun o =>
      (openedRow (queryRows proof t) o.batch o.matrix).size == o.width) = true)
    (hdis : (pointRefs params.logBlowup shape).zipIdx.all (fun (p, pointIdx) =>
      !(points.getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup shape)
          (logMaxHeight params.logBlowup shape - p.logHeight)
          (index >>> (logMaxHeight params.logBlowup shape - p.logHeight)) == 0)) = true) :
    (checkQueryTensor (F := Goldilocks) params shape levels points values proof ch t index).ok
      = true := by
  have hR : numRounds params shape = R := by
    unfold numRounds FriParams.logFinalHeight
    omega
  set ros := queryRos params shape levels ch.schedule points values proof t index with hros
  set sibs : Nat → Array GoldilocksExt3 := fun i => #[sibling proof i t] with hsibs
  have hok1 : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat (R + params.logBlowup) index)
      (R + params.logBlowup) roRest params.logBlowup maxLogArity).ok = 1 := by
    rcases verifyQueryMulti_ok01 qSibs b0.ro betasM las (bitsOfNat (R + params.logBlowup) index)
      (R + params.logBlowup) roRest params.logBlowup maxLogArity with h | h
    · exact absurd h hvq
    · exact h
  have hc0 : cumLogArity (List.replicate R 1) 0 = 0 := rfl
  have hf0 : (foldChainMulti (F := Goldilocks) (R + params.logBlowup) (List.replicate R 1) ros sibs
      ch.betas index 0).1 = ros.getD 0 0 := rfl
  obtain ⟨hfold, hrem, -⟩ := verifyQueryMulti_foldChainMulti (R + params.logBlowup) index
    params.logBlowup maxLogArity hn32 (List.replicate R 1) ros sibs ch.betas R 0 qSibs betasM las
    roRest (by simp) (by rw [hc0]; omega) (by rw [List.drop_zero]; exact hlas)
    (by rw [List.drop_zero]; exact hbet) (by simpa [hsibs] using hsib)
    (by rw [hc0, Nat.sub_zero]; exact hroll)
    (by rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0]; exact hok1)
  rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0, List.length_replicate] at hfold
  rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0, sum_replicate_one] at hrem
  have hchain := foldChainMulti_replicate_one (F := Goldilocks) (R + params.logBlowup) R ros sibs
    ch.betas index R (Nat.le_refl R)
  have hsibfun : (fun j => (sibs j).getD 0 0) = fun j => sibling proof j t := rfl
  rw [hsibfun] at hchain
  have hchain1 := congrArg Prod.fst hchain
  dsimp only at hchain1
  rw [hfold, hrem, xFinal_eq_domainPoint (R + params.logBlowup) R params.logBlowup (index >>> R)
    rfl hn32, evalFinalPoly_eq_horner finalPolyM proof.finalPoly hfp, hchain1] at hfin
  have hfinM := (toF3_eq_iff _ _).mpr hfin
  rw [toF3_extGlOf, toF3_extGlOf] at hfinM
  have hconst := certiFriConstOk_of_rollRel hlf hz hb0h h0 hroll
    (by rw [sum_replicate_one])
  rw [List.length_replicate] at hconst
  unfold checkQueryTensor
  dsimp only
  rw [show reducedOpeningsTensor (F := Goldilocks) (logMaxHeight params.logBlowup shape)
    (numRounds params shape) levels ch.schedule points values (queryRows proof t) index = ros
    from rfl]
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨hwid, hdis⟩, ?_⟩, ?_⟩
  · rw [hR]; exact hconst
  · rw [hR, hn]
    exact (GoldilocksExt3.beq_iff_toModel _ _).mpr hfinM

end WireBridge
