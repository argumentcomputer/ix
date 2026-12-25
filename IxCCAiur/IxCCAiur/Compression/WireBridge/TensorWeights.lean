import IxCCAiur.Compression.WireBridge.PcsRun

/-! # The tensor weights, mirror against CertiFRI (`WireBridge.TensorWeights`)

The mirror expands `r₀, …, r_{k-1}` into the multilinear weights of length `len` with
`tensorWeightsLoop`, doubling the list until the next doubling would pass `len`, then appending
the first `len - curLen` scaled weights and stopping. CertiFRI's `tensorWeightsList` folds
`tensorStep len` (double, then truncate to `len`) over every challenge. Once the list has `len`
entries a further `tensorStep` changes nothing (`foldl_tensorStep_full`), so the two agree in the
field model (`tensorWeights_model`).

CertiFRI's query check reads the weights of its schedule, not only the challenges, so the
agreement of challenges with the mirror's is strengthened by `WeightsAgree`: the weights are the
tensor weights of the challenges, at CertiFRI's widest matrix and largest number of openings at
one height. The challenges CertiFRI's transcript draws satisfy it (`pcsChallenges_weightsAgree`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Lists in the field model -/

theorem extGlListToList_append : ∀ xs ys : ExtGlList,
    extGlListToList (extGlListAppend xs ys) = extGlListToList xs ++ extGlListToList ys
  | .nil, _ => rfl
  | .cons x rest, ys => by
    simp only [extGlListAppend, extGlListToList, extGlListToList_append rest ys, List.cons_append]

theorem extGlListToList_scale (r : ExtGl) : ∀ ws : ExtGlList,
    (extGlListToList (scaleExtList ws r)).map toF3 =
      (extGlListToList ws).map (fun w => toF3 r * toF3 w)
  | .nil => rfl
  | .cons w rest => by
    simp only [scaleExtList, extGlListToList, List.map_cons, extGlListToList_scale r rest,
      toF3_extMul, mul_comm (toF3 w)]

theorem extGlListToList_take : ∀ (ws : ExtGlList) (n : Nat),
    extGlListToList (takeExtList ws n) = (extGlListToList ws).take n
  | _, 0 => by simp [takeExtList, extGlListToList]
  | .nil, n + 1 => by simp [takeExtList, extGlListToList]
  | .cons w rest, n + 1 => by
    simp only [takeExtList, extGlListToList, List.take_succ_cons, extGlListToList_take rest n]

theorem map_toF3_of_lrel : ∀ {xs : List ExtGl} {l : List GoldilocksExt3}, LRel ExtRel xs l →
    xs.map toF3 = l.map GoldilocksExt3.toModel
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h id
  | _ :: _, [], h => absurd h id
  | _ :: _, _ :: _, ⟨hx, hs⟩ => by
    simp only [List.map_cons, toF3_of_extRel hx, map_toF3_of_lrel hs]

/-! ## The weights -/

theorem map_scale_model {L : List ExtGl} {acc : List GoldilocksExt3} {r : ExtGl}
    {c : GoldilocksExt3} (h : L.map toF3 = acc.map GoldilocksExt3.toModel)
    (hrc : toF3 r = GoldilocksExt3.toModel c) :
    L.map (fun w => toF3 r * toF3 w) = acc.map (GoldilocksExt3.toModel ∘ fun w => c * w) := by
  have h1 : L.map (fun w => toF3 r * toF3 w) = (L.map toF3).map (fun x => toF3 r * x) := by
    rw [List.map_map]; rfl
  rw [h1, h, List.map_map, hrc]
  apply List.map_congr_left
  intro w _
  simp only [Function.comp_apply, GoldilocksExt3.toModel_mul]

theorem length_tensorStep_full {len : Nat} {acc : List GoldilocksExt3} (h : acc.length = len)
    (r : GoldilocksExt3) : tensorStep len acc r = acc := by
  unfold tensorStep
  rw [List.take_append_of_le_length (by omega), ← h, List.take_length]

/-- A list of `len` weights is a fixed point of `tensorStep len`. -/
theorem foldl_tensorStep_full {len : Nat} : ∀ (cs : List GoldilocksExt3)
    (acc : List GoldilocksExt3), acc.length = len → cs.foldl (tensorStep len) acc = acc
  | [], _, _ => rfl
  | r :: rest, acc, h => by
    rw [List.foldl_cons, length_tensorStep_full h r, foldl_tensorStep_full rest acc h]

theorem length_extGlListToList : ∀ xs : ExtGlList, (extGlListToList xs).length = extGlListLen xs
  | .nil => rfl
  | .cons _ r => by
    simp only [extGlListToList, extGlListLen, List.length_cons, length_extGlListToList r]
    omega

/-- **`tensorWeightsLoop` is `tensorStep` folded**, in the field model: from a list of `curLen`
weights, `curLen ≤ target`, with the model of `acc`, under challenges with the model of `cs`. -/
theorem tensorWeightsLoop_model (target : Nat) :
    ∀ (chals : ExtGlList) (cs : List GoldilocksExt3) (ws : ExtGlList) (acc : List GoldilocksExt3)
      (curLen : Nat),
      (extGlListToList chals).map toF3 = cs.map GoldilocksExt3.toModel →
      (extGlListToList ws).map toF3 = acc.map GoldilocksExt3.toModel →
      acc.length = curLen → curLen ≤ target →
      (extGlListToList (tensorWeightsLoop chals ws curLen target)).map toF3 =
        (cs.foldl (tensorStep target) acc).map GoldilocksExt3.toModel
  | .nil, cs, ws, acc, curLen, hc, hw, _, _ => by
    cases cs with
    | nil => exact hw
    | cons _ _ => simp [extGlListToList] at hc
  | .cons r rest, cs, ws, acc, curLen, hc, hw, hlen, hle => by
    cases cs with
    | nil => simp [extGlListToList] at hc
    | cons c cs =>
    simp only [extGlListToList, List.map_cons, List.cons.injEq] at hc
    obtain ⟨hrc, hc⟩ := hc
    rw [List.foldl_cons]
    unfold tensorWeightsLoop
    dsimp only
    by_cases hlt : curLen < target - curLen
    · rw [ite_eq_left hlt]
      have hstep : tensorStep target acc c = acc ++ acc.map (fun w => c * w) := by
        unfold tensorStep
        rw [List.take_of_length_le (by simp; omega)]
      apply tensorWeightsLoop_model target rest cs _ _ (curLen + curLen) hc _ (by simp [hstep]; omega)
        (by omega)
      rw [hstep, extGlListToList_append, List.map_append, List.map_append, hw,
        extGlListToList_scale, List.map_map]
      exact congrArg _ (map_scale_model hw hrc)
    · rw [ite_eq_right hlt]
      have hstep : tensorStep target acc c =
          acc ++ (acc.take (target - curLen)).map (fun w => c * w) := by
        unfold tensorStep
        rw [List.take_append, List.take_of_length_le (by omega), ← List.map_take, hlen]
      rw [foldl_tensorStep_full cs _ (by rw [hstep]; simp; omega), hstep,
        extGlListToList_append, List.map_append, List.map_append, hw, extGlListToList_scale,
        extGlListToList_take, List.map_map]
      have hwt : ((extGlListToList ws).take (target - curLen)).map toF3 =
          (acc.take (target - curLen)).map GoldilocksExt3.toModel := by
        rw [List.map_take, hw, List.map_take]
      exact congrArg _ (map_scale_model hwt hrc)

/-- **The mirror's tensor weights are CertiFRI's**, in the field model. -/
theorem tensorWeights_model (chals : ExtGlList) (cs : List GoldilocksExt3) (len : Nat)
    (hc : (extGlListToList chals).map toF3 = cs.map GoldilocksExt3.toModel) :
    (extGlListToList (CompressWrapPure.tensorWeights chals len)).map toF3 =
      (tensorWeightsList cs len).map GoldilocksExt3.toModel := by
  unfold CompressWrapPure.tensorWeights tensorWeightsList
  by_cases hl : len = 0
  · simp [hl, extGlListToList]
  · rw [ite_eq_right (by simpa using hl), ite_eq_right hl]
    exact tensorWeightsLoop_model len chals cs _ [1] 1 hc
      (by simp [extGlListToList, toF3_extOne, GoldilocksExt3.toModel_one]) rfl (by omega)

/-! ## Agreeing weights -/

/-- CertiFRI tensor challenges whose schedule's weights are the tensor weights of its
challenges, at the widest matrix and at the largest number of openings at one height of the
claims, as `TensorSchedule.sample` builds them. -/
def WeightsAgree (params : FriParams) (claims : PcsClaims)
    (ch : TensorChallenges GoldilocksExt3) : Prop :=
  ch.schedule.colWeights = Fri.tensorWeights ch.schedule.colChallenges (maxWidth (claimShape claims)) ∧
    ch.schedule.openWeights = Fri.tensorWeights ch.schedule.openChallenges
      (maxOpeningsPerHeight params.logBlowup (claimShape claims))

/-- **The challenges of CertiFRI's PCS run agree on the weights.** -/
theorem pcsChallenges_weightsAgree (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    WeightsAgree params claims (pcsChallenges s params claims proof) :=
  ⟨rfl, rfl⟩

/-- **The queries at the mirror's challenges**, for CertiFRI challenges that agree with the
mirror's and whose weights are the tensor weights of their challenges. -/
def PcsQueriesAgreeW (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch → WeightsAgree params claims ch →
    (pcsResults params claims proof ch).all (·.ok) = true

/-- **The commit-phase commitments at the mirror's challenges**, for CertiFRI challenges that
agree with the mirror's and whose weights are the tensor weights of their challenges. -/
def PcsCommitsAgreeW (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ ch : TensorChallenges GoldilocksExt3, ChalAgree a ch → WeightsAgree params claims ch →
    commitChecks v6FriMmcs params.numQueries (logMaxHeight params.logBlowup (claimShape claims))
      (numRounds params (claimShape claims)) proof.commitPhaseCommits proof.commitPhaseOpenings
      ch.indices ((pcsResults params claims proof ch).map (·.rows)) = true

theorem pcsQueriesAgree_of_W {a : PcsArgs} {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (h : PcsQueriesAgree a params claims proof) :
    PcsQueriesAgreeW a params claims proof :=
  fun ch hag _ => h ch hag

/-- **`PcsRun` from an accepted mirror PCS check**, with the query and commit-phase agreements
taken at challenges that also agree on the weights. -/
theorem pcsRun_of_agreeW {a : PcsArgs} (hacc : a.Accepts)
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
    (hin : PcsInputAgree a params claims proof) (hq : PcsQueriesAgreeW a params claims proof)
    (hc : PcsCommitsAgreeW a params claims proof) :
    PcsRun s params claims proof := by
  obtain ⟨hpow, hag⟩ := pcsChallenges_agree hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32
    hqb32 hsd hne htc hlay hwb hbuf
  have hw := pcsChallenges_weightsAgree s params claims proof
  exact ⟨hpow, hin _ hag, hq _ hag hw, hc _ hag hw⟩

end WireBridge
