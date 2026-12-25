import IxCCAiur.Compression.WireBridge.AcceptBatch
import IxCCAiur.Compression.WireBridge.ShapeChecks

/-! # The opening proof of a shard from the mirror's PCS check (`WireBridge.PcsBridge`)

`shardOkPinned` checks the opening proof of a shard with `verifyClaimsFromTensorMultiArity` when the
profile folds with variable arity and with `verifyClaimsFromTensor` otherwise, on the claims
`openingClaimsPinned`. For a shard the mirror's `verifyShardWithFloor` accepts and whose opening
proof passes `mirrorShapeOk`:

* **The arity** (`multiArity_eq_false`): `foldScheduleOk` sets the key's `maxLogArity` to `1`, so
  the profile's `multiArity` is false and the check is `verifyClaimsFromTensor`.
* **The decomposition** (`verifyClaimsFromTensor_of_parts`): `verifyClaimsFromTensor` is
  `widthsUniform`, then `Fri.shapeOk`, then the six conjuncts of `verifyWithTensor` at the
  challenges `transcriptFromTensor` draws. Two of them, one query index per query and each in the
  first domain, hold for every run of the challenger (`pcsChallenges_indices`).
* **The proof's shape** (`friShapeOk_of_mirror`): every conjunct of `Fri.shapeOk` that reads the
  parameters or the opening proof follows from the mirror: a query and binary folding
  (`checkSecurityFloor`, `foldScheduleOk`), the first domain within the field (`tensorCapOk`),
  one commitment, one grinding witness and one commit-phase step per round with the round count
  of `scheduleOfShape` (`pcsFriVerify`'s count checks, `schedule_eq_scheduleOfShape`), one binary
  sibling per query in every step (`verifyCommitMulti`, `foldScheduleOk`), a final polynomial of
  `2 ^ logFinalPolyLen` coefficients, and rows for every query in every input batch
  (`mmcsVerifyMulti`'s count check).

What is left is stated as two hypotheses on CertiFRI's decoded objects:

* `claimsShapeOk`, a runnable check on the claims and the opening proof: the conjuncts of
  `verifyClaimsFromTensor` and `Fri.shapeOk` that read the layout of `openingClaimsPinned`
  (uniform widths, a matrix and an opening point per matrix, the counts of points and values, one
  input batch per commitment with one row per matrix), and that the claims' log-degrees are the
  proof's (`ShapeDegrees`, which fixes the round count);
* `PcsRun`, the checks of `verifyWithTensor` at CertiFRI's challenges other than the count and
  range of the query indices (`pcsChallenges_indices`): the proof-of-work checks of
  `transcriptFromTensor`, the input commitments (`inputChecks` with `prunedMmcs`), every query's
  checks (`checkQueryTensor`) and the commit-phase commitments (`commitChecks`).

`pcs_of_checks` composes them for one shard, and `verifyBatchBytesPinned_of_checks` restates
`verifyBatchBytesPinned_of_obligations` with `ShardChecks` in place of `ShardObligations`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire

/-- The opening claims of a shard. -/
abbrev PcsClaims := Array (CommitmentOpening GoldilocksExt3 Digest)

/-- The opening proof of a shard as `decodeBatchPinned` reads it. -/
abbrev PcsProof :=
  Cryptix.CertiFRI.FriProof Goldilocks GoldilocksExt3 Digest (PrunedPaths Digest) (PrunedPaths Digest)

/-! ## The arity -/

theorem toPinnedSystem_fri {k : Key} {sys : System Goldilocks Digest}
    (h : k.toPinnedSystem = some sys) : sys.fri = k.params.toFriParams := by
  unfold Key.toPinnedSystem at h
  split at h
  · unfold Key.buildSystem at h
    split at h
    · cases h
    · obtain ⟨commit, -, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  · cases h

/-- With `maxLogArity = 1` the Aiur profile folds by two only. -/
theorem multiArity_eq_false {m : SysKey} {k : Key} (hrel : SysKeyRel m k)
    (h1 : m.params.maxLogArity = 1) :
    (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity = false := by
  have h : k.params.maxLogArity = 1 := hrel.1.2.2.2.1 ▸ h1
  show decide (1 < k.params.toFriParams.maxLogArity) = false
  simp [KeyParams.toFriParams, h]

/-! ## The decomposition -/

/-- The challenges of CertiFRI's PCS run from the state `s`. -/
def pcsChallenges (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : TensorChallenges GoldilocksExt3 :=
  transcriptFromTensor challenger3V6Batch s params (claimShape claims) (claimValues claims) proof

/-- The results of CertiFRI's query checks at the challenges `ch`. -/
def pcsResults (params : FriParams) (claims : PcsClaims) (proof : PcsProof)
    (ch : TensorChallenges GoldilocksExt3) : Array (QueryResult GoldilocksExt3) :=
  Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensor (F := Goldilocks) params (claimShape claims)
      (fun j => (Array.ofFn (n := numRounds params (claimShape claims) + 1) fun j =>
        levelOpenings params.logBlowup (claimShape claims)
          (logMaxHeight params.logBlowup (claimShape claims)) j.val).getD j [])
      (claimPoints claims) (claimValues claims) proof ch t.val (ch.indices.getD t.val 0)

/-- The challenger draws `count` indices, each below `2 ^ bits`. -/
theorem sampleIndices_v6 (bits : Nat) : ∀ (count : Nat) (st : Cryptix.CertiFRI.P3.ChallengerState),
    (challenger3V6Batch.sampleIndices bits count st).length = count ∧
      ∀ x ∈ challenger3V6Batch.sampleIndices bits count st, x < 2 ^ bits
  | 0, _ => ⟨rfl, fun _ h => by cases h⟩
  | count + 1, st => by
    rw [Challenger.sampleIndices]
    obtain ⟨hl, hlt⟩ := sampleIndices_v6 bits count (challenger3V6Batch.sampleBits st bits).2
    refine ⟨by rw [List.length_cons, hl], fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact Nat.mod_lt _ (Nat.two_pow_pos bits)
    · exact hlt x hx

theorem getD_toArray_mem {l : List Nat} {t : Nat} (ht : t < l.length) :
    l.toArray.getD t 0 ∈ l := by
  rw [array_getD_of_lt _ (by simpa using ht)]
  simp [List.getElem_mem]

/-- **The query indices of `pcsChallenges`**: one per query, each in the first domain. -/
theorem pcsChallenges_indices (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams)
    (claims : PcsClaims) (proof : PcsProof) :
    (pcsChallenges s params claims proof).indices.size = params.numQueries ∧
      ∀ t, t < params.numQueries → (pcsChallenges s params claims proof).indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims) := by
  obtain ⟨st, hst⟩ : ∃ st, (pcsChallenges s params claims proof).indices =
      (challenger3V6Batch.sampleIndices (logMaxHeight params.logBlowup (claimShape claims))
        params.numQueries st).toArray := ⟨_, rfl⟩
  obtain ⟨hl, hlt⟩ := sampleIndices_v6 (logMaxHeight params.logBlowup (claimShape claims))
    params.numQueries st
  rw [hst]
  refine ⟨by rw [List.size_toArray, hl], fun t ht => ?_⟩
  exact hlt _ (getD_toArray_mem (hl.symm ▸ ht))

/-- **The checks of `verifyWithTensor`** at the challenges of `pcsChallenges`, other than the
count and the range of the query indices (`pcsChallenges_indices`): the proof-of-work checks, the
input commitments, every query's own checks and the commit-phase commitments. -/
structure PcsRun (s : Cryptix.CertiFRI.P3.ChallengerState) (params : FriParams) (claims : PcsClaims)
    (proof : PcsProof) : Prop where
  powOk : (pcsChallenges s params claims proof).powOk = true
  input : inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
    proof.inputOpenings (pcsChallenges s params claims proof).indices = true
  queries : (pcsResults params claims proof (pcsChallenges s params claims proof)).all (·.ok)
    = true
  commits : commitChecks v6FriMmcs params.numQueries
    (logMaxHeight params.logBlowup (claimShape claims)) (numRounds params (claimShape claims))
    proof.commitPhaseCommits proof.commitPhaseOpenings
    (pcsChallenges s params claims proof).indices
    ((pcsResults params claims proof (pcsChallenges s params claims proof)).map (·.rows)) = true

/-- **`verifyClaimsFromTensor`, conjunct by conjunct.** -/
theorem verifyClaimsFromTensor_of_parts {s : Cryptix.CertiFRI.P3.ChallengerState} {params : FriParams}
    {claims : PcsClaims} {proof : PcsProof} (hw : widthsUniform claims = true)
    (hs : Fri.shapeOk (F := Goldilocks) params (claimShape claims) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) proof = true)
    (hr : PcsRun s params claims proof) :
    verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch s params claims proof
      = true := by
  have hlt : (List.range params.numQueries).all (fun t =>
      decide ((pcsChallenges s params claims proof).indices.getD t 0 <
        2 ^ logMaxHeight params.logBlowup (claimShape claims))) = true := by
    rw [List.all_eq_true]
    intro t ht
    exact decide_eq_true ((pcsChallenges_indices s params claims proof).2 t (List.mem_range.mp ht))
  have hn : ((pcsChallenges s params claims proof).indices.size == params.numQueries) = true :=
    beq_iff_eq.mpr (pcsChallenges_indices s params claims proof).1
  show (widthsUniform claims && (Fri.shapeOk (F := Goldilocks) params (claimShape claims)
      (claims.map (·.commitment)) (claimPoints claims) (claimValues claims) proof &&
    ((pcsChallenges s params claims proof).powOk
      && ((pcsChallenges s params claims proof).indices.size == params.numQueries)
      && (List.range params.numQueries).all (fun t =>
        decide ((pcsChallenges s params claims proof).indices.getD t 0 <
          2 ^ logMaxHeight params.logBlowup (claimShape claims)))
      && inputChecks v6InputMmcs params (claimShape claims) (claims.map (·.commitment))
        proof.inputOpenings (pcsChallenges s params claims proof).indices
      && (pcsResults params claims proof (pcsChallenges s params claims proof)).all (·.ok)
      && commitChecks v6FriMmcs params.numQueries
        (logMaxHeight params.logBlowup (claimShape claims)) (numRounds params (claimShape claims))
        proof.commitPhaseCommits proof.commitPhaseOpenings
        (pcsChallenges s params claims proof).indices
        ((pcsResults params claims proof (pcsChallenges s params claims proof)).map
          (·.rows))))) = true
  rw [hw, hs, hr.powOk, hn, hlt, hr.input, hr.queries, hr.commits]
  rfl

/-! ## The remaining shape checks on CertiFRI's objects -/

/-- **The layout of the claims**, a runnable check on CertiFRI's claims and opening proof: the
conjuncts of `verifyClaimsFromTensor` and `Fri.shapeOk` that read the claims' layout (uniform
widths, a matrix, an opening point per matrix, the counts of points and of values, one input
batch per commitment with one row per matrix at every query), and that the claims' log-degrees
are the shard's `logDegrees` (`ShapeDegrees`). -/
def claimsShapeOk (params : FriParams) (logDegrees : Array Nat) (claims : PcsClaims)
    (proof : PcsProof) : Bool :=
  widthsUniform claims
    && !(claimShape claims).flatten.isEmpty
    && (claimShape claims).flatten.all (fun m => m.numPoints != 0)
    && ((claimPoints claims).size == (pointRefs params.logBlowup (claimShape claims)).length)
    && ((claimValues claims).size == (claimRefs params.logBlowup (claimShape claims)).length)
    && (proof.inputOpenings.size == (claimShape claims).length)
    && (List.range (claimShape claims).length).all (fun b =>
      match proof.inputOpenings[b]? with
      | some o => o.openedValues.all (·.size == ((claimShape claims).getD b []).length)
      | none => false)
    && (claimShape claims).flatten.all (fun m => decide (m.logDegree ∈ logDegrees.toList))
    && logDegrees.toList.all (fun d => (claimShape claims).flatten.any (·.logDegree == d))

/-! ## Counts of the mirror's lists -/

theorem len_merkleCapListToList : ∀ l : MerkleCapList,
    (merkleCapListToList l).length = merkleCapListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [merkleCapListToList, merkleCapListLen, List.length_cons, len_merkleCapListToList r]
    omega

theorem len_commitStepListToList : ∀ l : CommitPhaseMultiStepList,
    (commitStepListToList l).length = commitStepListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [commitStepListToList, commitStepListLen, List.length_cons,
      len_commitStepListToList r]
    omega

theorem len_extGlListToList : ∀ l : ExtGlList, (extGlListToList l).length = extGlListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [extGlListToList, extGlListLen, List.length_cons, len_extGlListToList r]
    omega

theorem len_extGlListListToList : ∀ l : ExtGlListList,
    (extGlListListToList l).length = extGlListListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [extGlListListToList, extGlListListLen, List.length_cons,
      len_extGlListListToList r]
    omega

theorem len_u64List3ToList : ∀ l : U64List3, (u64List3ToList l).length = u64List3Len l
  | .nil => rfl
  | .cons _ r => by
    simp only [u64List3ToList, u64List3Len, List.length_cons, len_u64List3ToList r]
    omega

theorem bitListListLen_dropIndexBits (n : Nat) : ∀ l : BitListList,
    bitListListLen (dropIndexBits l n) = bitListListLen l
  | .nil => rfl
  | .cons _ r => by
    simp only [dropIndexBits, bitListListLen, bitListListLen_dropIndexBits n r]

theorem pcs_lrel_mem {α β : Type} {R : α → β → Prop} :
    ∀ {as : List α} {bs : List β}, LRel R as bs → ∀ {b : β}, b ∈ bs → ∃ a ∈ as, R a b
  | [], [], _, _, hb => by cases hb
  | [], _ :: _, h, _, _ => absurd h id
  | _ :: _, [], h, _, _ => absurd h id
  | a :: _, _ :: _, ⟨hr, hrs⟩, b, hb => by
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨a, List.mem_cons_self, hr⟩
    · obtain ⟨a', ha', hr'⟩ := pcs_lrel_mem hrs hb
      exact ⟨a', List.mem_cons_of_mem _ ha', hr'⟩

/-! ## The counts the mirror's PCS check makes -/

/-- An accepted MMCS check has one row set per query index. -/
theorem mmcsVerifyMulti_len {cap : DigestBytesList} {rows : U64List3} {lhs : NatList}
    {indices : BitListList} {proof : DigestBytesList} {logMax : Nat}
    (h : mmcsVerifyMulti cap rows lhs indices proof logMax ≠ 0) :
    u64List3Len rows = bitListListLen indices := by
  unfold mmcsVerifyMulti at h
  by_cases hl : (u64List3Len rows != bitListListLen indices) = true
  · rw [ite_eq_left hl] at h; exact absurd rfl h
  · simpa using hl

/-- Every step an accepted `verifyCommitMulti` walks has one sibling row per query index. -/
theorem verifyCommitMulti_sibs : ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList)
    (rows : U64List3) (indices : BitListList) (logCur maxLogArity : Nat),
    verifyCommitMulti steps comms rows indices logCur maxLogArity = 1 →
    ∀ st ∈ commitStepListToList steps, extGlListListLen st.siblingValues = bitListListLen indices
  | .nil, _, _, _, _, _, _ => by simp [commitStepListToList]
  | .cons _ _, .nil, _, _, _, _, h => by simp [verifyCommitMulti] at h
  | .cons st srest, .cons c crest, rows, indices, logCur, mla, h => by
    intro st' hst'
    simp only [verifyCommitMulti] at h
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
    by_cases h4 : (mmcsVerifyMulti c (peelRoundRows rows).roundRows
        (.cons (logCur - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (logCur - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    simp only [commitStepListToList, List.mem_cons] at hst'
    rcases hst' with rfl | hst'
    · simpa using h2
    · rw [verifyCommitMulti_sibs srest crest _ _ _ _ h st' hst', bitListListLen_dropIndexBits]

/-- **The counts of an accepted PCS run**: every input batch has rows for `numQueries` queries,
and every commit-phase step has `numQueries` sibling rows. -/
theorem pcsFriVerify_counts {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    (∀ o ∈ batchOpeningListToList opening.inputOpenings, u64List3Len o.openedValues = numQueries)
      ∧ ∀ st ∈ commitStepListToList opening.commitPhaseOpenings,
        extGlListListLen st.siblingValues = numQueries := by
  unfold pcsFriVerify at hok
  dsimp only at hok
  have hstep : ∀ {c : Prop} [Decidable c] {t : Nat}, (if c then 0 else t) = 1 → t = 1 := by
    intro c _ t h
    by_cases hc : c
    · rw [ite_eq_left hc] at h; cases h
    · rw [ite_eq_right hc] at h; exact h
  have hok := hstep (hstep (hstep (hstep (hstep hok))))
  generalize hcolEq : sampleExtN _ _ = colRes at hok
  by_cases hcol0 : colRes.ok = 0
  · simp [hcol0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hcol0)] at hok
  generalize hopenEq : sampleExtN colRes.state _ = openRes at hok
  by_cases hopen0 : openRes.ok = 0
  · simp [hopen0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hopen0)] at hok
  generalize hbetaEq : pcsBetas openRes.state.input opening.commitPhaseCommits
    opening.commitPowWitnesses commitPowBits = betaRes at hok
  by_cases hbeta0 : betaRes.ok = 0
  · simp [hbeta0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hbeta0)] at hok
  generalize hqpwEq : pcsCheckWitness _ opening.queryPowWitness queryPowBits = qpwRes at hok
  by_cases hqpw0 : qpwRes.ok = 0
  · simp [hqpw0] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hqpw0)] at hok
  set logGmax := sumNatList (extractStepArities opening.commitPhaseOpenings) +
    (logBlowup + logFinalPolyLen)
  by_cases hgm : logGmax ≥ 33
  · rw [ite_eq_left hgm] at hok; cases hok
  rw [ite_eq_right hgm] at hok
  by_cases hhf : heightsFit logDegrees logBlowup logGmax = 0
  · simp [hhf] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hhf)] at hok
  set indices := sampleQueryIndices qpwRes.state numQueries logGmax
  have hlen : bitListListLen indices = numQueries := bitListListLen_sampleQueryIndices _ _ _
  have hsteps : ∀ (allRows : U64List3), verifyCommitMulti opening.commitPhaseOpenings
      opening.commitPhaseCommits allRows indices logGmax maxLogArity = 1 →
      ∀ st ∈ commitStepListToList opening.commitPhaseOpenings,
        extGlListListLen st.siblingValues = numQueries := fun _ h st hst =>
    (verifyCommitMulti_sibs _ _ _ _ _ _ h st hst).trans hlen
  cases hio : opening.inputOpenings with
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
  set hall := heightsAll logDegrees logBlowup
  by_cases hs1 : mmcsVerifyMulti s1c boS1.openedValues hall indices boS1.openingProof logGmax = 0
  · simp [hs1] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
  by_cases hs2 : mmcsVerifyMulti s2c boS2.openedValues hall indices boS2.openingProof logGmax = 0
  · simp [hs2] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
  by_cases hsq : mmcsVerifyMulti qc boQ.openedValues hall indices boQ.openingProof logGmax = 0
  · simp [hsq] at hok
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at hok
  have l1 := (mmcsVerifyMulti_len hs1).trans hlen
  have l2 := (mmcsVerifyMulti_len hs2).trans hlen
  have l3 := (mmcsVerifyMulti_len hsq).trans hlen
  cases hpo : prepOpt with
  | noPreprocessed =>
    subst hpo
    cases io3 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      have hv : verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits
          qLoop.allRows indices logGmax maxLogArity = 1 := by simpa [hq0] using hok
      refine ⟨fun o ho => ?_, hsteps _ hv⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact l1
      · exact l2
      · exact l3
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      by_cases hp0 : mmcsVerifyMulti prepCommit boP.openedValues
          (heightsPrep logDegrees logBlowup prepIndices)
          (dropIndexBits indices
            (logGmax - heightsMax (heightsPrep logDegrees logBlowup prepIndices)))
          boP.openingProof (heightsMax (heightsPrep logDegrees logBlowup prepIndices)) = 0
      · simp [hp0] at hok
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      have l4 := (mmcsVerifyMulti_len hp0).trans ((bitListListLen_dropIndexBits _ _).trans hlen)
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      have hv : verifyCommitMulti opening.commitPhaseOpenings opening.commitPhaseCommits
          qLoop.allRows indices logGmax maxLogArity = 1 := by simpa [hq0] using hok
      refine ⟨fun o ho => ?_, hsteps _ hv⟩
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact l1
      · exact l2
      · exact l3
      · exact l4

/-! ## `Fri.shapeOk` from the mirror -/

/-- **`Fri.shapeOk` from the mirror.** For a shard the mirror accepts, whose opening proof passes
`mirrorShapeOk`, with claims that pass `claimsShapeOk` and `tensorCapOk`, CertiFRI's shape check
of the related opening proof passes. -/
theorem friShapeOk_of_mirror {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {claims : PcsClaims}
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true) :
    Fri.shapeOk (F := Goldilocks) sys.fri (claimShape claims) (claims.map (·.commitment))
      (claimPoints claims) (claimValues claims) P.openingProof = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pins).ok = 1
    from hok)
  have hpcs := hsa.pcs_accepted
  obtain ⟨hcIn, hcSt⟩ := pcsFriVerify_counts hpcs.raw_accepted
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  obtain ⟨hma1, -, hstepsB⟩ := (foldScheduleOk_spec _ _).mp hsch
  obtain ⟨hlfp0, -⟩ := (finalPolyConstOk_spec _ _).mp hf
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  have hlfp : sys.fri.logFinalPolyLen = m.params.logFinalPolyLen := by
    rw [hfri, hrel.1.2.2.1]; rfl
  have hmla : sys.fri.maxLogArity = m.params.maxLogArity := by rw [hfri, hrel.1.2.2.2.1]; rfl
  have hnq : sys.fri.numQueries = m.params.numQueries := by rw [hfri, hrel.1.2.2.2.2.1]; rfl
  simp only [claimsShapeOk, Bool.and_eq_true] at hcl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨-, hflat⟩, hnp⟩, hpts⟩, hvals⟩, hio⟩, hrows⟩, hdeg1⟩, hdeg2⟩ := hcl
  have htc' := htc
  simp only [tensorCapOk, Bool.and_eq_true, decide_eq_true_eq] at htc'
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  have hsd : ShapeDegrees p.logDegrees (claimShape claims) := by
    constructor
    · intro x hx
      rw [hLD]
      exact of_decide_eq_true (List.all_eq_true.mp hdeg1 x hx)
    · intro d hd'
      rw [hLD] at hd'
      obtain ⟨x, hx, hxd⟩ := List.any_eq_true.mp (List.all_eq_true.mp hdeg2 d hd')
      exact ⟨x, hx, beq_iff_eq.mp hxd⟩
  have hne : p.logDegrees ≠ .nil := by
    intro h0
    have hf0 : (claimShape claims).flatten ≠ [] := by simpa using hflat
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hf0
    have := hsd.1 x hx
    rw [h0] at this
    simp [natListToList] at this
  obtain ⟨-, hR, -⟩ := schedule_eq_scheduleOfShape hd hf hsch hlb hlfp hmla hsd hne
  obtain ⟨hFcaps, hFwit, hFio, hFsteps, hFfin, -⟩ := hP.2.2.2.2.2.2.1
  have hcaps : P.openingProof.commitPhaseCommits.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFcaps.length_eq, len_merkleCapListToList]; rfl
  have hwit : P.openingProof.commitPowWitnesses.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFwit.length_eq, ← u64ListLen_eq, hpcs.commitPow_count]; rfl
  have hops : P.openingProof.commitPhaseOpenings.size = proofNumRounds p.openingProof := by
    rw [← Array.length_toList, ← hFsteps.length_eq, len_commitStepListToList,
      hpcs.commitOpen_count]; rfl
  have hfin : P.openingProof.finalPoly.size = sys.fri.finalPolyLen := by
    rw [← Array.length_toList, ← hFfin.length_eq, len_extGlListToList, hpcs.finalPoly_len,
      FriParams.finalPolyLen, hlfp]
  have htwo : TwoAdicOps.twoAdicity (F := Goldilocks) = 32 := rfl
  unfold Fri.shapeOk
  simp only [Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, hflat⟩, ?_⟩, ?_⟩, ?_⟩, hpts⟩, hvals⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
    beq_iff_eq.mpr hfin⟩, hio⟩, ?_⟩
  · rw [bne_iff_ne, hnq]; have := hsa.securityFloor.numQueries_pos; omega
  · rw [bne_iff_ne, hmla, hma1]; decide
  · rw [List.all_eq_true]
    intro x hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨List.all_eq_true.mp hnp x hx, ?_⟩
    rw [FriParams.logFinalHeight, hlfp, hlfp0]
    omega
  · exact decide_eq_true (htc'.1.trans (le_of_eq htwo.symm))
  · rw [beq_iff_eq]; simp [claimShape]
  · rw [beq_iff_eq, hcaps, hR]
  · rw [beq_iff_eq, hwit, hR]
  · rw [beq_iff_eq, hops, hR]
  · rw [Array.all_eq_true]
    intro i hi
    have hmem : P.openingProof.commitPhaseOpenings[i] ∈ P.openingProof.commitPhaseOpenings.toList :=
      Array.getElem_mem_toList hi
    obtain ⟨st, hst, hsr⟩ := pcs_lrel_mem hFsteps hmem
    obtain ⟨hla, hsib⟩ := hstepsB st hst
    obtain ⟨hlaR, hsibR, -⟩ := hsr
    simp only [Bool.and_eq_true, beq_iff_eq]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [← hlaR, hla]
    · rw [← Array.length_toList, ← hsibR.length_eq, len_extGlListListToList, hcSt st hst, hnq]
    · rw [Array.all_eq_true]
      intro j hj
      have hmj := Array.getElem_mem_toList hj
      obtain ⟨sib, hsibm, hsibr⟩ := pcs_lrel_mem hsibR hmj
      obtain ⟨e, rfl⟩ := hsib sib hsibm
      have := hsibr.length_eq
      simp only [extGlListToList, List.length_cons, List.length_nil, Nat.zero_add,
        Array.length_toList] at this
      simp [← this]
  · rw [List.all_eq_true]
    intro b hb
    have hb' := List.all_eq_true.mp hrows b hb
    cases hob : P.openingProof.inputOpenings[b]? with
    | none => rw [hob] at hb'; cases hb'
    | some o =>
      rw [hob] at hb'
      simp only [Bool.and_eq_true, beq_iff_eq]
      refine ⟨?_, hb'⟩
      have hmo : o ∈ P.openingProof.inputOpenings.toList :=
        Array.mem_toList_iff.mpr (Array.mem_of_getElem? hob)
      obtain ⟨mo, hmo', hor⟩ := pcs_lrel_mem hFio hmo
      rw [← Array.length_toList, ← hor.1.length_eq, len_u64List3ToList, hcIn mo hmo', hnq]

/-! ## One shard -/

/-- **The PCS check of one shard from the mirror.** For a shard the mirror's
`verifyShardWithFloor` accepts, whose opening proof passes `mirrorShapeOk`, the PCS conjunct of
`checkAfterChallengesPinned` holds on claims that pass `tensorCapOk` and `claimsShapeOk`, given
`PcsRun` from the state `s`. -/
theorem pcs_of_checks {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hs : k.toPinnedSystem = some sys)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pins : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pins).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P) {s : Cryptix.CertiFRI.P3.ChallengerState}
    {claims : PcsClaims} {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP p.logDegrees m.params.logBlowup m.params.logFinalPolyLen
      m.params.maxLogArity p.openingProof = true)
    (htc : tensorCapOk sys.fri (claimShape claims) = true)
    (hcl : claimsShapeOk sys.fri P.logDegrees claims P.openingProof = true)
    (hrun : PcsRun s sys.fri claims P.openingProof) :
    (if (Ix.Cert.MultiStark.Pinned.aiurProfile k).multiArity then
        verifyClaimsFromTensorMultiArity v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof
      else
        verifyClaimsFromTensor v6InputMmcs v6FriMmcs challenger3V6Batch s sys.fri claims
          P.openingProof) = true := by
  obtain ⟨-, -, -, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  rw [multiArity_eq_false hrel ((foldScheduleOk_spec _ _).mp hsch).1]
  have hw : widthsUniform claims = true := by
    simp only [claimsShapeOk, Bool.and_eq_true] at hcl
    exact hcl.1.1.1.1.1.1.1.1
  exact verifyClaimsFromTensor_of_parts hw
    (friShapeOk_of_mirror hrel hs hok hP hshape htc hcl) hrun

/-! ## The batch -/

/-- The shape checks of the mirror's PCS inputs for the shard `p` under the key `m`, at the widths
of its active circuits. -/
def shardMirrorShapeOk (m : SysKey) (p : StarkWire.ShardProof) : Bool :=
  mirrorShapeOk (keyMainWidths (selectActiveCircuits m.circuits p.active).circuits)
    (keyStage2Widths (selectActiveCircuits m.circuits p.active).circuits)
    (keyQuotientWidths (selectActiveCircuits m.circuits p.active).circuits)
    (keyPrepWidths (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices)
    p.logDegrees m.params.logBlowup m.params.logFinalPolyLen m.params.maxLogArity p.openingProof

/-- What one shard needs beyond the mirror's acceptance, with the PCS check replaced: the
conjuncts of `ShardObligations` other than `pcs`, the runnable checks `shardMirrorShapeOk` (on the
mirror's shard) and `claimsShapeOk` (on CertiFRI's claims), and `PcsRun`. -/
structure ShardChecksQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (m : SysKey) (sys : System Goldilocks Digest) (p : StarkWire.ShardProof)
    (P : Wire.ShardProof) (pinsA : Array (Array GoldilocksExt3)) (z0 : GoldilocksExt3)
    (s : Cryptix.CertiFRI.P3.ChallengerState) (shard : Nat) : Prop where
  bufSize : (challenger3V6Batch.observeAll (challenger3V6Batch.observe s (observeNat shard))
    (secondMessage P)).input.size ≤ 1024 * 2 ^ 64
  prep : PrepAligned m sys p P
  shape : Stark.shapeOkWith qlog sys P = true
  zeta : zetaOk P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    = true
  pinPoint : pinningPointOk sys.fri.logBlowup P z0 = true
  tensorCap : tensorCapOk sys.fri (claimShape (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA)) = true
  mirrorShape : shardMirrorShapeOk m p = true
  claims : claimsShapeOk sys.fri P.logDegrees (openingClaimsPinned sys P
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
    z0 pinsA) P.openingProof = true
  run : PcsRun
    (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).state
    sys.fri (openingClaimsPinned sys P
      (mainChallenges challenger3V6Batch (challenger3V6Batch.observe s (observeNat shard)) P).zeta
      z0 pinsA) P.openingProof

/-- What the batch needs beyond the mirror's acceptance: as `BatchObligations`, with
`ShardChecks` for every shard. -/
structure BatchChecksQ (qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat)
    (k : Key) (m : SysKey) (sys : System Goldilocks Digest)
    (mb : StarkWire.BatchProof) (a : PinnedBatch) : Prop where
  firstSize : (challenger3V6Batch.observeAll (v6BatchInit k)
    (batchFirstMessage sys a.batch.preamble)).input.size ≤ 1024 * 2 ^ 64
  pinnedSize : (challenger3V6Batch.observeAll (zOf (v6BatchInit k) sys a).2
    (pinnedMessage a.pinned)).input.size ≤ 1024 * 2 ^ 64
  residual : (a.batch.proofs.foldl (fun total proof => total + residual proof)
    (messagesAccumulator (lcOf (v6BatchInit k) sys a).1 (lcOf (v6BatchInit k) sys a).2.1
      (msgsOf a)).2 == 0) = true
  shards : ∀ (i : Nat) (p : StarkWire.ShardProof) (P : Wire.ShardProof),
    (shardProofListToList mb.proofs)[i]? = some p → a.batch.proofs[i]? = some P →
    ShardChecksQ qlog m sys p P (a.pinned.getD i #[]) (zOf (v6BatchInit k) sys a).1
      (lcOf (v6BatchInit k) sys a).2.2 i

/-- `ShardChecksQ` with the shipped shape check. -/
abbrev ShardChecks := ShardChecksQ Stark.quotientLog

/-- `BatchChecksQ` with the shipped shape check. -/
abbrev BatchChecks := BatchChecksQ Stark.quotientLog

/-- `BatchChecks` give `BatchObligations` for a batch the root verifier accepts. -/
theorem batchObligations_of_checks {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S)
    (hc : BatchChecksQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    BatchObligationsQ qlog k (readSystem (ofBytes kb.data.toList)).val S
      (readBatchProof 1 (ofBytes pb.data.toList)).val a := by
  obtain ⟨hpin, -, -⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨-, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  refine ⟨hc.firstSize, hc.pinnedSize, hc.residual, fun i p P hp hP' => ?_⟩
  have hci := hc.shards i p P hp hP'
  have hip : i < (shardProofListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs).length :=
    (List.getElem?_eq_some_iff.mp hp).1
  have hih : i < (shardHeaderListToList
      (readBatchProof 1 (ofBytes pb.data.toList)).val.headers).length := by
    rw [← shardHeaderListLen_eq, ← hplen, shardProofListLen_eq]
    exact hip
  have hok := verifyShards_at _ _ _ _ _ _ _ _ _ hne0 i _ _ (List.getElem?_eq_getElem hih) hp
  rw [Nat.zero_add] at hok
  obtain ⟨P', hP1, hPrel⟩ := lrel_getElem_some hrelB.1.2.2 hp
  have hP'' : a.batch.proofs.toList[i]? = some P := by
    rw [Array.getElem?_toList]; exact hP'
  rw [hP''] at hP1
  cases hP1
  exact ⟨hci.bufSize, hci.prep, hci.shape, hci.zeta, hci.pinPoint, hci.tensorCap,
    pcs_of_checks hrel hS hok hPrel hci.mirrorShape hci.tensorCap hci.claims hci.run⟩

/-- **The pinned byte-level verifier from the root verifier, with the PCS check reduced.** As
`verifyBatchBytesPinned_of_obligations`, with `BatchChecks` in place of `BatchObligations`: every
shard's PCS check is replaced by the runnable checks `shardMirrorShapeOk` and `claimsShapeOk` and
the checks `PcsRun` of `verifyWithTensor` at CertiFRI's challenges. -/
theorem verifyBatchBytesPinned_of_checks
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecks k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinned kb cb pb = true :=
  verifyBatchBytesPinned_of_obligations hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks hacc hk hkey ha hS (hc a S ha hS)


/-- `verifyBatchBytesPinned_of_checks` for `Pinned.verifyBatchBytesPinnedQ qlog`. -/
theorem verifyBatchBytesPinnedQ_of_checks {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    (hunseg : Ix.Cert.MultiStark.Pinned.keyHasUnsegmentedRom k = false)
    (hwt : keyRowWeightsMirrorOk k = true)
    (hcov : ∀ a, decodeBatchPinned pb = some a → preambleClaimsOk k a.batch.preamble = true)
    (hK : ∀ kc ∈ k.circuits.toList, GraphEarlier kc.graph.nodes ∧ 1 ≤ kc.lookupGroupSize ∧
      kc.maxConstraintDegree ≤ 33)
    (hc : ∀ a S, decodeBatchPinned pb = some a → k.toPinnedSystem = some S →
      BatchChecksQ qlog k (readSystem (ofBytes kb.data.toList)).val S
        (readBatchProof 1 (ofBytes pb.data.toList)).val a) :
    Ix.Cert.MultiStark.Pinned.verifyBatchBytesPinnedQ qlog kb cb
      (Ix.Cert.MultiStark.Pinned.proofMessagesBytes pb) pb = true :=
  verifyBatchBytesPinnedQ_of_obligations hacc hk hkey hunseg hwt hcov hK fun a S ha hS =>
    batchObligations_of_checks hacc hk hkey ha hS (hc a S ha hS)

end WireBridge
