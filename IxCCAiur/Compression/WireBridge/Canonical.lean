import IxCCAiur.Compression.WireBridge.MmcsCanonical

/-! # An accepted batch is canonical (`WireBridge.Canonical`)

`readBatchProof_decodeBatchPinned` (`WireBridge.Batch`) needs `BatchCanonical`: the four fields
the mirror's decoder reads more permissively than CertiFRI's hold their CertiFRI form. Every one
of them is enforced by the mirror's verifier, so `BatchCanonical` follows from acceptance:

* **activation bytes** (`HeaderOk`, `ShardOk`): `verifyShard` runs `assertBits` on the proof's
  bitmap and requires the header's bitmap to be the proof's;
* **proof-of-work witnesses**: `pcsCheckWitness` rejects a witness `≥ p` (`PcsFriAccepted`);
* **opened base-field values**: the opened rows of every input commitment are hashed by
  `mmcsVerifyMulti`, whose leaf hash rejects a word `≥ p` (`WireBridge.MmcsCanonical`), once the
  query loop has matched every query's rows with the matrices (`queryLoop_len`);
* **no present but empty fixed round**: a key with a fixed-trace commitment has a circuit with a
  fixed trace (`readSystem`'s `trailerOk`), every such circuit is active (`selectActivePrep`),
  and `oodLoop` reads one fixed matrix for it.

`verifyBatch_batchCanonical` is the statement on a decoded batch, `verifyRootBytesWithFloor_canonical`
the one on the bytes of the root verifier.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec

/-! ## Rows per query -/

theorem openBatch2pt_len :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      (openBatch2pt buckets lb lds rows opened colWs).ok ≠ 0 →
      u64ListListLen rows = natListLen lds
  | _, _, .nil, rows, opened, _, h => by
    cases rows <;> cases opened <;> simp_all [openBatch2pt, u64ListListLen, natListLen]
  | b, lb, .cons ld ldr, rows, opened, cw, h => by
    cases rows with
    | nil => cases opened <;> simp [openBatch2pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch2pt] at h
      | cons mat opr =>
        simp only [openBatch2pt] at h
        split at h
        · split at h
          · simp at h
          · simp only [u64ListListLen, natListLen, openBatch2pt_len _ _ ldr br opr cw h]
        · simp at h

theorem openBatch3pt_len :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      (openBatch3pt buckets lb lds rows opened colWs).ok ≠ 0 →
      u64ListListLen rows = natListLen lds
  | _, _, .nil, rows, opened, _, h => by
    cases rows <;> cases opened <;> simp_all [openBatch3pt, u64ListListLen, natListLen]
  | b, lb, .cons ld ldr, rows, opened, cw, h => by
    cases rows with
    | nil => cases opened <;> simp [openBatch3pt] at h
    | cons px br =>
      cases opened with
      | nil => simp [openBatch3pt] at h
      | cons mat opr =>
        simp only [openBatch3pt] at h
        split at h
        · split at h
          · simp at h
          · simp only [u64ListListLen, natListLen, openBatch3pt_len _ _ ldr br opr cw h]
        · simp at h

theorem openQuotient_len :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (rows : U64ListList)
      (opened : OpenedRound) (colWs : ExtGlList),
      (openQuotient buckets lb lds rows opened colWs).ok ≠ 0 →
      u64ListListLen rows = natListLen lds
  | _, _, .nil, rows, opened, _, h => by
    cases rows <;> cases opened <;> simp_all [openQuotient, u64ListListLen, natListLen]
  | b, lb, .cons ld ldr, rows, opened, cw, h => by
    cases rows with
    | nil => cases opened <;> simp [openQuotient] at h
    | cons px br =>
      cases opened with
      | nil => simp [openQuotient] at h
      | cons mat opr =>
        simp only [openQuotient] at h
        split at h
        · split at h
          · simp at h
          · simp only [u64ListListLen, natListLen, openQuotient_len _ _ ldr br opr cw h]
        · simp at h

theorem openPrep_len :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (pis : OptIdxList) (rows : U64ListList)
      (round : OpenedRound) (colWs : ExtGlList),
      (openPrep buckets lb lds pis rows round colWs).ok ≠ 0 →
      u64ListListLen rows = natListLen (heightsPrep lds lb pis)
  | _, _, .nil, pis, rows, round, _, h => by
    cases pis <;> cases rows <;> cases round <;>
      simp_all [openPrep, heightsPrep, u64ListListLen, natListLen]
  | b, lb, .cons ld ldr, pis, rows, round, cw, h => by
    cases pis with
    | nil => simp [openPrep] at h
    | cons pi pir =>
      cases pi with
      | noIdx =>
        simp only [openPrep] at h
        simpa only [heightsPrep] using openPrep_len b lb ldr pir rows round cw h
      | someIdx i =>
        cases rows with
        | nil => cases round <;> simp [openPrep] at h
        | cons px br =>
          cases round with
          | nil => simp [openPrep] at h
          | cons mat rr =>
            simp only [openPrep] at h
            split at h
            · split at h
              · simp at h
              · simp only [heightsPrep, u64ListListLen, natListLen,
                  openPrep_len _ _ ldr pir br rr cw h]
            · simp at h

theorem openPrep3pt_len :
    ∀ (buckets : BucketList) (lb : Nat) (lds : NatList) (pis : OptIdxList) (rows : U64ListList)
      (round : OpenedRound) (colWs : ExtGlList),
      (openPrep3pt buckets lb lds pis rows round colWs).ok ≠ 0 →
      u64ListListLen rows = natListLen (heightsPrep lds lb pis)
  | _, _, .nil, pis, rows, round, _, h => by
    cases pis <;> cases rows <;> cases round <;>
      simp_all [openPrep3pt, heightsPrep, u64ListListLen, natListLen]
  | b, lb, .cons ld ldr, pis, rows, round, cw, h => by
    cases pis with
    | nil => simp [openPrep3pt] at h
    | cons pi pir =>
      cases pi with
      | noIdx =>
        simp only [openPrep3pt] at h
        simpa only [heightsPrep] using openPrep3pt_len b lb ldr pir rows round cw h
      | someIdx i =>
        cases rows with
        | nil => cases round <;> simp [openPrep3pt] at h
        | cons px br =>
          cases round with
          | nil => simp [openPrep3pt] at h
          | cons mat rr =>
            simp only [openPrep3pt] at h
            split at h
            · split at h
              · simp at h
              · simp only [heightsPrep, u64ListListLen, natListLen,
                  openPrep3pt_len _ _ ldr pir br rr cw h]
            · simp at h

/-- One accepted query opens one row per active circuit in each of the three trace rounds, and
one row per fixed trace in the fixed round. -/
theorem verifyOneQuery_len {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0) :
    u64ListListLen rowsS1 = natListLen logDegrees ∧
      u64ListListLen rowsS2 = natListLen logDegrees ∧
      u64ListListLen rowsQ = natListLen logDegrees ∧
      (∀ r, prepOpt = .somePreprocessed r →
        u64ListListLen rowsP = natListLen (heightsPrep logDegrees logBlowup prepIndices)) := by
  unfold verifyOneQuery at h
  dsimp only at h
  generalize hb1 : (if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs) = b1 at h
  generalize hb2 : openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h
  generalize hb3 : openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h
  generalize hb4 : openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs
    pinning = b4 at h
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  by_cases c2 : b2.ok = 0
  · simp [c1, c2] at h
  by_cases c3 : b3.ok = 0
  · simp [c1, c2, c3] at h
  by_cases c4 : b4.ok = 0
  · simp [c1, c2, c3, c4] at h
  subst hb4 hb3 hb2
  refine ⟨?_, openBatch2pt_len _ _ _ _ _ _ c2, openQuotient_len _ _ _ _ _ _ c3, fun r hr => ?_⟩
  · by_cases hp : pinning = 1
    · simp only [hp, beq_self_eq_true, ↓reduceIte] at hb1
      subst hb1
      exact openBatch3pt_len _ _ _ _ _ _ c1
    · have hp' : (pinning == 1) = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte] at hb1
      subst hb1
      exact openBatch2pt_len _ _ _ _ _ _ c1
  · subst hr
    simp only [openPrepBatch] at c4
    by_cases hp : pinning = 1
    · simp only [hp, beq_self_eq_true, ↓reduceIte] at c4
      exact openPrep3pt_len _ _ _ _ _ _ _ c4
    · have hp' : (pinning == 1) = false := by simpa using hp
      simp only [hp', Bool.false_eq_true, ↓reduceIte] at c4
      exact openPrep_len _ _ _ _ _ _ _ c4

/-- An accepted query loop opens, in every query, one row per active circuit in each trace round
and one row per fixed trace in the fixed round. -/
theorem queryLoop_len (arities : NatList) (initBuckets : BucketList)
    (heightInfos : HeightInfoList) (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound)
    (prepOpt : PreprocessedOpt) (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
    (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
    (pinning : Nat) (z0 : ExtGl) :
    ∀ (indices : BitListList) (s1rows s2rows qrows prows : U64List3) (stepSibs : OpenedRound),
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        maxLogArity betas finalPoly pinning z0).ok ≠ 0 →
      (∀ q ∈ u64List3ToList s1rows, u64ListListLen q = natListLen logDegrees) ∧
      (∀ q ∈ u64List3ToList s2rows, u64ListListLen q = natListLen logDegrees) ∧
      (∀ q ∈ u64List3ToList qrows, u64ListListLen q = natListLen logDegrees) ∧
      (∀ r, prepOpt = .somePreprocessed r → ∀ q ∈ u64List3ToList prows,
        u64ListListLen q = natListLen (heightsPrep logDegrees logBlowup prepIndices))
  | .nil, s1rows, s2rows, qrows, prows, _, h => by
    cases s1rows <;> cases s2rows <;> cases qrows <;> cases prows <;>
      simp_all [queryLoop, u64List3ToList]
  | .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, h => by
    cases s1rows with
    | nil => simp [queryLoop] at h
    | cons rS1 s1rest =>
    cases s2rows with
    | nil => simp [queryLoop] at h
    | cons rS2 s2rest =>
    cases qrows with
    | nil => simp [queryLoop] at h
    | cons rQ qrest =>
    cases hpo : prepOpt with
    | noPreprocessed =>
      have hq : (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]
      have ht : (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
          initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
          logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
          z0).ok ≠ 0 := by
        intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
      have hl := verifyOneQuery_len hq
      have ih := queryLoop_len arities initBuckets heightInfos colWs stage1 stage2 qOpened
        .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas
        finalPoly pinning z0 irest s1rest s2rest qrest prows _ ht
      refine ⟨?_, ?_, ?_, fun r hr => by cases hr⟩
      · intro q hq'
        simp only [u64List3ToList, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact hl.1
        · exact ih.1 q hq'
      · intro q hq'
        simp only [u64List3ToList, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact hl.2.1
        · exact ih.2.1 q hq'
      · intro q hq'
        simp only [u64List3ToList, List.mem_cons] at hq'
        rcases hq' with rfl | hq'
        · exact hl.2.2.1
        · exact ih.2.2.1 q hq'
    | somePreprocessed round =>
      cases prows with
      | nil => exfalso; apply h; simp [queryLoop, hpo]
      | cons rp rpr =>
        have hq : (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]
        have ht : (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
            prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
            pinning z0).ok ≠ 0 := by
          intro hz; apply h; simp [queryLoop, hpo, hz]; split <;> rfl
        have hl := verifyOneQuery_len hq
        have ih := queryLoop_len arities initBuckets heightInfos colWs stage1 stage2 qOpened
          (.somePreprocessed round) prepIndices logDegrees zeta logBlowup logGmax logFinal
          maxLogArity betas finalPoly pinning z0 irest s1rest s2rest qrest rpr _ ht
        refine ⟨?_, ?_, ?_, fun r hr => ?_⟩
        · intro q hq'
          simp only [u64List3ToList, List.mem_cons] at hq'
          rcases hq' with rfl | hq'
          · exact hl.1
          · exact ih.1 q hq'
        · intro q hq'
          simp only [u64List3ToList, List.mem_cons] at hq'
          rcases hq' with rfl | hq'
          · exact hl.2.1
          · exact ih.2.1 q hq'
        · intro q hq'
          simp only [u64List3ToList, List.mem_cons] at hq'
          rcases hq' with rfl | hq'
          · exact hl.2.2.1
          · exact ih.2.2.1 q hq'
        · intro q hq'
          simp only [u64List3ToList, List.mem_cons] at hq'
          rcases hq' with rfl | hq'
          · exact hl.2.2.2 round rfl
          · exact ih.2.2.2 r hr q hq'

/-! ## Query indices -/

theorem validBits_byteBitsOnto (b : Nat) {tail : BitList} (ht : ValidBits tail) :
    ValidBits (byteBitsOnto b tail) := by
  unfold byteBitsOnto
  simp only [ValidBits]
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, ht⟩

theorem bitListLen_byteBitsOnto (b : Nat) (tail : BitList) :
    bitListLen (byteBitsOnto b tail) = 8 + bitListLen tail := by
  unfold byteBitsOnto
  simp only [bitListLen]; omega

theorem takeBits_valid :
    ∀ (n : Nat) (bits : BitList), ValidBits bits → n ≤ bitListLen bits →
      bitListLen (takeBits bits n) = n ∧ ValidBits (takeBits bits n)
  | 0, _, _, _ => ⟨rfl, trivial⟩
  | n + 1, .nil, _, hle => by simp [bitListLen] at hle
  | n + 1, .cons b rest, ⟨hb, hrest⟩, hle => by
    have ih := takeBits_valid n rest hrest (by simp [bitListLen] at hle; omega)
    simp only [takeBits, bitListLen, ValidBits]
    exact ⟨by rw [ih.1]; omega, hb, ih.2⟩

theorem chSampleBits_valid (st : ChallengerState) {n : Nat} (hn : n ≤ 32) :
    bitListLen (chSampleBits st n).bits = n ∧ ValidBits (chSampleBits st n).bits := by
  unfold chSampleBits
  dsimp only
  apply takeBits_valid
  · exact validBits_byteBitsOnto _ (validBits_byteBitsOnto _ (validBits_byteBitsOnto _
      (validBits_byteBitsOnto _ trivial)))
  · simp only [bitListLen_byteBitsOnto, bitListLen]; omega

theorem sampleQueryIndices_valid {logGmax : Nat} (hle : logGmax ≤ 32) :
    ∀ (st : ChallengerState) (n : Nat),
      ValidQueryIndices logGmax (sampleQueryIndices st n logGmax)
  | _, 0 => trivial
  | st, n + 1 => by
    simp only [sampleQueryIndices, ValidQueryIndices]
    obtain ⟨hl, hv⟩ := chSampleBits_valid st hle
    exact ⟨hv, hl, sampleQueryIndices_valid hle _ n⟩

theorem bitListDrop_valid :
    ∀ (d : Nat) (bits : BitList), ValidBits bits →
      bitListLen (bitListDrop d bits) = bitListLen bits - d ∧ ValidBits (bitListDrop d bits)
  | 0, bits, hv => ⟨by simp [bitListDrop], by simpa [bitListDrop] using hv⟩
  | d + 1, .nil, _ => ⟨by simp [bitListDrop, bitListLen], trivial⟩
  | d + 1, .cons _ rest, ⟨_, hv⟩ => by
    obtain ⟨hl, hv'⟩ := bitListDrop_valid d rest hv
    simp only [bitListDrop, bitListLen]
    exact ⟨by rw [hl]; omega, hv'⟩

theorem dropIndexBits_valid (d : Nat) :
    ∀ {L : Nat} (indices : BitListList), ValidQueryIndices L indices →
      ValidQueryIndices (L - d) (dropIndexBits indices d)
  | _, .nil, _ => trivial
  | L, .cons bits rest, ⟨hv, hl, hr⟩ => by
    simp only [dropIndexBits, ValidQueryIndices]
    obtain ⟨hl', hv'⟩ := bitListDrop_valid d bits hv
    exact ⟨hv', by rw [hl', hl], dropIndexBits_valid d rest hr⟩

/-! ## Heights -/

theorem natInList_cons {x h : Nat} {rest : NatList} :
    natInList (.cons x rest) h = 1 ↔ x = h ∨ natInList rest h = 1 := by
  simp only [natInList]
  split
  · rename_i hx; simp only [beq_iff_eq] at hx; simp [hx]
  · rename_i hx; simp only [beq_iff_eq] at hx; simp [hx]

theorem heightsFit_le (logBlowup logGmax : Nat) :
    ∀ lds : NatList, heightsFit lds logBlowup logGmax ≠ 0 →
      ∀ ld, natInList lds ld = 1 → ld + logBlowup ≤ logGmax
  | .nil, _, _, hm => by simp [natInList] at hm
  | .cons d rest, hok, ld, hm => by
    unfold heightsFit at hok
    split at hok
    · rename_i hle
      rcases natInList_cons.mp hm with rfl | hm
      · exact hle
      · exact heightsFit_le logBlowup logGmax rest hok ld hm
    · exact absurd rfl hok

theorem heightsAll_le {logBlowup logGmax : Nat} :
    ∀ lds : NatList, (∀ ld, natInList lds ld = 1 → ld + logBlowup ≤ logGmax) →
      ∀ h, natInList (heightsAll lds logBlowup) h = 1 → h ≤ logGmax
  | .nil, _, _, hm => by simp [heightsAll, natInList] at hm
  | .cons d rest, hall, h, hm => by
    simp only [heightsAll] at hm
    rcases natInList_cons.mp hm with rfl | hm
    · exact hall d (natInList_cons.mpr (Or.inl rfl))
    · exact heightsAll_le rest (fun ld hl => hall ld (natInList_cons.mpr (Or.inr hl))) h hm

theorem natListLen_heightsAll (logBlowup : Nat) :
    ∀ lds : NatList, natListLen (heightsAll lds logBlowup) = natListLen lds
  | .nil => rfl
  | .cons _ rest => by simp only [heightsAll, natListLen, natListLen_heightsAll logBlowup rest]

theorem heightsPrep_le {logBlowup logGmax : Nat} :
    ∀ (lds : NatList) (pis : OptIdxList), (∀ ld, natInList lds ld = 1 → ld + logBlowup ≤ logGmax) →
      ∀ h, natInList (heightsPrep lds logBlowup pis) h = 1 → h ≤ logGmax
  | .nil, _, _, _, hm => by simp [heightsPrep, natInList] at hm
  | .cons _ _, .nil, _, _, hm => by simp [heightsPrep, natInList] at hm
  | .cons d rest, .cons pi pir, hall, h, hm => by
    have hrest : ∀ ld, natInList rest ld = 1 → ld + logBlowup ≤ logGmax :=
      fun ld hl => hall ld (natInList_cons.mpr (Or.inr hl))
    cases pi with
    | noIdx =>
      simp only [heightsPrep] at hm
      exact heightsPrep_le rest pir hrest h hm
    | someIdx _ =>
      simp only [heightsPrep] at hm
      rcases natInList_cons.mp hm with rfl | hm
      · exact hall d (natInList_cons.mpr (Or.inl rfl))
      · exact heightsPrep_le rest pir hrest h hm

theorem le_heightsMax : ∀ (hs : NatList) (h : Nat), natInList hs h = 1 → h ≤ heightsMax hs
  | .nil, _, hm => by simp [natInList] at hm
  | .cons x rest, h, hm => by
    simp only [heightsMax, max2Nat]
    rcases natInList_cons.mp hm with rfl | hm
    · split <;> omega
    · have := le_heightsMax rest h hm
      split <;> omega

theorem heightsMax_le : ∀ (hs : NatList) (b : Nat), (∀ h, natInList hs h = 1 → h ≤ b) →
    heightsMax hs ≤ b
  | .nil, _, _ => Nat.zero_le _
  | .cons x rest, b, hall => by
    simp only [heightsMax, max2Nat]
    have hx := hall x (natInList_cons.mpr (Or.inl rfl))
    have hr := heightsMax_le rest b (fun h hm => hall h (natInList_cons.mpr (Or.inr hm)))
    split <;> omega

/-! ## The opened values of an accepted PCS proof -/

theorem mmcsVerifyMulti_zero_or_one (c : DigestBytesList) (r : U64List3) (l : NatList)
    (i : BitListList) (p : DigestBytesList) (m : Nat) :
    mmcsVerifyMulti c r l i p m = 0 ∨ mmcsVerifyMulti c r l i p m = 1 := by
  unfold mmcsVerifyMulti
  split
  · exact Or.inl rfl
  · dsimp only; split
    · exact Or.inl rfl
    · split
      · exact Or.inl rfl
      · split
        · exact Or.inl rfl
        · split
          · exact Or.inl rfl
          · split
            · exact Or.inl rfl
            · split
              · exact Or.inl rfl
              · split
                · exact Or.inl rfl
                · split
                  · exact Or.inl rfl
                  · split
                    · exact Or.inl rfl
                    · unfold digestBytesEq
                      split <;> [exact Or.inr rfl; exact Or.inl rfl]

theorem words3Ok_nil : Words3Ok .nil := fun _ h => by cases h

/-- **The opened values of an accepted PCS proof are canonical**: every input commitment's
opened rows (the three trace rounds and, if present, the fixed round) consist of canonical
Goldilocks words. -/
theorem pcsFriVerify_openingsOk {postZetaInput : ByteList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {opening : StarkWire.FriProof}
    {s1c s2c qc prepCommit : DigestBytesList} {prepIndices : OptIdxList}
    {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits : Nat}
    {pinning : Nat} {z0 : ExtGl}
    (hok : pcsFriVerify postZetaInput stage1 stage2 qOpened prepOpt opening
      s1c s2c qc prepCommit prepIndices logDegrees zeta
      logBlowup logFinalPolyLen maxLogArity numQueries commitPowBits queryPowBits pinning z0 = 1) :
    ∀ o ∈ batchOpeningListToList opening.inputOpenings, OpeningOk o := by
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
  have hfit := heightsFit_le logBlowup logGmax logDegrees hhf
  set hall := heightsAll logDegrees logBlowup
  set indices := sampleQueryIndices qpwRes.state numQueries logGmax
  have hvIdx : ValidQueryIndices logGmax indices := sampleQueryIndices_valid (by omega) _ _
  have hallLe : ∀ h, natInList hall h = 1 → h ≤ logGmax := heightsAll_le logDegrees hfit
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
  by_cases hs1 : mmcsVerifyMulti s1c boS1.openedValues hall indices boS1.openingProof logGmax = 0
  · simp [hs1] at hok
  have hs1_1 := (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hs1
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs1)] at hok
  by_cases hs2 : mmcsVerifyMulti s2c boS2.openedValues hall indices boS2.openingProof logGmax = 0
  · simp [hs2] at hok
  have hs2_1 := (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hs2
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hs2)] at hok
  by_cases hsq : mmcsVerifyMulti qc boQ.openedValues hall indices boQ.openingProof logGmax = 0
  · simp [hsq] at hok
  have hsq_1 := (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hsq
  rw [ite_eq_right (by rw [beq_iff_eq]; exact hsq)] at hok
  have hlenAll : natListLen hall = natListLen logDegrees := natListLen_heightsAll _ _
  have trace3 : ∀ (s1rows s2rows qrows : U64List3),
      (∀ q ∈ u64List3ToList s1rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList s2rows, u64ListListLen q = natListLen logDegrees) →
      (∀ q ∈ u64List3ToList qrows, u64ListListLen q = natListLen logDegrees) →
      s1rows = boS1.openedValues → s2rows = boS2.openedValues → qrows = boQ.openedValues →
      OpeningOk boS1 ∧ OpeningOk boS2 ∧ OpeningOk boQ := by
    intro s1rows s2rows qrows h1 h2 h3 e1 e2 e3
    subst e1 e2 e3
    exact ⟨mmcsVerifyMulti_words3Ok hvIdx hs1_1 hallLe (fun q hq => (h1 q hq).trans hlenAll.symm),
      mmcsVerifyMulti_words3Ok hvIdx hs2_1 hallLe (fun q hq => (h2 q hq).trans hlenAll.symm),
      mmcsVerifyMulti_words3Ok hvIdx hsq_1 hallLe (fun q hq => (h3 q hq).trans hlenAll.symm)⟩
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
      subst hql
      obtain ⟨h1, h2, h3, -⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact o1
      · exact o2
      · exact o3
  | somePreprocessed round =>
    subst hpo
    cases io3 with
    | nil => simp at hok
    | cons boP io4 =>
    cases io4 with
    | cons _ _ => simp at hok
    | nil =>
      dsimp only at hok
      set ph := heightsPrep logDegrees logBlowup prepIndices
      set lp := heightsMax ph
      by_cases hp0 : mmcsVerifyMulti prepCommit boP.openedValues ph
          (dropIndexBits indices (logGmax - lp)) boP.openingProof lp = 0
      · simp [hp0] at hok
      have hp1 := (mmcsVerifyMulti_zero_or_one _ _ _ _ _ _).resolve_left hp0
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      generalize hql : queryLoop indices _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = qLoop
        at hok
      by_cases hq0 : qLoop.ok = 0
      · simp [hq0] at hok
      subst hql
      obtain ⟨h1, h2, h3, h4⟩ := queryLoop_len _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        hq0
      obtain ⟨o1, o2, o3⟩ := trace3 _ _ _ h1 h2 h3 rfl rfl rfl
      have hphLe : ∀ h, natInList ph h = 1 → h ≤ logGmax :=
        heightsPrep_le logDegrees prepIndices hfit
      have hlpLe : lp ≤ logGmax := heightsMax_le ph logGmax hphLe
      have hvP : ValidQueryIndices lp (dropIndexBits indices (logGmax - lp)) := by
        have := dropIndexBits_valid (logGmax - lp) indices hvIdx
        rwa [show logGmax - (logGmax - lp) = lp by omega] at this
      have o4 : OpeningOk boP :=
        mmcsVerifyMulti_words3Ok hvP hp1 (le_heightsMax ph) (h4 round rfl)
      intro o ho
      simp only [batchOpeningListToList, List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl | rfl
      · exact o1
      · exact o2
      · exact o3
      · exact o4

/-! ## The fixed round -/

theorem readSystem_ok_zero_or_one (s : ByteList) :
    (readSystem s).ok = 0 ∨ (readSystem s).ok = 1 := by
  simp only [readSystem]
  repeat' split
  all_goals first | exact Or.inl rfl | exact Or.inr rfl


/-- A key `readSystem` accepts with a fixed-trace commitment has a circuit with a fixed trace. -/
theorem readSystem_trailer (s : ByteList) :
    (readSystem s).ok = 1 →
      trailerOk (readSystem s).val.prepCommit (readSystem s).val.circuits
        (readSystem s).val.prepIndices ≠ 0 := by
  unfold readSystem
  dsimp only
  repeat' split
  all_goals first
    | (simp; done)
    | (intro _; simp_all)

theorem rankedCount_of_trailerOk {c : DigestBytesList} {cs : SysCircuitList} {idxs : OptIdxList}
    (h : trailerOk (.someCommit c) cs idxs ≠ 0) : rankedCount idxs ≠ 0 := by
  intro h0
  apply h
  simp [trailerOk, h0]

/-- The circuits `selectActivePrep` keeps carry every fixed trace: an inactive circuit with one
is rejected. -/
theorem selectActivePrep_rankedCount :
    ∀ (pis : OptIdxList) (active : NatList), (selectActivePrep pis active).ok ≠ 0 →
      rankedCount (selectActivePrep pis active).prepIndices = rankedCount pis
  | .nil, active, h => by cases active <;> simp_all [selectActivePrep, rankedCount]
  | .cons p prest, .nil, h => by simp [selectActivePrep] at h
  | .cons p prest, .cons b arest, h => by
    by_cases hb : b = 0
    · subst hb
      cases p with
      | noIdx =>
        simp only [selectActivePrep, beq_self_eq_true, ↓reduceIte] at h ⊢
        rw [selectActivePrep_rankedCount prest arest h]
        simp [rankedCount]
      | someIdx _ => simp [selectActivePrep] at h
    · have hb' : (b == 0) = false := by simpa using hb
      simp only [selectActivePrep, hb', Bool.false_eq_true, ↓reduceIte] at h ⊢
      have ih := selectActivePrep_rankedCount prest arest h
      cases p <;> simp [rankedCount, ih]

/-- `oodLoop` reads one fixed matrix for every active circuit with a fixed trace, so it rejects an
empty fixed round when one of them has one. -/
theorem oodLoop_eq_zero_of_ranked :
    ∀ (circuits : SysCircuitList) (pis : OptIdxList), rankedCount pis ≠ 0 →
      ∀ (lds : NatList) (accs : ExtGlList) (s1 s2 q : OpenedRound) (accp lch fch alpha zeta : ExtGl),
        oodLoop circuits pis lds accs s1 s2 (.somePreprocessed .nil) q accp lch fch alpha zeta = 0
  | .nil, .nil, h, _, _, _, _, _, _, _, _, _, _ => absurd rfl h
  | .nil, .cons _ _, _, _, _, _, _, _, _, _, _, _, _ => by simp [oodLoop]
  | .cons circ rest, pis, h, lds, accs, s1, s2, q, accp, lch, fch, alpha, zeta => by
    unfold oodLoop
    split
    · rename_i pi piRest ld ldRest naccp accRest main mainNext s1Rest s2row s2next s2Rest qrow
        qRest
      cases pi with
      | someIdx _ => simp [oodPrepRows]
      | noIdx =>
        have hr : rankedCount piRest ≠ 0 := by simpa [rankedCount] using h
        simp [oodPrepRows, oodLoop_eq_zero_of_ranked rest piRest hr]
    · rfl

/-! ## One shard -/

theorem bitsOk_of_allBits : ∀ l : NatList, AllBits l → BitsOk l
  | .nil, _ => fun _ h => by cases h
  | .cons b rest, ⟨hb, hr⟩ => by
    intro e he
    simp only [natListToList, List.mem_cons] at he
    rcases he with rfl | he
    · omega
    · exact bitsOk_of_allBits rest hr e he

theorem wordsOk_of_powWitnessesValid (bits : Nat) :
    ∀ l : U64List, PowWitnessesValid bits l → WordsOk l
  | .nil, _ => fun _ h => by cases h
  | .cons w rest, ⟨hw, _, hr⟩ => wordsOk_cons.mpr ⟨hw, wordsOk_of_powWitnessesValid bits rest hr⟩

/-- **One accepted shard is canonical**: under a key whose fixed-trace commitment comes with a
circuit with a fixed trace, the shard's header and proof pass `HeaderOk` and `ShardOk`. -/
theorem verifyShard_canonical {sys : SysKey} {header : ShardHeader} {shard : Nat}
    {proof : StarkWire.ShardProof} {input : ByteList} {lch fch z0 : ExtGl} {pins : ExtGlListList}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0)
    (hok : (verifyShardWithFloor 1 sys header shard proof input lch fch z0 pins).ok = 1) :
    HeaderOk header ∧ ShardOk proof := by
  have hsa := verifyShard_core_sound (sys := sys) (header := header) (shard := shard) (proof := proof)
    (input := input) (lch := lch) (fch := fch) (z0 := z0) (pins := pins) hok
  have hbits := bitsOk_of_allBits _ hsa.active_bits
  have hpcs := hsa.pcs_accepted
  refine ⟨?_, hbits, ⟨wordsOk_of_powWitnessesValid _ _ hpcs.commitPow_valid,
    pcsFriVerify_openingsOk hpcs.raw_accepted, hpcs.queryPow_canonical_ltP⟩, ?_⟩
  · show BitsOk header.active
    rw [hsa.active_match]; exact hbits
  · cases hpo : proof.preprocessedOpened with
    | noPreprocessed => trivial
    | somePreprocessed r =>
      cases r with
      | cons _ _ => trivial
      | nil =>
        exfalso
        obtain ⟨c, hpc⟩ : ∃ c, sys.prepCommit = .someCommit c := by
          rcases hsa.prep_presence_match with ⟨_, h⟩ | ⟨c, _, hc, _⟩
          · rw [hpo] at h; cases h
          · exact ⟨c, hc⟩
        have hap : (selectActivePrep sys.prepIndices proof.active).ok ≠ 0 := by
          intro hz
          apply absurd hok
          simp [verifyShardWithFloor, hz]
        have hr : rankedCount (selectActivePrep sys.prepIndices proof.active).prepIndices ≠ 0 := by
          rw [selectActivePrep_rankedCount _ _ hap]; exact htr c hpc
        apply absurd hok
        simp [verifyShardWithFloor, hpo, oodLoop_eq_zero_of_ranked _ _ hr]

/-! ## Batches -/

theorem verifyShardsWithFloor_canonical {sys : SysKey}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0) :
    ∀ (headers : ShardHeaderList) (proofs : ShardProofList) (pinned : OpenedRound) (shard : Nat)
      (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor 1 sys headers proofs pinned shard input lch fch z0 acc).ok ≠ 0 →
      (∀ h ∈ shardHeaderListToList headers, HeaderOk h) ∧
        ∀ p ∈ shardProofListToList proofs, ShardOk p
  | .nil, .nil, _, _, _, _, _, _, _, _ =>
    ⟨fun _ h => (by cases h), fun _ h => (by cases h)⟩
  | .nil, .cons _ _, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloor] at hok
  | .cons _ _, .nil, _, _, _, _, _, _, _, hok => by simp [verifyShardsWithFloor] at hok
  | .cons h hrest, .cons p prest, pinned, shard, input, lch, fch, z0, acc, hok => by
    unfold verifyShardsWithFloor at hok
    dsimp only at hok
    by_cases hr0 : (verifyShardWithFloor 1 sys h shard p input lch fch z0 (nextPins pinned)).ok = 0
    · simp [hr0] at hok
    have hr1 := (verifyShardWithFloor_ok_zero_or_one 1 sys h shard p input lch fch z0
      (nextPins pinned)).resolve_left hr0
    rw [ite_eq_right (by rw [beq_iff_eq]; exact hr0)] at hok
    obtain ⟨hh, hp⟩ := verifyShard_canonical htr hr1
    obtain ⟨ihh, ihp⟩ := verifyShardsWithFloor_canonical htr hrest prest _ _ _ _ _ _ _ hok
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · simp only [shardHeaderListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hh
      · exact ihh x hx
    · simp only [shardProofListToList, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact ihp x hx

/-- **An accepted batch is canonical**: under a key whose fixed-trace commitment comes with a
circuit with a fixed trace (as `readSystem` checks), a batch `verifyBatch` accepts meets
`BatchCanonical`. -/
theorem verifyBatch_batchCanonical {sys : SysKey} {batch : StarkWire.BatchProof}
    (htr : ∀ c, sys.prepCommit = .someCommit c → rankedCount sys.prepIndices ≠ 0)
    (hok : (verifyBatchWithFloor 1 sys batch).ok ≠ 0) : BatchCanonical batch := by
  by_contra hC
  have hz : ∀ (input : ByteList) (lch fch z0 acc : ExtGl),
      (verifyShardsWithFloor 1 sys batch.headers batch.proofs batch.pinned 0 input lch fch z0
        acc).ok = 0 := fun input lch fch z0 acc =>
    (verifyShardsWithFloor_ok_zero_or_one 1 sys _ _ _ _ _ _ _ _ _).resolve_right fun h1 =>
      hC (verifyShardsWithFloor_canonical htr _ _ _ _ _ _ _ _ _ (by rw [h1]; decide))
  apply hok
  simp [verifyBatchWithFloor, hz]

/-- **The root verifier accepts only canonical batches**: if `verifyRootBytesWithFloor 1` accepts,
the batch it decodes from `proofBytes` (under the key's pinning flag) meets `BatchCanonical`. -/
theorem verifyRootBytesWithFloor_canonical
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {keyBytes claimsBytes proofBytes : ByteList}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      keyBytes claimsBytes proofBytes = 1) :
    BatchCanonical
      (readBatchProof (readSystem keyBytes).val.params.pinning proofBytes).val := by
  have hsys : (readSystem keyBytes).ok = 1 := by
    by_contra hne
    have h0 : (readSystem keyBytes).ok = 0 := (readSystem_ok_zero_or_one keyBytes).resolve_right hne
    apply absurd hacc
    simp [verifyRootBytesWithFloor, h0]
  have htr : ∀ c, (readSystem keyBytes).val.prepCommit = .someCommit c →
      rankedCount (readSystem keyBytes).val.prepIndices ≠ 0 := fun c hc => by
    have h := readSystem_trailer keyBytes hsys
    rw [hc] at h
    exact rankedCount_of_trailerOk h
  apply verifyBatch_batchCanonical htr
  intro hz
  apply absurd hacc
  simp [verifyRootBytesWithFloor, hz]

end WireBridge
