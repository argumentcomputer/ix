import IxCCAiur.Compression.WireBridge.PcsCommit
import IxCCAiur.Compression.WireBridge.PcsQueriesAgree

/-! # The commit-phase openings from the mirror's (`WireBridge.PcsCommitsAgree`)

CertiFRI's `commitChecks` opens, in every folding round `i`, the row of each query's fold chain
against the round's commitment, at the query's index shifted by `i + 1`. The mirror's
`verifyCommitMulti` opens, round after round, the first remaining row of every query of its query
loop, at index bits with one more bit dropped each round.

* **Rows.** On the binary schedule the row `verifyQueryMulti` emits in a round is the flattening
  of CertiFRI's row of that round (`verifyQueryMulti_rows`): both place the value folded so far
  and the sibling by the low bit of the index (`reconEvals2_placeRow`). With the reduced
  openings of a query agreeing (`MirrorRosAgree`), the rows of query `t` of the mirror's loop
  are those of CertiFRI's `t`-th query result (`queryLoop_rows_agree`).
* **Rounds.** Each round of `verifyCommitMulti` is `commitRound_prunedMmcs` at the shift `i + 1`
  (`verifyCommitMulti_rounds`); a flattened pair of `extGlOf` values is `RowsRel`-related to
  `flatten3` of the pair (`rowsRel_flatten2`).

`pcsCommitsAgreeW_of_rosAgree` puts these together; `pcsRun_of_rosAgree` closes `PcsRun` with it
and `pcsQueriesAgreeW_of_rosAgree`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Words -/

theorem u64Val_u64BytesOfNat {v : Nat} (h : v < 2 ^ 64) : u64Val (u64BytesOfNat v) = v := by
  simp only [u64Val, u64BytesOfNat]
  omega

theorem wRel_toNat (x : Goldilocks) : WRel (u64BytesOfNat x.toNat) x :=
  ⟨validBytes_u64BytesOfNat _,
    u64Val_u64BytesOfNat (lt_trans (Goldilocks.toNat_lt_order x) (by decide))⟩

/-- The mirror's flattening of a pair of extension elements. -/
def flatPair (p : GoldilocksExt3 × GoldilocksExt3) : U64List :=
  flatten2 (extGlOf p.1) (extGlOf p.2)

/-- **A flattened pair is `flatten3` of the pair**, as one opened row. -/
theorem rowsRel_flatten2 (x0 x1 : GoldilocksExt3) :
    RowsRel (.cons (flatPair (x0, x1)) .nil) #[flatten3 #[x0, x1]] := by
  simp only [RowsRel, flatPair, flatten2, flattenExtOnto, extGlOf, u64ListListToList,
    u64ListToList, LRel, flatten3_toList, List.flatMap_cons, List.flatMap_nil,
    List.cons_append, List.nil_append, List.append_nil, and_true]
  exact ⟨wRel_toNat _, wRel_toNat _, wRel_toNat _, wRel_toNat _, wRel_toNat _, wRel_toNat _⟩

/-! ## The rows of a binary fold chain -/

/-- The row of round `k` of CertiFRI's multi-arity fold chain. -/
def chainRow (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (sibs : Nat → Array GoldilocksExt3) (betas : Array GoldilocksExt3) (index k : Nat) :
    Array GoldilocksExt3 :=
  placeRowMulti (2 ^ arities.getD k 1)
    (foldChainMulti (F := Goldilocks) n arities ros sibs betas index k).1 (sibs k)
    ((index >>> cumLogArity arities k) % 2 ^ arities.getD k 1)

theorem foldChainMulti_snd (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (sibs : Nat → Array GoldilocksExt3) (betas : Array GoldilocksExt3) (index : Nat) :
    ∀ m, (foldChainMulti (F := Goldilocks) n arities ros sibs betas index m).2 =
      (List.range m).map (chainRow n arities ros sibs betas index)
  | 0 => rfl
  | m + 1 => by
    rw [foldChainMulti]
    dsimp only
    rw [foldChainMulti_snd n arities ros sibs betas index m, List.range_succ, List.map_append]
    rfl

/-- The mirror's flattening of a two-entry row. -/
def flatRow2 (row : Array GoldilocksExt3) : U64List :=
  flatten2 (extGlOf (row.getD 0 0)) (extGlOf (row.getD 1 0))

/-- The mirror's binary row, when accepted, flattens CertiFRI's `placeRowMulti`. -/
theorem flatten2_reconEvals2 (K : Nat) (f : GoldilocksExt3) (sl : ExtGlList)
    (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals2 (K % 2) (extGlOf f) sl).ok ≠ 0) :
    flatten2 (reconEvals2 (K % 2) (extGlOf f) sl).e0 (reconEvals2 (K % 2) (extGlOf f) sl).e1 =
      flatRow2 (placeRowMulti (2 ^ 1) f sa (K % 2 ^ 1)) := by
  rcases sa with ⟨l⟩
  rw [eq_extListOf sl l hs] at hok ⊢
  rcases l with _ | ⟨t0, _ | ⟨t1, l⟩⟩
  · simp [extListOf, reconEvals2] at hok
  · rw [extListOf, extListOf, reconEvals2_placeRow]
    dsimp only
    unfold placeRow flatRow2
    by_cases h0 : K % 2 = 0
    · simp [placeRowMulti, h0]
    · have h1 : K % 2 = 1 := by omega
      simp [placeRowMulti, h1]
  · simp [extListOf, reconEvals2] at hok

/-- **The rows of a query's fold chain**, on a binary schedule. Under the hypotheses of
`verifyQueryMulti_foldChainMulti`, the rows the mirror's `verifyQueryMulti` emits from round `i`
are the flattenings of CertiFRI's rows of the rounds from `i`. -/
theorem verifyQueryMulti_rows (n index logFinal maxLogArity : Nat) (hn : n ≤ 32)
    (arities : List Nat) (hbin : ∀ a ∈ arities, a = 1) (ros : Array GoldilocksExt3)
    (sibs : Nat → Array GoldilocksExt3) (betas : Array GoldilocksExt3) :
    ∀ (j i : Nat) (openings : ExtGlListList) (bs : ExtGlList) (las : NatList)
      (roRest : RollBucketList),
      i + j = arities.length → cumLogArity arities i ≤ n →
      natListToList las = arities.drop i →
      LRel ExtRel (extGlListToList bs) (betas.toList.drop i) →
      LRel ExtListRel (extGlListListToList openings)
        ((List.range j).map fun k => sibs (i + k)) →
      RollRel (n - cumLogArity arities i) (arities.drop i) roRest (ros.toList.drop (i + 1)) →
      (verifyQueryMulti
          (extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1)
          bs openings las (bitsOfNat (n - cumLogArity arities i) (index >>> cumLogArity arities i))
          (n - cumLogArity arities i) roRest logFinal maxLogArity).ok = 1 →
      u64ListListToList (verifyQueryMulti
          (extGlOf (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1)
          bs openings las (bitsOfNat (n - cumLogArity arities i) (index >>> cumLogArity arities i))
          (n - cumLogArity arities i) roRest logFinal maxLogArity).rows =
        (List.range j).map fun k => flatRow2 (chainRow n arities ros sibs betas index (i + k)) := by
  intro j
  induction j with
  | zero =>
    intro i openings bs las roRest _ _ _ _ hop _ _
    have hop' : openings = .nil := by
      cases openings with
      | nil => rfl
      | cons _ _ => simp [extGlListListToList, LRel] at hop
    subst hop'
    simp only [List.range_zero, List.map_nil]
    unfold verifyQueryMulti
    dsimp only
    split
    · split <;> rfl
    · rfl
  | succ j ih =>
    intro i openings bs las roRest hij hcum hlas hbs hop hroll hok
    have hi : i < arities.length := by omega
    have hdrop : arities.drop i = arities[i] :: arities.drop (i + 1) :=
      List.drop_eq_getElem_cons hi
    have hC : cumLogArity arities (i + 1) = cumLogArity arities i + arities[i] :=
      cumLogArity_succ arities hi
    have ha1 : arities[i] = 1 := hbin _ (List.getElem_mem hi)
    rw [hdrop] at hlas hroll
    rw [range_succ_map] at hop
    rw [range_succ_map (fun x => flatRow2 (chainRow n arities ros sibs betas index x))]
    cases las with
    | nil => simp [natListToList] at hlas; omega
    | cons la laRest =>
    simp only [natListToList, List.cons.injEq] at hlas
    obtain ⟨hla, hlas⟩ := hlas
    subst hla
    cases openings with
    | nil => simp [extGlListListToList, LRel] at hop
    | cons sl opRest =>
    obtain ⟨hsl, hop⟩ : ExtListRel sl (sibs i) ∧ _ := hop
    generalize hdb : betas.toList.drop i = dbs at hbs
    cases bs with
    | nil => simp [verifyQueryMulti] at hok
    | cons bh brest =>
    cases dbs with
    | nil => exact absurd hbs (by simp [extGlListToList, LRel])
    | cons t ts =>
    obtain ⟨hbh, hbs⟩ : ExtRel bh t ∧ _ := hbs
    subst hbh
    have hbeta : betas.getD i 0 = t := getD_of_drop betas i 0 t ts hdb
    have hbs' : betas.toList.drop (i + 1) = ts := drop_succ_of _ i t ts hdb
    generalize hdr : ros.toList.drop (i + 1) = drs at hroll
    cases drs with
    | nil => exact absurd hroll (by simp [RollRel])
    | cons r rs =>
    have hro : ros.getD (i + 1) 0 = r := getD_of_drop ros (i + 1) 0 r rs hdr
    have hrs : ros.toList.drop (i + 1 + 1) = rs := drop_succ_of _ (i + 1) r rs hdr
    have hrow : chainRow n arities ros sibs betas index i =
        placeRowMulti (2 ^ 1) (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1
          (sibs i) ((index >>> cumLogArity arities i) % 2 ^ 1) := by
      unfold chainRow
      rw [List.getD_eq_getElem _ _ hi, ha1]
    rw [hrow]
    set a := arities[i] with ha
    set c := cumLogArity arities i with hc
    set K := index >>> c with hK
    set f := (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1 with hf
    have hstep := foldChainMulti_succ_fst n arities ros sibs betas index i hi
    rw [← ha, ← hc, ← hK, ← hf, hbeta, hro] at hstep
    obtain ⟨rb', hri, hroll'⟩ := rollinArity_rel (n - c) a _ roRest r rs
      (foldRowMulti (F := Goldilocks) n a c (K / 2 ^ a) t (placeRowMulti (2 ^ a) f (sibs i)
        (K % 2 ^ a))) t hroll
    have key := ih (i + 1) opRest brest laRest rb' (by omega)
    rw [hC] at key
    unfold verifyQueryMulti at hok ⊢
    dsimp only at hok ⊢
    by_cases hbad : (a == 0 || decide (a > maxLogArity) || decide (n - c < a)) = true
    · simp [hbad] at hok
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hok ⊢
      have hab : 1 ≤ a ∧ a ≤ n - c := by
        simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hbad; omega
      obtain ⟨m, hm⟩ : ∃ m, n - c = m + a := ⟨n - c - a, by omega⟩
      have key' := key (by omega) hlas (by rw [hbs']; exact hbs) hop
        (by rw [show n - (c + a) = n - c - a by omega, hrs]; exact hroll')
      rw [show n - (c + a) = m by omega, shiftRight_add_div, ← hK, hstep] at key'
      rw [show n - c - a = m by omega] at hri
      rw [ha1] at hm hri key'
      rw [hm] at hok ⊢
      simp only [ha1, beq_self_eq_true, ↓reduceIte, bitsOfNat] at hok ⊢
      by_cases hev : (reconEvals2 (K % 2) (extGlOf f) sl).ok = 0
      · simp [hev] at hok
      · have hevf : ((reconEvals2 (K % 2) (extGlOf f) sl).ok == 0) = false :=
          beq_false_of_ne hev
        simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
        have hrow2 := flatten2_reconEvals2 K f sl (sibs i) hsl hev
        rw [friRound1 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
        rw [show K / 2 = K / 2 ^ 1 by rfl, hri] at hok ⊢
        dsimp only at hok ⊢
        simp only [u64ListListToList]
        rw [hrow2, key' hok]

/-- **The rows of one query from the mirror's.** Under the hypotheses of
`checkQueryTensor_ok_of_mirror` that concern the fold chain, the rows the mirror's
`verifyQueryMulti` emits are the flattenings of the rows of CertiFRI's query result. -/
theorem queryRows_of_mirror {params : FriParams} {shape : ClaimShape}
    {levels : Nat → List OpeningRef} {points values : Array GoldilocksExt3} {proof : PcsProof}
    {ch : TensorChallenges GoldilocksExt3} {t index R : Nat}
    (hn : logMaxHeight params.logBlowup shape = R + params.logBlowup)
    (hn32 : R + params.logBlowup ≤ 32) (hlf : params.logFinalPolyLen = 0)
    {b0 : RollBucket} {roRest : RollBucketList} {betasM : ExtGlList}
    {qSibs : ExtGlListList} {las : NatList} {maxLogArity : Nat}
    (hlas : natListToList las = List.replicate R 1)
    (h0 : b0.ro = extGlOf
      ((queryRos params shape levels ch.schedule points values proof t index).getD 0 0))
    (hroll : RollRel (R + params.logBlowup) (List.replicate R 1) roRest
      ((queryRos params shape levels ch.schedule points values proof t index).toList.drop 1))
    (hbet : LRel ExtRel (extGlListToList betasM) ch.betas.toList)
    (hsib : LRel ExtListRel (extGlListListToList qSibs)
      ((List.range R).map fun i => #[sibling proof i t]))
    (hvq : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat (R + params.logBlowup) index)
      (R + params.logBlowup) roRest params.logBlowup maxLogArity).ok ≠ 0) :
    u64ListListToList (verifyQueryMulti b0.ro betasM qSibs las
        (bitsOfNat (R + params.logBlowup) index) (R + params.logBlowup) roRest params.logBlowup
        maxLogArity).rows =
      (checkQueryTensor (F := Goldilocks) params shape levels points values proof ch t
        index).rows.map flatPair := by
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
  have hrows := verifyQueryMulti_rows (R + params.logBlowup) index params.logBlowup maxLogArity
    hn32 (List.replicate R 1) (fun _ h => List.eq_of_mem_replicate h) ros sibs ch.betas R 0 qSibs
    betasM las roRest (by simp) (by rw [hc0]; omega) (by rw [List.drop_zero]; exact hlas)
    (by rw [List.drop_zero]; exact hbet) (by simpa [hsibs] using hsib)
    (by rw [hc0, Nat.sub_zero]; exact hroll)
    (by rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0]; exact hok1)
  rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0] at hrows
  rw [hrows]
  have hchain := foldChainMulti_replicate_one (F := Goldilocks) (R + params.logBlowup) R ros sibs
    ch.betas index R (Nat.le_refl R)
  have hsibfun : (fun j => (sibs j).getD 0 0) = fun j => sibling proof j t := rfl
  rw [hsibfun] at hchain
  have hchain2 := congrArg Prod.snd hchain
  dsimp only at hchain2
  rw [foldChainMulti_snd] at hchain2
  have hcq : (checkQueryTensor (F := Goldilocks) params shape levels points values proof ch t
      index).rows = (foldChain (F := Goldilocks) (R + params.logBlowup) ros
        (fun j => sibling proof j t) ch.betas index R).2 := by
    unfold checkQueryTensor
    dsimp only
    rw [show reducedOpeningsTensor (F := Goldilocks) (logMaxHeight params.logBlowup shape)
      (numRounds params shape) levels ch.schedule points values (queryRows proof t) index = ros
      from rfl, hR, hn]
  rw [hcq]
  have hfun : (fun k => flatRow2 (chainRow (R + params.logBlowup) (List.replicate R 1) ros sibs
      ch.betas index (0 + k))) =
      flatRow2 ∘ chainRow (R + params.logBlowup) (List.replicate R 1) ros sibs ch.betas index := by
    funext k
    simp only [Nat.zero_add, Function.comp_apply]
  rw [hfun, ← List.map_map, hchain2, List.map_map]
  apply List.map_congr_left
  intro p _
  simp [flatRow2, flatPair]

/-! ## The rows of the query loop -/

section Loop

variable (arities : NatList) (initBuckets : BucketList) (heightInfos : HeightInfoList)
  (colWs : ExtGlList) (stage1 stage2 qOpened : OpenedRound)
  (prepIndices : OptIdxList) (logDegrees : NatList) (zeta : ExtGl)
  (logBlowup logGmax logFinal maxLogArity : Nat) (betas finalPoly : ExtGlList)
  (pinning : Nat) (z0 : ExtGl)

/-- **The rows of an accepted query loop**: one row list per query index, the `t`-th the rows
`verifyOneQuery` returns on the `t`-th query. -/
theorem queryLoop_rows :
    ∀ (prepOpt : PreprocessedOpt) (indices : BitListList) (s1rows s2rows qrows prows : U64List3)
      (stepSibs : OpenedRound),
      (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets heightInfos colWs
        stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
        maxLogArity betas finalPoly pinning z0).ok ≠ 0 →
      u64List3Len (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
        heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
        logGmax logFinal maxLogArity betas finalPoly pinning z0).allRows = bitListListLen indices ∧
      ∀ t, t < bitListListLen indices →
        rowsAt (queryLoop indices s1rows s2rows qrows prows stepSibs arities initBuckets
          heightInfos colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup
          logGmax logFinal maxLogArity betas finalPoly pinning z0).allRows t =
        (verifyOneQuery (bitsAt indices t) (rowsAt s1rows t) (rowsAt s2rows t) (rowsAt qrows t)
          (prepRowAt prepOpt prows t) (sibsAt stepSibs t) arities initBuckets heightInfos colWs
          stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
          maxLogArity betas finalPoly pinning z0).rows
  | _, .nil, _, _, _, _, _, _ => by
    refine ⟨?_, fun t ht => by simp [bitListListLen] at ht⟩
    unfold queryLoop
    split <;> rfl
  | prepOpt, .cons idxBits irest, s1rows, s2rows, qrows, prows, stepSibs, h => by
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
      have hall : (queryLoop (.cons idxBits irest) (.cons rS1 s1rest) (.cons rS2 s2rest)
          (.cons rQ qrest) prows stepSibs arities initBuckets heightInfos colWs stage1 stage2
          qOpened .noPreprocessed prepIndices logDegrees zeta logBlowup logGmax logFinal
          maxLogArity betas finalPoly pinning z0).allRows =
          .cons (verifyOneQuery idxBits rS1 rS2 rQ .nil (peelStepSibs stepSibs).qSibs arities
            initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
            logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
            z0).rows
          (queryLoop irest s1rest s2rest qrest prows (peelStepSibs stepSibs).rem arities
            initBuckets heightInfos colWs stage1 stage2 qOpened .noPreprocessed prepIndices
            logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly pinning
            z0).allRows := by
        simp [queryLoop, hpeel, hq]
      obtain ⟨ihl, ihn⟩ := queryLoop_rows .noPreprocessed irest s1rest s2rest qrest prows _ ht'
      rw [hall, hlen]
      refine ⟨by simp only [u64List3Len, ihl]; omega, fun t ht => ?_⟩
      cases t with
      | zero => rw [← hq0]; rfl
      | succ t =>
        rw [← hqs t]
        exact ihn t (by omega)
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
        have hall : (queryLoop (.cons idxBits irest) (.cons rS1 s1rest) (.cons rS2 s2rest)
            (.cons rQ qrest) (.cons rp rpr) stepSibs arities initBuckets heightInfos colWs stage1
            stage2 qOpened (.somePreprocessed round) prepIndices logDegrees zeta logBlowup logGmax
            logFinal maxLogArity betas finalPoly pinning z0).allRows =
            .cons (verifyOneQuery idxBits rS1 rS2 rQ rp (peelStepSibs stepSibs).qSibs arities
              initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
              prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
              pinning z0).rows
            (queryLoop irest s1rest s2rest qrest rpr (peelStepSibs stepSibs).rem arities
              initBuckets heightInfos colWs stage1 stage2 qOpened (.somePreprocessed round)
              prepIndices logDegrees zeta logBlowup logGmax logFinal maxLogArity betas finalPoly
              pinning z0).allRows := by
          simp [queryLoop, hpeel, hq]
        obtain ⟨ihl, ihn⟩ :=
          queryLoop_rows (.somePreprocessed round) irest s1rest s2rest qrest rpr _ ht'
        rw [hall, hlen]
        refine ⟨by simp only [u64List3Len, ihl]; omega, fun t ht => ?_⟩
        cases t with
        | zero => rw [← hq0]; rfl
        | succ t =>
          rw [← hqs t]
          exact ihn t (by omega)

end Loop

/-- **The rows of one accepted query** are those of its fold chain from the first finalized
bucket. -/
theorem verifyOneQuery_rows {idxBits : BitList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {qSibs : ExtGlListList} {arities : NatList} {initBuckets : BucketList}
    {heightInfos : HeightInfoList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {prepIndices : OptIdxList} {logDegrees : NatList} {zeta : ExtGl}
    {logBlowup logGmax logFinal maxLogArity : Nat} {betas finalPoly : ExtGlList}
    {pinning : Nat} {z0 : ExtGl}
    (h : (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).ok ≠ 0)
    {b0 : RollBucket} {roRest : RollBucketList}
    (hrb : (finalizeBuckets (queryBuckets rowsS1 rowsS2 rowsQ rowsP initBuckets colWs stage1
      stage2 qOpened prepOpt prepIndices logDegrees logBlowup pinning).buckets heightInfos idxBits
      logGmax logBlowup zeta pinning z0).rollBuckets = .cons b0 roRest) :
    (verifyOneQuery idxBits rowsS1 rowsS2 rowsQ rowsP qSibs arities initBuckets heightInfos
      colWs stage1 stage2 qOpened prepOpt prepIndices logDegrees zeta logBlowup logGmax logFinal
      maxLogArity betas finalPoly pinning z0).rows =
    (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
      maxLogArity).rows := by
  unfold verifyOneQuery at h ⊢
  unfold queryBuckets at hrb
  dsimp only at h hrb ⊢
  generalize (if pinning == 1 then openBatch3pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs
    else openBatch2pt initBuckets logBlowup logDegrees rowsS1 stage1 colWs) = b1 at h hrb ⊢
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  rw [ite_eq_right (show ¬ (b1.ok == 0) = true by simpa using c1)] at h hrb ⊢
  generalize openBatch2pt b1.buckets logBlowup logDegrees rowsS2 stage2 colWs = b2 at h hrb ⊢
  by_cases c2 : b2.ok = 0
  · simp [c2] at h
  rw [ite_eq_right (show ¬ (b2.ok == 0) = true by simpa using c2)] at h hrb ⊢
  generalize openQuotient b2.buckets logBlowup logDegrees rowsQ qOpened colWs = b3 at h hrb ⊢
  by_cases c3 : b3.ok = 0
  · simp [c3] at h
  rw [ite_eq_right (show ¬ (b3.ok == 0) = true by simpa using c3)] at h hrb ⊢
  generalize openPrepBatch b3.buckets rowsP prepOpt prepIndices logDegrees logBlowup colWs
    pinning = b4 at h hrb ⊢
  by_cases c4 : b4.ok = 0
  · simp [c4] at h
  rw [ite_eq_right (show ¬ (b4.ok == 0) = true by simpa using c4)] at h ⊢
  generalize finalizeBuckets b4.buckets heightInfos idxBits logGmax logBlowup zeta pinning z0
    = fin at h hrb ⊢
  by_cases c5 : fin.ok = 0
  · simp [c5] at h
  rw [ite_eq_right (show ¬ (fin.ok == 0) = true by simpa using c5)] at h ⊢
  simp only [hrb] at h ⊢
  by_cases c6 : b0.height = logGmax
  · rw [ite_eq_right (show ¬ (b0.height != logGmax) = true by simpa using c6)] at h ⊢
    by_cases c7 : (verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax roRest logFinal
        maxLogArity).ok = 0
    · simp [c7] at h
    · rw [ite_eq_right (show ¬ ((verifyQueryMulti b0.ro betas qSibs arities idxBits logGmax
          roRest logFinal maxLogArity).ok == 0) = true by simpa using c7)] at h ⊢
      split
      · rfl
      · rename_i hc
        rw [ite_eq_right hc] at h
        exact absurd rfl h
  · simp [c6] at h

/-! ## The commit-phase rounds -/

theorem lrel_dropIndexBits_shift (k s : Nat) :
    ∀ {L : Nat} (I : BitListList) (is : List Nat), ValidQueryIndices L I →
      LRel (fun bits i => bitsToNum bits = i >>> s) (bitListListToList I) is →
      LRel (fun bits i => bitsToNum bits = i >>> (s + k)) (bitListListToList (dropIndexBits I k)) is
  | _, .nil, [], _, _ => trivial
  | _, .nil, _ :: _, _, h => h.elim
  | _, .cons _ _, [], _, h => h.elim
  | _, .cons bits rest, i :: is, ⟨hv, _, hr⟩, ⟨h1, h2⟩ => by
    simp only [dropIndexBits, bitListListToList]
    refine ⟨?_, lrel_dropIndexBits_shift k s rest is hr h2⟩
    show bitsToNum (bitListDrop k bits) = i >>> (s + k)
    rw [bitsToNum_bitListDrop k bits hv, h1, Nat.shiftRight_add]

theorem list_getD_of_drop {α : Type} (l : List α) (k : Nat) (d r : α) (rs : List α)
    (h : l.drop k = r :: rs) : l.getD k d = r := by
  have h2 := congrArg List.head? h
  rw [List.head?_drop] at h2
  simp only [List.head?_cons] at h2
  rw [List.getD_eq_getElem?_getD, h2]
  rfl

theorem array_getElem?_of_drop {α : Type} (arr : Array α) (k : Nat) (r : α) (rs : List α)
    (h : arr.toList.drop k = r :: rs) : arr[k]? = some r := by
  have h2 := congrArg List.head? h
  rw [List.head?_drop] at h2
  simp only [List.head?_cons] at h2
  rw [← Array.getElem?_toList]
  exact h2

/-- The mirror's rows of a query from round `i` on are the flattenings of CertiFRI's rows of the
rounds from `i`. -/
def RowsFrom (i : Nat) (q : U64ListList) (cr : List (GoldilocksExt3 × GoldilocksExt3)) : Prop :=
  u64ListListToList q = (cr.drop i).map flatPair

/-- Peeling the rows of round `i` off every query: the peeled row is the flattening of CertiFRI's
row of round `i`, the rest are the rows from round `i + 1`. -/
theorem peelRoundRows_rel (i : Nat) : ∀ (allRows : U64List3)
    (crows : List (List (GoldilocksExt3 × GoldilocksExt3))),
    LRel (RowsFrom i) (u64List3ToList allRows) crows → (peelRoundRows allRows).ok ≠ 0 →
    LRel (fun q cr => q = .cons (flatPair (cr.getD i (0, 0))) .nil)
        (u64List3ToList (peelRoundRows allRows).roundRows) crows ∧
      LRel (RowsFrom (i + 1)) (u64List3ToList (peelRoundRows allRows).remRows) crows
  | .nil, [], _, _ => by simp [peelRoundRows, u64List3ToList, LRel]
  | .nil, _ :: _, h, _ => h.elim
  | .cons _ _, [], h, _ => h.elim
  | .cons qrows rest, cr :: crs, ⟨hq, hrest⟩, hok => by
    cases qrows with
    | nil => simp [peelRoundRows] at hok
    | cons rRow qrest =>
      have hok' : (peelRoundRows rest).ok ≠ 0 := by simpa [peelRoundRows] using hok
      obtain ⟨h1, h2⟩ := peelRoundRows_rel i rest crs hrest hok'
      unfold RowsFrom at hq
      generalize hd : cr.drop i = ds at hq
      cases ds with
      | nil => simp [u64ListListToList] at hq
      | cons p ps =>
        simp only [u64ListListToList, List.map_cons, List.cons.injEq] at hq
        have hp : cr.getD i (0, 0) = p := list_getD_of_drop cr i (0, 0) p ps hd
        have hps : cr.drop (i + 1) = ps := drop_succ_of cr i p ps hd
        simp only [peelRoundRows, u64List3ToList]
        exact ⟨⟨by dsimp only; rw [hp, hq.1], h1⟩, ⟨by unfold RowsFrom; rw [hps, hq.2], h2⟩⟩

/-- The peeled rows of round `i` are `RowsRel`-related to the flattened rows `commitChecks` opens
in round `i`. -/
theorem lrel_rowsRel_round {i nq : Nat} {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))}
    (hrc : rowsC.size = nq) {L : List U64ListList}
    (h : LRel (fun q cr => q = .cons (flatPair (cr.getD i (0, 0))) .nil) L rowsC.toList) :
    LRel RowsRel L (((Array.ofFn (n := nq) fun t =>
        #[#[((rowsC.getD t.val []).getD i (0, 0)).1, ((rowsC.getD t.val []).getD i (0, 0)).2]]).map
        fun r => (flatRows r.toList).toArray).toList) := by
  have heq : ((Array.ofFn (n := nq) fun t =>
        #[#[((rowsC.getD t.val []).getD i (0, 0)).1, ((rowsC.getD t.val []).getD i (0, 0)).2]]).map
        fun r => (flatRows r.toList).toArray).toList =
      rowsC.toList.map fun cr => #[flatten3 #[(cr.getD i (0, 0)).1, (cr.getD i (0, 0)).2]] := by
    subst hrc
    apply List.ext_getElem
    · simp
    · intro t h1 _
      simp [flatRows, Array.getD_eq_getD_getElem?]
  rw [heq]
  exact LRel.map_right _ (fun q cr hq => by rw [hq]; exact rowsRel_flatten2 _ _) h

theorem widths_round {lh nq i : Nat} {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))} :
    ∀ r ∈ (Array.ofFn (n := nq) fun t =>
        #[#[((rowsC.getD t.val []).getD i (0, 0)).1,
          ((rowsC.getD t.val []).getD i (0, 0)).2]]).toList,
      Merkle.widthsMatch [⟨2, lh⟩] r.toList = true := by
  intro r hr
  simp only [Array.toList_ofFn, List.mem_ofFn] at hr
  obtain ⟨t, rfl⟩ := hr
  simp [Merkle.widthsMatch]

/-- **The rounds of an accepted `verifyCommitMulti`**, from round `i` of a binary schedule:
with steps and caps related to CertiFRI's commit-phase openings and commitments from round `i`,
index bits whose values are CertiFRI's indices shifted by `i`, and rows of every query that are
the flattenings of CertiFRI's rows from round `i`, every remaining round passes CertiFRI's
check of its commitment. -/
theorem verifyCommitMulti_rounds {proof : PcsProof} {n nq mla : Nat} {chIdx : Array Nat}
    (hnq : chIdx.size = nq) {rowsC : Array (List (GoldilocksExt3 × GoldilocksExt3))}
    (hrc : rowsC.size = nq) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      (∀ st ∈ commitStepListToList steps, st.logArity = 1) →
      LRel (fun bits idx => bitsToNum bits = idx >>> i) (bitListListToList indices)
        chIdx.toList →
      ValidQueryIndices (n - i) indices →
      LRel (RowsFrom i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMulti steps comms allRows indices (n - i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          v6FriMmcs.verifyMultiBatch root #[⟨2, n - (i + k) - 1⟩]
            (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> (i + k + 1))
            (Array.ofFn (n := nq) fun t =>
              #[#[((rowsC.getD t.val []).getD (i + k) (0, 0)).1,
                ((rowsC.getD t.val []).getD (i + k) (0, 0)).2]])
            opening.openingProof = true
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMulti] at h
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
    simp only [verifyCommitMulti] at h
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
    by_cases h4 : (mmcsVerifyMulti c (peelRoundRows allRows).roundRows
        (.cons (n - i - st.logArity) .nil) (dropIndexBits indices st.logArity) st.openingProof
        (n - i - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    rw [hla] at h4 h
    have hpeel : (peelRoundRows allRows).ok ≠ 0 := by simpa using h3
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel i allRows rowsC.toList hrows hpeel
    have hmm : mmcsVerifyMulti c (peelRoundRows allRows).roundRows (.cons (n - i - 1) .nil)
        (dropIndexBits indices 1) st.openingProof (n - i - 1) = 1 := by
      rcases mmcsVerifyMulti_zero_or_one c (peelRoundRows allRows).roundRows
        (.cons (n - i - 1) .nil) (dropIndexBits indices 1) st.openingProof (n - i - 1) with hz | hz
      · simp [hz] at h4
      · exact hz
    have hidx' := lrel_dropIndexBits_shift 1 i indices chIdx.toList hval hidx
    have hval' := dropIndexBits_valid 1 indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      exact commitRound_prunedMmcs hcr hidx' hnq (lrel_rowsRel_round hrc hround) widths_round
        hval' hso.2.2 hmm
    | succ k =>
      have hdo' : proof.commitPhaseOpenings.toList.drop (i + 1) = os := drop_succ_of _ i o os hdo
      have hdc' : proof.commitPhaseCommits.toList.drop (i + 1) = roots :=
        drop_succ_of _ i root roots hdc
      have ih := verifyCommitMulti_rounds hnq hrc srest crest (peelRoundRows allRows).remRows
        (dropIndexBits indices 1) (i + 1) (by rw [hdo']; exact hst) (by rw [hdc']; exact hcap)
        (fun st' h' => hbin st' (by simp [commitStepListToList, h'])) hidx'
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact hval') hrem
        (by rw [show n - (i + 1) = n - i - 1 by omega]; exact h) k
        (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih

/-! ## The commit phase of an accepted PCS check -/

/-- **The query loop and the commit phase of an accepted PCS check**: the query loop on the
input batches' rows accepts, and `verifyCommitMulti` accepts the rows it returns. -/
theorem accepts_queryLoop_commit {a : PcsArgs} (hok : a.Accepts) :
    ∃ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
      a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) ∧
      PrepRows a.prepOpt io3 p ∧
      (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues p).ok ≠ 0 ∧
      verifyCommitMulti a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
        (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues p).allRows a.indices
        a.logGmax a.maxLogArity = 1 := by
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
      exact ⟨fun hz => by simp [hz] at hok, hstep hok⟩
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
      by_cases hp0 : mmcsVerifyMulti a.prepCommit boP.openedValues
          (heightsPrep a.logDegrees a.logBlowup a.prepIndices)
          (dropIndexBits (sampleQueryIndices qpwRes.state a.numQueries a.logGmax)
            (a.logGmax - heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)))
          boP.openingProof (heightsMax (heightsPrep a.logDegrees a.logBlowup a.prepIndices)) = 0
      · simp [hp0] at hok
      rw [ite_eq_right (by rw [beq_iff_eq]; exact hp0)] at hok
      exact ⟨fun hz => by simp [hz] at hok, hstep hok⟩

/-! ## The commit-phase commitments -/

theorem lrel_of_rowsAt {β : Type} {R : U64ListList → β → Prop} : ∀ (L : U64List3) (ys : List β),
    u64List3Len L = ys.length → (∀ t (h : t < ys.length), R (rowsAt L t) ys[t]) →
    LRel R (u64List3ToList L) ys
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, h, _ => by simp [u64List3Len] at h
  | .cons _ _, [], h, _ => by simp [u64List3Len] at h
  | .cons q rest, y :: ys, hl, h =>
    ⟨h 0 (by simp), lrel_of_rowsAt rest ys (by simp [u64List3Len] at hl; omega)
      (fun t ht => h (t + 1) (by simp; omega))⟩

/-- **The commit-phase commitments from an accepted mirror PCS check.** Under the mirror's shape
checks, CertiFRI parameters with the key's `logBlowup`, `logFinalPolyLen` and query count, claims
with the mirror's log-degrees and the agreement of the reduced openings (`MirrorRosAgree`), every
round of CertiFRI's `commitChecks` passes at challenges that agree with the mirror's. -/
theorem pcsCommitsAgreeW_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {claims : PcsClaims} {proof : PcsProof} (hF : FriRel a.opening proof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hros : MirrorRosAgree a params claims proof) :
    PcsCommitsAgreeW a params claims proof := by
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
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop, hcomm⟩ := accepts_queryLoop_commit hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerify_counts hacc
  obtain ⟨-, hcnt, hsteps⟩ := (foldScheduleOk_spec _ _).mp hsch
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = proofNumRounds a.opening := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList, hcnt]
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    a.initBuckets a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices
    a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
    a.betaRes.vals a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop
  have hrowsRel : LRel (RowsFrom 0)
      (u64List3ToList (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues
        p).allRows) ((pcsResults params claims proof ch).map (·.rows)).toList := by
    unfold PcsArgs.queryLoopOn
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
      have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
        a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
        a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
        a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop t (by omega)
      obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
      obtain ⟨h0, hroll, -⟩ := hros ch hag hw boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0
        roRest hrb
      have hbits : bitsAt a.indices t =
          bitsOfNat (proofNumRounds a.opening + params.logBlowup) (ch.indices.getD t 0) := by
        rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hag.indices
          hag.valid t (by omega), hgm, hlb]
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
      exact queryRows_of_mirror hn hn32 hlf (arities_of_foldScheduleOk hsch) h0 hroll hag.betas
        hsib hvq
  have hrc : ((pcsResults params claims proof ch).map (·.rows)).size = params.numQueries := by
    simp [pcsResults]
  have hci : ch.indices.size = params.numQueries := by
    rw [← Array.length_toList, hidxLen, hnq]
  have hcomm' : verifyCommitMulti a.opening.commitPhaseOpenings a.opening.commitPhaseCommits
      (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues p).allRows a.indices
      (logMaxHeight params.logBlowup (claimShape claims) - 0) a.maxLogArity = 1 := by
    rw [Nat.sub_zero, hn, hlb, ← hgm]
    exact hcomm
  have hrounds := verifyCommitMulti_rounds (proof := proof)
    (n := logMaxHeight params.logBlowup (claimShape claims)) hci hrc
    a.opening.commitPhaseOpenings a.opening.commitPhaseCommits _ a.indices 0
    (by rw [List.drop_zero]; exact hF.2.2.2.1) (by rw [List.drop_zero]; exact hF.1)
    (fun st hst => (hsteps st hst).1) (by simpa using hag.indices)
    (by rw [Nat.sub_zero, hn, hlb, ← hgm]; exact hag.valid) hrowsRel hcomm'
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

/-- **`PcsRun` from an accepted mirror PCS check, given `MirrorRosAgree`**: `pcsRun_of_agreeW`
with the queries from `pcsQueriesAgreeW_of_rosAgree` and the commit-phase commitments from
`pcsCommitsAgreeW_of_rosAgree`. -/
theorem pcsRun_of_rosAgree {a : PcsArgs} (hacc : a.Accepts)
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
    (hin : PcsInputAgree a params claims proof) (hros : MirrorRosAgree a params claims proof) :
    PcsRun s params claims proof :=
  pcsRun_of_agreeW hacc hrel hF hshape hlb hfp hma hnq hcb hqb hcb32 hqb32 hsd hne htc hlay hwb
    hbuf hin (pcsQueriesAgreeW_of_rosAgree hacc hF hshape hlb hfp hnq hsd hin hros)
    (pcsCommitsAgreeW_of_rosAgree hacc hF hshape hlb hfp hnq hsd hros)

/-! ## Non-vacuity -/

/-- The hypotheses of `verifyQueryMulti_rows` hold together on a one-round binary query: from
index `0`, with zero reduced openings, sibling and folding challenge, no roll-in bucket and the
final height `0`, the mirror accepts, and the conclusion gives its one row. -/
theorem verifyQueryMulti_rows_ex :
    0 + 1 = [1].length ∧ cumLogArity [1] 0 ≤ 1 ∧
    natListToList (.cons 1 .nil) = [1].drop 0 ∧
    LRel ExtRel (extGlListToList (.cons (extGlOf 0) .nil))
      ((#[0] : Array GoldilocksExt3).toList.drop 0) ∧
    LRel ExtListRel (extGlListListToList (.cons (.cons (extGlOf 0) .nil) .nil))
      ((List.range 1).map fun k => (fun _ => (#[0] : Array GoldilocksExt3)) (0 + k)) ∧
    RollRel (1 - cumLogArity [1] 0) ([1].drop 0) .nil
      ((#[0, 0] : Array GoldilocksExt3).toList.drop (0 + 1)) ∧
    (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 1 [1] #[0, 0] (fun _ => #[0]) #[0] 0 0).1)
      (.cons (extGlOf 0) .nil) (.cons (.cons (extGlOf 0) .nil) .nil) (.cons 1 .nil)
      (bitsOfNat (1 - cumLogArity [1] 0) (0 >>> cumLogArity [1] 0)) (1 - cumLogArity [1] 0) .nil
      0 1).ok = 1 ∧
    (u64ListListToList (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 1 [1] #[0, 0] (fun _ => #[0]) #[0] 0 0).1)
      (.cons (extGlOf 0) .nil) (.cons (.cons (extGlOf 0) .nil) .nil) (.cons 1 .nil)
      (bitsOfNat (1 - cumLogArity [1] 0) (0 >>> cumLogArity [1] 0)) (1 - cumLogArity [1] 0) .nil
      0 1).rows).length = 1 := by
  have h1 : 0 + 1 = [1].length := rfl
  have h2 : cumLogArity [1] 0 ≤ 1 := by decide
  have h3 : natListToList (.cons 1 .nil) = [1].drop 0 := rfl
  have h4 : LRel ExtRel (extGlListToList (.cons (extGlOf 0) .nil))
      ((#[0] : Array GoldilocksExt3).toList.drop 0) := ⟨rfl, trivial⟩
  have h5 : LRel ExtListRel (extGlListListToList (.cons (.cons (extGlOf 0) .nil) .nil))
      ((List.range 1).map fun k => (fun _ => (#[0] : Array GoldilocksExt3)) (0 + k)) :=
    ⟨⟨rfl, trivial⟩, trivial⟩
  have h6 : RollRel (1 - cumLogArity [1] 0) ([1].drop 0) .nil
      ((#[0, 0] : Array GoldilocksExt3).toList.drop (0 + 1)) := ⟨rfl, rfl⟩
  have h7 : (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 1 [1] #[0, 0] (fun _ => #[0]) #[0] 0 0).1)
      (.cons (extGlOf 0) .nil) (.cons (.cons (extGlOf 0) .nil) .nil) (.cons 1 .nil)
      (bitsOfNat (1 - cumLogArity [1] 0) (0 >>> cumLogArity [1] 0)) (1 - cumLogArity [1] 0) .nil
      0 1).ok = 1 := by decide +kernel
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [verifyQueryMulti_rows 1 0 0 1 (by decide) [1] (fun a ha => by simpa using ha) #[0, 0]
    (fun _ => #[0]) #[0] 1 0 _ _ _ _ h1 h2 h3 h4 h5 h6 h7]
  rfl

end WireBridge
