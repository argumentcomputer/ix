import IxCCAiur.Compression.WireBridge.PcsCommitsAgree

/-! # Multi-arity commit-phase openings from the mirror (`WireBridge.PcsCommitsMulti`)

Generalizes `WireBridge.PcsCommit` and `WireBridge.PcsCommitsAgree` from binary folding
(`logArity = 1`, width `2`, shift `i + 1`) to arbitrary multi-arity schedules `arities : List Nat`
(widths `2 ^ a` for `a ∈ {1, 2, 3}`, shifts `cumLogArity arities (i + 1)`), targeting CertiFRI's
`Cryptix.CertiFRI.Fri.commitChecksMulti` without restricting `logFinalPolyLen`.

* **One round.** `commitRound_prunedMmcs_width` generalizes `commitRound_prunedMmcs` from width
  `2` to any width `w` within BLAKE3's byte-counter range (`24 * w ≤ 1024 * 2 ^ 64`), reusing
  `prunedMmcs_ext3`; `commitRound_prunedMmcs_multi` specializes it to `w = 2 ^ a` for `a ≤ 3`
  (covering `a ∈ {1, 2, 3}`).
* **Flattening.** `flatRowMulti` flattens a `GoldilocksExt3` row via `flattenExtOnto`, unifying
  `flatten2`, `flatten4`, and `flatten8` (`flatRow2_eq_flatRowMulti`, `flatRow4_eq_flatRowMulti`,
  `flatRow8_eq_flatRowMulti`). `rowsRel_flatRowMulti` gives `rowsRel_flatten4` and
  `rowsRel_flatten8`. `flatten4_reconEvals4` and `flatten8_reconEvals8` lift
  `reconEvals4_placeRowMulti` and `reconEvals8_placeRowMulti` (`WireBridge.FriFold`) to the
  mirror's flattened rows.
* **Query rows.** `verifyQueryMulti_rows_multi` generalizes `verifyQueryMulti_rows` to arbitrary
  schedules accepted by `verifyQueryMulti` (`a ∈ {1, 2, 3}`); `queryRowsMulti_of_mirror` lifts it
  to `checkQueryTensorMulti` for any `logFinal`.
* **Commit rounds.** `verifyCommitMulti_rounds_multi` generalizes `verifyCommitMulti_rounds` from
  shift `i + 1` to `cumLogArity arities (i + 1)`; `commitChecksMulti_of_verifyCommitMulti`,
  `commitChecksMulti_of_pcsArgs`, and `commitChecksMulti_of_claims` close `commitChecksMulti`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## One multi-arity commit-phase opening -/

/-- **One commit-phase opening of width `w`.** If the mirror accepts the opening of one matrix of
height `lh` against `cap` at the indices `Ind`, on rows that are the flattenings of CertiFRI's
rows (of one matrix of width `w`, with `24 * w ≤ 1024 * 2 ^ 64`), and the indices `Ind` are
CertiFRI's query indices shifted right by `k`, then `v6FriMmcs` accepts CertiFRI's opening. -/
theorem commitRound_prunedMmcs_width {cap : DigestBytesList} {rr : U64List3} {lh w : Nat}
    {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (hwB : 24 * w ≤ 1024 * 2 ^ 64)
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr)
      (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨w, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMulti cap rr (.cons lh .nil) Ind mproof lh = 1) :
    v6FriMmcs.verifyMultiBatch root #[⟨w, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true := by
  show (prunedMmcs (ext3HasherSep .v6Batch)).verifyMultiBatch root #[⟨w, lh⟩] _ rows pp = true
  rw [prunedMmcs_ext3]
  have hfd : (flatDims (#[⟨w, lh⟩] : Array Dimensions).toList).toArray = #[⟨3 * w, lh⟩] := by
    simp [flatDims]
  rw [hfd]
  have hwid' : ∀ r ∈ (rows.map fun r => (flatRows r.toList).toArray).toList,
      Merkle.widthsMatch (#[⟨3 * w, lh⟩] : Array Dimensions).toList r.toList = true ∧
        8 * (r.toList.map Array.size).sum ≤ 1024 * 2 ^ 64 := by
    intro r hr
    simp only [Array.toList_map, List.mem_map] at hr
    obtain ⟨r0, hr0, rfl⟩ := hr
    have hw := hwid r0 hr0
    have hwf := (widthsMatch_flat [⟨w, lh⟩] r0.toList).trans hw
    simp only [flatDims, List.map_cons, List.map_nil] at hwf
    refine ⟨by simpa using hwf, ?_⟩
    rcases hrl : flatRows r0.toList with _ | ⟨row, _ | ⟨_, _⟩⟩ <;> rw [hrl] at hwf
    · simp [Merkle.widthsMatch] at hwf
    · simp [Merkle.widthsMatch] at hwf ⊢; omega
    · simp [Merkle.widthsMatch] at hwf
  exact batch_prunedMmcs hcap (by simp [HeightsRel, natListToList]) (by simp)
    (by simp [Merkle.maxLogHeight]) hI hnq hrows (fun r hr => (hwid' r hr).1)
    (fun r hr => (hwid' r hr).2) hvIdx hpp hok

/-- **One multi-arity commit-phase opening** of width `2 ^ a` for `a ≤ 3` (in particular
`a ∈ {1, 2, 3}`, widths `2`, `4`, `8`). -/
theorem commitRound_prunedMmcs_multi {cap : DigestBytesList} {rr : U64List3} {lh a : Nat}
    {Ind : BitListList} {mproof : DigestBytesList} {root : Digest} {chIdx : Array Nat}
    {nq k : Nat} {rows : Array (Array (Array GoldilocksExt3))} {pp : PrunedPaths Digest}
    (ha : a ≤ 3)
    (hcap : CapRel cap root)
    (hI : LRel (fun bits i => bitsToNum bits = i >>> k) (bitListListToList Ind) chIdx.toList)
    (hnq : chIdx.size = nq)
    (hrows : LRel RowsRel (u64List3ToList rr)
      (rows.map fun r => (flatRows r.toList).toArray).toList)
    (hwid : ∀ r ∈ rows.toList, Merkle.widthsMatch [⟨2 ^ a, lh⟩] r.toList = true)
    (hvIdx : ValidQueryIndices lh Ind) (hpp : PathsRel mproof pp)
    (hok : mmcsVerifyMulti cap rr (.cons lh .nil) Ind mproof lh = 1) :
    v6FriMmcs.verifyMultiBatch root #[⟨2 ^ a, lh⟩]
      (Array.ofFn (n := nq) fun t => chIdx.getD t.val 0 >>> k) rows pp = true :=
  commitRound_prunedMmcs_width (by match a, ha with | 0, _ | 1, _ | 2, _ | 3, _ => decide)
    hcap hI hnq hrows hwid hvIdx hpp hok

/-! ## Flattening multi-arity rows -/

/-- The mirror's flattening of a list of canonical cubic-extension elements, in order. -/
def flatExtList : List GoldilocksExt3 → U64List
  | [] => .nil
  | x :: xs => flattenExtOnto (extGlOf x) (flatExtList xs)

/-- The mirror's flattening of a commit-phase row of arbitrary width. -/
def flatRowMulti (row : Array GoldilocksExt3) : U64List :=
  flatExtList row.toList

/-- The mirror's flattening of a four-entry row. -/
def flatRow4 (row : Array GoldilocksExt3) : U64List :=
  flatten4 (extGlOf (row.getD 0 0)) (extGlOf (row.getD 1 0))
    (extGlOf (row.getD 2 0)) (extGlOf (row.getD 3 0))

/-- The mirror's flattening of an eight-entry row. -/
def flatRow8 (row : Array GoldilocksExt3) : U64List :=
  flatten8 (extGlOf (row.getD 0 0)) (extGlOf (row.getD 1 0))
    (extGlOf (row.getD 2 0)) (extGlOf (row.getD 3 0))
    (extGlOf (row.getD 4 0)) (extGlOf (row.getD 5 0))
    (extGlOf (row.getD 6 0)) (extGlOf (row.getD 7 0))

private theorem lrel_wRel_flatExtList : ∀ xs : List GoldilocksExt3,
    LRel WRel (u64ListToList (flatExtList xs)) (xs.flatMap fun e => [e.c0, e.c1, e.c2])
  | [] => trivial
  | e :: xs => by
    simp only [flatExtList, flattenExtOnto, extGlOf, u64ListToList, List.flatMap_cons,
      List.cons_append, List.nil_append, LRel]
    exact ⟨wRel_toNat e.c0, wRel_toNat e.c1, wRel_toNat e.c2, lrel_wRel_flatExtList xs⟩

private theorem u64ListLen_flatExtList : ∀ xs : List GoldilocksExt3,
    u64ListLen (flatExtList xs) = 3 * xs.length
  | [] => rfl
  | _ :: xs => by
    simp only [flatExtList, flattenExtOnto, u64ListLen, List.length_cons,
      u64ListLen_flatExtList xs]
    omega

/-- Flattening an extension row yields three base words per entry. -/
theorem u64ListLen_flatRowMulti (row : Array GoldilocksExt3) :
    u64ListLen (flatRowMulti row) = 3 * row.size :=
  u64ListLen_flatExtList row.toList

/-- **A flattened extension row is `flatten3` of the row**, as one opened row. -/
theorem rowsRel_flatRowMulti (row : Array GoldilocksExt3) :
    RowsRel (.cons (flatRowMulti row) .nil) #[flatten3 row] := by
  simp only [RowsRel, flatRowMulti, u64ListListToList, LRel, flatten3_toList, and_true]
  exact lrel_wRel_flatExtList row.toList

/-- **A flattened 4-tuple is `flatten3` of the 4-entry row**, as one opened row. -/
theorem rowsRel_flatten4 (x0 x1 x2 x3 : GoldilocksExt3) :
    RowsRel (.cons (flatten4 (extGlOf x0) (extGlOf x1) (extGlOf x2) (extGlOf x3)) .nil)
      #[flatten3 #[x0, x1, x2, x3]] :=
  rowsRel_flatRowMulti #[x0, x1, x2, x3]

/-- **A flattened 8-tuple is `flatten3` of the 8-entry row**, as one opened row. -/
theorem rowsRel_flatten8 (x0 x1 x2 x3 x4 x5 x6 x7 : GoldilocksExt3) :
    RowsRel (.cons (flatten8 (extGlOf x0) (extGlOf x1) (extGlOf x2) (extGlOf x3)
        (extGlOf x4) (extGlOf x5) (extGlOf x6) (extGlOf x7)) .nil)
      #[flatten3 #[x0, x1, x2, x3, x4, x5, x6, x7]] :=
  rowsRel_flatRowMulti #[x0, x1, x2, x3, x4, x5, x6, x7]

theorem flatRow2_eq_flatRowMulti {row : Array GoldilocksExt3} (h : row.size = 2) :
    flatRow2 row = flatRowMulti row := by
  rcases row with ⟨l⟩
  simp only [List.size_toArray] at h
  rcases l with _ | ⟨a0, _ | ⟨a1, _ | ⟨_, _⟩⟩⟩ <;>
    simp [flatRow2, flatRowMulti, flatExtList, flatten2] at h ⊢

theorem flatRow4_eq_flatRowMulti {row : Array GoldilocksExt3} (h : row.size = 4) :
    flatRow4 row = flatRowMulti row := by
  rw [show flatRowMulti row = flatRowMulti #[row.getD 0 0, row.getD 1 0, row.getD 2 0,
      row.getD 3 0] from congrArg flatRowMulti (array_eta4 row 0 h)]
  rfl

theorem flatRow8_eq_flatRowMulti {row : Array GoldilocksExt3} (h : row.size = 8) :
    flatRow8 row = flatRowMulti row := by
  rw [show flatRowMulti row = flatRowMulti #[row.getD 0 0, row.getD 1 0, row.getD 2 0,
      row.getD 3 0, row.getD 4 0, row.getD 5 0, row.getD 6 0, row.getD 7 0]
      from congrArg flatRowMulti (array_eta8 row 0 h)]
  rfl

/-- The mirror's 4-entry row, when accepted, flattens CertiFRI's `placeRowMulti`. -/
theorem flatten4_reconEvals4 (K : Nat) (f : GoldilocksExt3) (sl : ExtGlList)
    (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl).ok ≠ 0) :
    let ev := reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl
    flatten4 ev.e0 ev.e1 ev.e2 ev.e3 =
      flatRow4 (placeRowMulti (2 ^ 2) f sa (K % 2 ^ 2)) := by
  intro ev
  rcases sa with ⟨l⟩
  have hsl := eq_extListOf sl l hs
  subst hsl
  rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨_, _⟩⟩⟩⟩ <;>
    try (simp [extListOf, reconEvals4] at hok; done)
  simp only [ev, extListOf, reconEvals4_placeRowMulti, flatRow4]

/-- The mirror's 8-entry row, when accepted, flattens CertiFRI's `placeRowMulti`. -/
theorem flatten8_reconEvals8 (K : Nat) (f : GoldilocksExt3) (sl : ExtGlList)
    (sa : Array GoldilocksExt3) (hs : ExtListRel sl sa)
    (hok : (reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f)
      sl).ok ≠ 0) :
    let ev := reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f) sl
    flatten8 ev.e0 ev.e1 ev.e2 ev.e3 ev.e4 ev.e5 ev.e6 ev.e7 =
      flatRow8 (placeRowMulti (2 ^ 3) f sa (K % 2 ^ 3)) := by
  intro ev
  rcases sa with ⟨l⟩
  have hsl := eq_extListOf sl l hs
  subst hsl
  rcases l with _ | ⟨t0, _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | ⟨t6, _ |
    ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp [extListOf, reconEvals8] at hok; done)
  simp only [ev, extListOf, reconEvals8_placeRowMulti, flatRow8]

/-! ## The rows of a multi-arity fold chain -/

/-- Round `k` of `chainRow` has length `2 ^ arities.getD k 1`. -/
theorem chainRow_size (n : Nat) (arities : List Nat) (ros : Array GoldilocksExt3)
    (sibs : Nat → Array GoldilocksExt3) (betas : Array GoldilocksExt3) (index k : Nat) :
    (chainRow n arities ros sibs betas index k).size = 2 ^ arities.getD k 1 := by
  simp [chainRow, placeRowMulti]

/-- Round `i` of `checkQueryTensorMulti`'s rows has length `2 ^ arities.getD i 1`. -/
theorem checkQueryTensorMulti_rows_size (params : FriParams) (shape : ClaimShape)
    (arities : List Nat) (levels : Nat → List OpeningRef)
    (points values : Array GoldilocksExt3) (proof : PcsProof)
    (ch : TensorChallenges GoldilocksExt3) (t index i : Nat) (hi : i < arities.length) :
    ((checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
      ch t index).rows.getD i #[]).size = 2 ^ arities.getD i 1 := by
  unfold checkQueryTensorMulti
  dsimp only
  rw [foldChainMulti_snd, List.getD_eq_getElem _ _ (by simpa using hi)]
  simp [chainRow_size]

/-- **The rows of a query's multi-arity fold chain.** Under the hypotheses of
`verifyQueryMulti_foldChainMulti`, the rows the mirror's `verifyQueryMulti` emits from round `i`
are the flattenings (`flatRowMulti`) of CertiFRI's rows (`chainRow`) of the rounds from `i`.
Covers every schedule accepted by `verifyQueryMulti` (`a ∈ {1, 2, 3}`). -/
theorem verifyQueryMulti_rows_multi (n index logFinal maxLogArity : Nat) (hn : n ≤ 32)
    (arities : List Nat) (ros : Array GoldilocksExt3)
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
        (List.range j).map fun k =>
          flatRowMulti (chainRow n arities ros sibs betas index (i + k)) := by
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
    rw [hdrop] at hlas hroll
    rw [range_succ_map] at hop
    rw [range_succ_map (fun x => flatRowMulti (chainRow n arities ros sibs betas index x))]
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
        placeRowMulti (2 ^ arities[i])
          (foldChainMulti (F := Goldilocks) n arities ros sibs betas index i).1
          (sibs i) ((index >>> cumLogArity arities i) % 2 ^ arities[i]) := by
      unfold chainRow
      rw [List.getD_eq_getElem _ _ hi]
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
      by_cases h1 : a = 1
      · rw [h1] at hm hri key' ⊢
        rw [hm] at hok ⊢
        simp only [h1, beq_self_eq_true, ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals2 (K % 2) (extGlOf f) sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals2 (K % 2) (extGlOf f) sl).ok == 0) = false :=
            beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          have hrow2 := (flatten2_reconEvals2 K f sl (sibs i) hsl hev).trans
            (flatRow2_eq_flatRowMulti (by simp [placeRowMulti]))
          rw [friRound1 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 = K / 2 ^ 1 by rfl, hri] at hok ⊢
          dsimp only at hok ⊢
          simp only [u64ListListToList]
          rw [hrow2, key' hok]
      by_cases h2 : a = 2
      · rw [h2] at hm hri key' ⊢
        rw [hm] at hok ⊢
        simp only [h2, show (2 == 1) = false by rfl, beq_self_eq_true, Bool.false_eq_true,
          ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals4 (K % 2 + K / 2 % 2 + K / 2 % 2) (extGlOf f) sl).ok == 0) =
              false := beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          have hrow4 := (flatten4_reconEvals4 K f sl (sibs i) hsl hev).trans
            (flatRow4_eq_flatRowMulti (by simp [placeRowMulti]))
          rw [friRound2 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 / 2 = K / 2 ^ 2 by omega, hri] at hok ⊢
          dsimp only at hok ⊢
          simp only [u64ListListToList]
          rw [hrow4, key' hok]
      by_cases h3 : a = 3
      · rw [h3] at hm hri key' ⊢
        rw [hm] at hok ⊢
        simp only [h3, show (3 == 1) = false by rfl, show (3 == 2) = false by rfl,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, bitsOfNat] at hok ⊢
        by_cases hev : (reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f)
            sl).ok = 0
        · simp [hev] at hok
        · have hevf : ((reconEvals8 (K % 2 + 2 * (K / 2 % 2) + 4 * (K / 2 / 2 % 2)) (extGlOf f)
              sl).ok == 0) = false := beq_false_of_ne hev
          simp only [hevf, Bool.false_eq_true, ↓reduceIte, Nat.add_sub_cancel] at hok ⊢
          have hrow8 := (flatten8_reconEvals8 K f sl (sibs i) hsl hev).trans
            (flatRow8_eq_flatRowMulti (by simp [placeRowMulti]))
          rw [friRound3 n c m K (by omega) hn f t sl (sibs i) hsl hev] at hok ⊢
          rw [show K / 2 / 2 / 2 = K / 2 ^ 3 by omega, hri] at hok ⊢
          dsimp only at hok ⊢
          simp only [u64ListListToList]
          rw [hrow8, key' hok]
      have hne1 : (a == 1) = false := beq_false_of_ne h1
      have hne2 : (a == 2) = false := beq_false_of_ne h2
      have hne3 : (a == 3) = false := beq_false_of_ne h3
      simp [hne1, hne2, hne3] at hok

/-- **The rows of one multi-arity query from the mirror's.** When the mirror's `verifyQueryMulti`
accepts on schedule `arities` from the first domain of log-size `n ≤ 32`, with reduced openings
agreeing with CertiFRI's `reducedOpeningsTensorMulti`, the rows it emits are the flattenings
(`flatRowMulti`) of `checkQueryTensorMulti`'s rows. Works for any `logFinal`. -/
theorem queryRowsMulti_of_mirror {params : FriParams} {shape : ClaimShape}
    {arities : List Nat} {levels : Nat → List OpeningRef}
    {points values : Array GoldilocksExt3} {proof : PcsProof}
    {ch : TensorChallenges GoldilocksExt3} {t index n logFinal : Nat}
    (hn : logMaxHeight params.logBlowup shape = n) (hn32 : n ≤ 32)
    {b0 : RollBucket} {roRest : RollBucketList} {betasM : ExtGlList}
    {qSibs : ExtGlListList} {las : NatList} {maxLogArity : Nat}
    (hlas : natListToList las = arities)
    (h0 : b0.ro = extGlOf
      ((reducedOpeningsTensorMulti (F := Goldilocks) n arities levels ch.schedule points values
        (queryRows proof t) index).getD 0 0))
    (hroll : RollRel n arities roRest
      ((reducedOpeningsTensorMulti (F := Goldilocks) n arities levels ch.schedule points values
        (queryRows proof t) index).toList.drop 1))
    (hbet : LRel ExtRel (extGlListToList betasM) ch.betas.toList)
    (hsib : LRel ExtListRel (extGlListListToList qSibs)
      ((List.range arities.length).map fun i => siblingsMulti proof i t))
    (hvq : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index)
      n roRest logFinal maxLogArity).ok ≠ 0) :
    u64ListListToList (verifyQueryMulti b0.ro betasM qSibs las
        (bitsOfNat n index) n roRest logFinal maxLogArity).rows =
      (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
        ch t index).rows.map flatRowMulti := by
  set ros := reducedOpeningsTensorMulti (F := Goldilocks) n arities levels ch.schedule points
    values (queryRows proof t) index with hros
  set sibs : Nat → Array GoldilocksExt3 := fun i => siblingsMulti proof i t with hsibs
  have hok1 : (verifyQueryMulti b0.ro betasM qSibs las (bitsOfNat n index)
      n roRest logFinal maxLogArity).ok = 1 :=
    (verifyQueryMulti_ok01 qSibs b0.ro betasM las (bitsOfNat n index)
      n roRest logFinal maxLogArity).resolve_left hvq
  have hc0 : cumLogArity arities 0 = 0 := rfl
  have hf0 : (foldChainMulti (F := Goldilocks) n arities ros sibs ch.betas index 0).1 =
      ros.getD 0 0 := rfl
  have hrows := verifyQueryMulti_rows_multi n index logFinal maxLogArity hn32 arities ros sibs
    ch.betas arities.length 0 qSibs betasM las roRest (by simp) (by rw [hc0]; omega)
    (by rw [List.drop_zero]; exact hlas) (by rw [List.drop_zero]; exact hbet)
    (by simpa [hsibs] using hsib) (by rw [hc0, Nat.sub_zero]; exact hroll)
    (by rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0]; exact hok1)
  rw [hc0, Nat.sub_zero, Nat.shiftRight_zero, hf0, ← h0] at hrows
  rw [hrows]
  unfold checkQueryTensorMulti
  dsimp only
  rw [hn, foldChainMulti_snd, List.map_map]
  apply List.map_congr_left
  intro k _
  simp [hros, hsibs]

/-! ## The multi-arity commit-phase rounds -/

/-- The mirror's rows of a query from round `i` on are the flattenings (`flatRowMulti`) of
CertiFRI's rows of the rounds from `i`. -/
def RowsFromMulti (i : Nat) (q : U64ListList) (cr : List (Array GoldilocksExt3)) : Prop :=
  u64ListListToList q = (cr.drop i).map flatRowMulti

/-- Peeling the rows of round `i` off every query: the peeled row is the flattening of CertiFRI's
row of round `i`, and the rest are the rows from round `i + 1`. -/
theorem peelRoundRows_rel_multi (i : Nat) : ∀ (allRows : U64List3)
    (crows : List (List (Array GoldilocksExt3))),
    LRel (RowsFromMulti i) (u64List3ToList allRows) crows → (peelRoundRows allRows).ok ≠ 0 →
    LRel (fun q cr => q = .cons (flatRowMulti (cr.getD i #[])) .nil)
        (u64List3ToList (peelRoundRows allRows).roundRows) crows ∧
      LRel (RowsFromMulti (i + 1)) (u64List3ToList (peelRoundRows allRows).remRows) crows
  | .nil, [], _, _ => by simp [peelRoundRows, u64List3ToList, LRel]
  | .nil, _ :: _, h, _ => h.elim
  | .cons _ _, [], h, _ => h.elim
  | .cons qrows rest, cr :: crs, ⟨hq, hrest⟩, hok => by
    cases qrows with
    | nil => simp [peelRoundRows] at hok
    | cons rRow qrest =>
      have hok' : (peelRoundRows rest).ok ≠ 0 := by simpa [peelRoundRows] using hok
      obtain ⟨h1, h2⟩ := peelRoundRows_rel_multi i rest crs hrest hok'
      unfold RowsFromMulti at hq
      generalize hd : cr.drop i = ds at hq
      cases ds with
      | nil => simp [u64ListListToList] at hq
      | cons p ps =>
        simp only [u64ListListToList, List.map_cons, List.cons.injEq] at hq
        have hp : cr.getD i #[] = p := list_getD_of_drop cr i #[] p ps hd
        have hps : cr.drop (i + 1) = ps := drop_succ_of cr i p ps hd
        simp only [peelRoundRows, u64List3ToList]
        exact ⟨⟨by dsimp only; rw [hp, hq.1], h1⟩, ⟨by unfold RowsFromMulti; rw [hps, hq.2], h2⟩⟩

private theorem lrel_rowsRel_round_multi {i nq : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq) {L : List U64ListList}
    (h : LRel (fun q cr => q = .cons (flatRowMulti (cr.getD i #[])) .nil) L rowsC.toList) :
    LRel RowsRel L (((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList) := by
  have heq : ((Array.ofFn (n := nq) fun t =>
        #[(rowsC.getD t.val []).getD i #[]]).map
        fun r => (flatRows r.toList).toArray).toList =
      rowsC.toList.map fun cr => #[flatten3 (cr.getD i #[])] := by
    subst hrc
    apply List.ext_getElem
    · simp
    · intro t _ _
      simp [flatRows, Array.getD_eq_getD_getElem?]
  rw [heq]
  exact LRel.map_right _ (fun _ _ hq => by rw [hq]; exact rowsRel_flatRowMulti _) h

private theorem widths_round_multi {lh nq i w : Nat}
    {rowsC : Array (List (Array GoldilocksExt3))}
    (hw : ∀ t, t < nq → ((rowsC.getD t []).getD i #[]).size = w) :
    ∀ r ∈ (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD i #[]]).toList,
      Merkle.widthsMatch [⟨w, lh⟩] r.toList = true := by
  intro r hr
  simp only [Array.toList_ofFn, List.mem_ofFn] at hr
  obtain ⟨t, rfl⟩ := hr
  simp only [Merkle.widthsMatch, Bool.and_eq_true, beq_iff_eq, and_true]
  exact hw t.val t.isLt

private theorem len_extractStepArities : ∀ steps : CommitPhaseMultiStepList,
    (natListToList (extractStepArities steps)).length = commitStepListLen steps
  | .nil => rfl
  | .cons _ rest => by
    simp only [extractStepArities, natListToList, List.length_cons, commitStepListLen,
      len_extractStepArities rest]
    omega

/-- **The rounds of an accepted `verifyCommitMulti`**, from round `i` of a multi-arity schedule
`arities`: with steps and caps related to CertiFRI's commit-phase openings and commitments from
round `i`, index bits whose values are CertiFRI's indices shifted by `cumLogArity arities i`, and
rows of every query that are the flattenings of CertiFRI's rows from round `i` (of width
`2 ^ arities.getD j 1` at each round `j`), every remaining round passes CertiFRI's check of its
commitment at width `2 ^ arities.getD (i + k) 1` and shift `cumLogArity arities (i + k + 1)`. -/
theorem verifyCommitMulti_rounds_multi {proof : PcsProof} {n nq mla : Nat} {arities : List Nat}
    {chIdx : Array Nat} (hn : n ≤ 32) (hnq : chIdx.size = nq)
    {rowsC : Array (List (Array GoldilocksExt3))} (hrc : rowsC.size = nq)
    (hwid : ∀ t, t < nq → ∀ j, j < arities.length →
      ((rowsC.getD t []).getD j #[]).size = 2 ^ arities.getD j 1) :
    ∀ (steps : CommitPhaseMultiStepList) (comms : MerkleCapList) (allRows : U64List3)
      (indices : BitListList) (i : Nat),
      LRel StepRel (commitStepListToList steps) (proof.commitPhaseOpenings.toList.drop i) →
      LRel CapRel (merkleCapListToList comms) (proof.commitPhaseCommits.toList.drop i) →
      natListToList (extractStepArities steps) = arities.drop i →
      LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities i)
        (bitListListToList indices) chIdx.toList →
      ValidQueryIndices (n - cumLogArity arities i) indices →
      LRel (RowsFromMulti i) (u64List3ToList allRows) rowsC.toList →
      verifyCommitMulti steps comms allRows indices (n - cumLogArity arities i) mla = 1 →
      ∀ k, k < commitStepListLen steps →
        ∃ root opening, proof.commitPhaseCommits[i + k]? = some root ∧
          proof.commitPhaseOpenings[i + k]? = some opening ∧
          v6FriMmcs.verifyMultiBatch root
            #[⟨2 ^ arities.getD (i + k) 1, n - cumLogArity arities (i + k + 1)⟩]
            (Array.ofFn (n := nq) fun t =>
              chIdx.getD t.val 0 >>> cumLogArity arities (i + k + 1))
            (Array.ofFn (n := nq) fun t => #[(rowsC.getD t.val []).getD (i + k) #[]])
            opening.openingProof = true
  | .nil, _, _, _, _, _, _, _, _, _, _, _, _, hk => by simp [commitStepListLen] at hk
  | .cons _ _, .nil, _, _, _, _, _, _, _, _, _, h, _, _ => by simp [verifyCommitMulti] at h
  | .cons st srest, .cons c crest, allRows, indices, i, hst, hcap, har, hidx, hval, hrows, h,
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
    have hdropA : arities.drop i = st.logArity :: natListToList (extractStepArities srest) :=
      har.symm
    have hi : i < arities.length := by
      by_contra hge
      rw [List.drop_eq_nil_of_le (by omega)] at hdropA
      cases hdropA
    have haGet : arities[i] = st.logArity := by
      rw [List.drop_eq_getElem_cons hi, List.cons.injEq] at hdropA
      exact hdropA.1
    have haGetD : arities.getD i 1 = st.logArity := by
      rw [List.getD_eq_getElem _ _ hi, haGet]
    have har' : natListToList (extractStepArities srest) = arities.drop (i + 1) :=
      (drop_succ_of arities i st.logArity _ hdropA).symm
    have hC : cumLogArity arities (i + 1) = cumLogArity arities i + st.logArity := by
      rw [cumLogArity_succ arities hi, haGet]
    have hnxt : n - cumLogArity arities i - st.logArity = n - cumLogArity arities (i + 1) := by
      rw [hC]; omega
    simp only [verifyCommitMulti] at h
    by_cases h1 : (st.logArity == 0 || decide (st.logArity > mla) ||
        decide (n - cumLogArity arities i < st.logArity)) = true
    · rw [ite_eq_left h1] at h; cases h
    rw [ite_eq_right h1] at h
    have haLe : st.logArity ≤ 32 := by
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at h1
      omega
    by_cases h2 : (extGlListListLen st.siblingValues != bitListListLen indices) = true
    · rw [ite_eq_left h2] at h; cases h
    rw [ite_eq_right h2] at h
    by_cases h3 : ((peelRoundRows allRows).ok == 0) = true
    · rw [ite_eq_left h3] at h; cases h
    rw [ite_eq_right h3] at h
    by_cases h4 : (mmcsVerifyMulti c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities i - st.logArity) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities i - st.logArity) == 0) = true
    · rw [ite_eq_left h4] at h; cases h
    rw [ite_eq_right h4] at h
    have hpeel : (peelRoundRows allRows).ok ≠ 0 := by simpa using h3
    obtain ⟨hround, hrem⟩ := peelRoundRows_rel_multi i allRows rowsC.toList hrows hpeel
    have hmm : mmcsVerifyMulti c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities (i + 1)) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities (i + 1)) = 1 := by
      rw [← hnxt]
      exact (mmcsVerifyMulti_zero_or_one c (peelRoundRows allRows).roundRows
        (.cons (n - cumLogArity arities i - st.logArity) .nil)
        (dropIndexBits indices st.logArity) st.openingProof
        (n - cumLogArity arities i - st.logArity)).resolve_left (by simpa using h4)
    have hidx' : LRel (fun bits idx => bitsToNum bits = idx >>> cumLogArity arities (i + 1))
        (bitListListToList (dropIndexBits indices st.logArity)) chIdx.toList := by
      rw [hC]
      exact lrel_dropIndexBits_shift st.logArity (cumLogArity arities i) indices chIdx.toList
        hval hidx
    have hval' : ValidQueryIndices (n - cumLogArity arities (i + 1))
        (dropIndexBits indices st.logArity) := by
      rw [← hnxt]
      exact dropIndexBits_valid st.logArity indices hval
    cases k with
    | zero =>
      refine ⟨root, o, array_getElem?_of_drop _ i root roots hdc,
        array_getElem?_of_drop _ i o os hdo, ?_⟩
      simp only [Nat.add_zero]
      have hwB : 24 * 2 ^ arities.getD i 1 ≤ 1024 * 2 ^ 64 := by
        rw [haGetD]
        have hpow : 2 ^ st.logArity ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) haLe
        omega
      exact commitRound_prunedMmcs_width hwB hcr hidx' hnq
        (lrel_rowsRel_round_multi hrc hround)
        (widths_round_multi fun t ht => hwid t ht i hi) hval' hso.2.2 hmm
    | succ k =>
      have hdo' : proof.commitPhaseOpenings.toList.drop (i + 1) = os := drop_succ_of _ i o os hdo
      have hdc' : proof.commitPhaseCommits.toList.drop (i + 1) = roots :=
        drop_succ_of _ i root roots hdc
      have ih := verifyCommitMulti_rounds_multi hn hnq hrc hwid srest crest
        (peelRoundRows allRows).remRows (dropIndexBits indices st.logArity) (i + 1)
        (by rw [hdo']; exact hst) (by rw [hdc']; exact hcap) har' hidx' hval' hrem
        (by rw [← hnxt]; exact h) k (by simp [commitStepListLen] at hk; omega)
      rw [show i + (k + 1) = i + 1 + k by omega]
      exact ih

/-- **`commitChecksMulti` from an accepted `verifyCommitMulti`.** -/
theorem commitChecksMulti_of_verifyCommitMulti {proof : PcsProof} {n nq mla : Nat}
    {arities : List Nat} {chIdx : Array Nat} {rowsC : Array (List (Array GoldilocksExt3))}
    {steps : CommitPhaseMultiStepList} {comms : MerkleCapList} {allRows : U64List3}
    {indices : BitListList}
    (hn : n ≤ 32) (hnq : chIdx.size = nq) (hrc : rowsC.size = nq)
    (hst : LRel StepRel (commitStepListToList steps) proof.commitPhaseOpenings.toList)
    (hcap : LRel CapRel (merkleCapListToList comms) proof.commitPhaseCommits.toList)
    (har : natListToList (extractStepArities steps) = arities)
    (hidx : LRel (fun bits idx => bitsToNum bits = idx) (bitListListToList indices) chIdx.toList)
    (hval : ValidQueryIndices n indices)
    (hrows : LRel (RowsFromMulti 0) (u64List3ToList allRows) rowsC.toList)
    (hwid : ∀ t, t < nq → ∀ i, i < arities.length →
      ((rowsC.getD t []).getD i #[]).size = 2 ^ arities.getD i 1)
    (hok : verifyCommitMulti steps comms allRows indices n mla = 1) :
    commitChecksMulti v6FriMmcs nq n arities proof.commitPhaseCommits
      proof.commitPhaseOpenings chIdx rowsC = true := by
  have hlen : commitStepListLen steps = arities.length := by
    rw [← len_extractStepArities, har]
  have hrounds := verifyCommitMulti_rounds_multi (proof := proof) (n := n) (nq := nq) (mla := mla)
    (arities := arities) hn hnq hrc hwid steps comms allRows indices 0
    (by rw [List.drop_zero]; exact hst) (by rw [List.drop_zero]; exact hcap)
    (by rw [List.drop_zero]; exact har) (by simpa using hidx) (by simpa using hval) hrows
    (by simpa using hok)
  unfold commitChecksMulti
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range, ← hlen] at hi
  obtain ⟨root, op, h1, h2, h3⟩ := hrounds i hi
  rw [Nat.zero_add] at h1 h2 h3
  split
  · rename_i r o hr ho
    obtain rfl : r = root := Option.some.inj (hr.symm.trans h1)
    obtain rfl : o = op := Option.some.inj (ho.symm.trans h2)
    exact h3
  · rename_i hne
    exact (hne root op h1 h2).elim

/-! ## The commit phase of an accepted multi-arity PCS check -/

private theorem sibsAt_rel_multi (t : Nat) : ∀ (steps : CommitPhaseMultiStepList)
    (ps : List (CommitPhaseStep GoldilocksExt3 (PrunedPaths Digest))),
    LRel StepRel (commitStepListToList steps) ps →
    (∀ st ∈ commitStepListToList steps, t < extGlListListLen st.siblingValues) →
    LRel ExtListRel (extGlListListToList (sibsAt (extractStepSibs steps) t))
      (ps.map fun o => o.siblingValues.getD t #[])
  | .nil, [], _, _ => trivial
  | .nil, _ :: _, h, _ => absurd h id
  | .cons _ _, [], h, _ => absurd h id
  | .cons st rest, o :: ps, ⟨hst, hrest⟩, hlen => by
    refine ⟨?_, sibsAt_rel_multi t rest ps hrest
      (fun st' h => hlen st' (List.mem_cons_of_mem _ h))⟩
    have hlt : t < (extGlListListToList st.siblingValues).length := by
      rw [len_extGlListListToList]; exact hlen st List.mem_cons_self
    have hlt' : t < o.siblingValues.toList.length := by
      rw [← hst.2.1.length_eq]; exact hlt
    have hrel := lrel_getElem hst.2.1 t hlt hlt'
    rw [sibAt_eq_getD, List.getD_eq_getElem _ _ hlt]
    have hget : o.siblingValues.getD t #[] = o.siblingValues.toList[t] := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, List.getElem?_eq_getElem hlt',
        Option.getD_some]
    dsimp only
    rw [hget]
    exact hrel

private theorem range_map_siblingsMulti (proof : PcsProof) (t : Nat) :
    (List.range proof.commitPhaseOpenings.size).map (fun i => siblingsMulti proof i t) =
      proof.commitPhaseOpenings.toList.map fun o => o.siblingValues.getD t #[] := by
  apply List.ext_getElem
  · simp
  · intro i h1 _
    simp only [List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i < proof.commitPhaseOpenings.size := by simpa using h1
    unfold siblingsMulti
    rw [Array.getElem?_eq_getElem hi]

/-- **Multi-arity `commitChecksMulti` from an accepted mirror PCS check**, for any schedule
`arities` matching the proof's step arities, any round-level opening map `levels`, and any
CertiFRI challenges whose folding challenges and query indices agree with the mirror's (with no
restriction on `logFinalPolyLen` or `maxLogArity` beyond the mirror's own acceptance). -/
theorem commitChecksMulti_of_pcsArgs {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {shape : ClaimShape} {arities : List Nat}
    {levels : Nat → List OpeningRef} {points values : Array GoldilocksExt3} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup shape = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    {ch : TensorChallenges GoldilocksExt3}
    (hbet : LRel ExtRel (extGlListToList a.betaRes.vals) ch.betas.toList)
    (hidx : LRel (fun bits i => bitsToNum bits = i) (bitListListToList a.indices) ch.indices.toList)
    (hval : ValidQueryIndices a.logGmax a.indices)
    (hros : ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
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
            (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights
            a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup
            a.pinning).buckets
            a.heightInfos (bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning
            a.z0).rollBuckets = .cons b0 roRest →
          b0.ro = extGlOf ((reducedOpeningsTensorMulti (F := Goldilocks)
            (logMaxHeight params.logBlowup shape) arities levels ch.schedule points values
            (queryRows proof t) (ch.indices.getD t 0)).getD 0 0) ∧
          RollRel a.logGmax arities roRest
            ((reducedOpeningsTensorMulti (F := Goldilocks)
              (logMaxHeight params.logBlowup shape) arities levels ch.schedule points values
              (queryRows proof t) (ch.indices.getD t 0)).toList.drop 1)) :
    commitChecksMulti v6FriMmcs params.numQueries (logMaxHeight params.logBlowup shape) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
            ch t.val (ch.indices.getD t.val 0)).map (·.rows)) = true := by
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  have hn32 : a.logGmax ≤ 32 := by omega
  obtain ⟨boS1, boS2, boQ, io3, p, hio, hprep, hloop, hcomm⟩ := accepts_queryLoop_commit hacc
  obtain ⟨-, hsibLen⟩ := pcsFriVerify_counts hacc
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hidx.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hstepsLen : proof.commitPhaseOpenings.size = arities.length := by
    rw [← Array.length_toList, ← hF.2.2.2.1.length_eq, len_commitStepListToList,
      ← len_extractStepArities, har]
  obtain ⟨hlenRows, hnth⟩ := queryLoop_rows (extractStepArities a.opening.commitPhaseOpenings)
    a.initBuckets a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices
    a.logDegrees a.zeta a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity
    a.betaRes.vals a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop
  set results := Array.ofFn (n := params.numQueries) fun t =>
    checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof ch
      t.val (ch.indices.getD t.val 0)
  have hrowsRel : LRel (RowsFromMulti 0)
      (u64List3ToList (a.queryLoopOn boS1.openedValues boS2.openedValues boQ.openedValues
        p).allRows) (results.map (·.rows)).toList := by
    unfold PcsArgs.queryLoopOn
    apply lrel_of_rowsAt
    · rw [hlenRows]
      simp [results, hlenIdx, hnq]
    · intro t ht
      have ht' : t < params.numQueries := by simpa [results] using ht
      have hgt : (results.map (·.rows)).toList[t] =
          (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
            ch t (ch.indices.getD t 0)).rows := by
        simp only [Array.getElem_toList, Array.getElem_map, results, Array.getElem_ofFn]
      unfold RowsFromMulti
      rw [hgt, List.drop_zero, hnth t (by omega)]
      have hq := queryLoop_nth (extractStepArities a.opening.commitPhaseOpenings) a.initBuckets
        a.heightInfos a.colWeights a.stage1 a.stage2 a.qOpened a.prepIndices a.logDegrees a.zeta
        a.logBlowup a.logGmax (a.logBlowup + a.logFinalPolyLen) a.maxLogArity a.betaRes.vals
        a.opening.finalPoly a.pinning a.z0 a.prepOpt a.indices _ _ _ _ _ hloop t (by omega)
      obtain ⟨hqb, hfin, b0, roRest, hrb, -, hvq, -⟩ := verifyOneQuery_spec hq
      obtain ⟨h0, hroll⟩ := hros boS1 boS2 boQ io3 p hio hprep t ht' hqb hfin b0 roRest hrb
      have hbits : bitsAt a.indices t = bitsOfNat a.logGmax (ch.indices.getD t 0) := by
        rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hidx hval t
          (by omega)]
        congr 1
        rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
      have hsib : LRel ExtListRel
          (extGlListListToList (sibsAt (extractStepSibs a.opening.commitPhaseOpenings) t))
          ((List.range arities.length).map fun i => siblingsMulti proof i t) := by
        rw [← hstepsLen, range_map_siblingsMulti]
        exact sibsAt_rel_multi t _ _ hF.2.2.2.1
          (fun st hst => by rw [hsibLen st hst]; omega)
      rw [verifyOneQuery_rows hq hrb]
      rw [hbits] at hvq ⊢
      rw [hn] at h0 hroll
      exact queryRowsMulti_of_mirror hn hn32 har h0 hroll hbet hsib hvq
  have hwid : ∀ t, t < params.numQueries → ∀ i, i < arities.length →
      (((results.map (·.rows)).getD t []).getD i #[]).size = 2 ^ arities.getD i 1 := by
    intro t ht i hi
    have hgt : (results.map (·.rows)).getD t [] =
        (checkQueryTensorMulti (F := Goldilocks) params shape arities levels points values proof
          ch t (ch.indices.getD t 0)).rows := by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [results, ht]),
        Option.getD_some]
      simp [results]
    rw [hgt]
    exact checkQueryTensorMulti_rows_size params shape arities levels points values proof ch t
      (ch.indices.getD t 0) i hi
  exact commitChecksMulti_of_verifyCommitMulti (by omega)
    (by rw [← Array.length_toList, hidxLen, hnq]) (by simp [results]) hF.2.2.2.1 hF.1 har hidx
    (hn.symm ▸ hval) hrowsRel hwid (hn.symm ▸ hcomm)

/-- **Multi-arity `commitChecksMulti` at `PcsClaims` and `ChalAgree`**, specializing
`commitChecksMulti_of_pcsArgs` to `claimShape claims`, `claimPoints claims`, `claimValues claims`,
and `hag : ChalAgree a ch`. -/
theorem commitChecksMulti_of_claims {a : PcsArgs} (hacc : a.Accepts)
    {params : FriParams} {claims : PcsClaims} {arities : List Nat}
    {levels : Nat → List OpeningRef} {proof : PcsProof}
    (hF : FriRel a.opening proof)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hnq : params.numQueries = a.numQueries)
    (har : natListToList (extractStepArities a.opening.commitPhaseOpenings) = arities)
    {ch : TensorChallenges GoldilocksExt3} (hag : ChalAgree a ch)
    (hros : ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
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
            (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights
            a.stage1 a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup
            a.pinning).buckets
            a.heightInfos (bitsAt a.indices t) a.logGmax a.logBlowup a.zeta a.pinning
            a.z0).rollBuckets = .cons b0 roRest →
          b0.ro = extGlOf ((reducedOpeningsTensorMulti (F := Goldilocks)
            (logMaxHeight params.logBlowup (claimShape claims)) arities levels ch.schedule
            (claimPoints claims) (claimValues claims) (queryRows proof t)
            (ch.indices.getD t 0)).getD 0 0) ∧
          RollRel a.logGmax arities roRest
            ((reducedOpeningsTensorMulti (F := Goldilocks)
              (logMaxHeight params.logBlowup (claimShape claims)) arities levels ch.schedule
              (claimPoints claims) (claimValues claims) (queryRows proof t)
              (ch.indices.getD t 0)).toList.drop 1)) :
    commitChecksMulti v6FriMmcs params.numQueries
      (logMaxHeight params.logBlowup (claimShape claims)) arities
      proof.commitPhaseCommits proof.commitPhaseOpenings ch.indices
      ((Array.ofFn (n := params.numQueries) fun t =>
          checkQueryTensorMulti (F := Goldilocks) params (claimShape claims) arities levels
            (claimPoints claims) (claimValues claims) proof ch t.val
            (ch.indices.getD t.val 0)).map (·.rows)) = true :=
  commitChecksMulti_of_pcsArgs hacc hF hn hnq har hag.betas hag.indices hag.valid hros

/-! ## Non-vacuity -/

/-- The hypotheses of `verifyQueryMulti_rows_multi` hold together on a mixed-arity `[1, 2, 3]`
schedule (exercising `a = 1`, `a = 2`, and `a = 3` in sequence) from index `0`, with zero reduced
openings, siblings, and folding challenges, no roll-in bucket, and final height `0`; the mirror
accepts and emits three flattened rows of word lengths `6`, `12`, and `24`. -/
theorem verifyQueryMulti_rows_multi_ex :
    let arities : List Nat := [1, 2, 3]
    let ros : Array GoldilocksExt3 := #[0, 0, 0, 0]
    let sibs : Nat → Array GoldilocksExt3 := fun i => Array.replicate (2 ^ arities.getD i 1 - 1) 0
    let betas : Array GoldilocksExt3 := #[0, 0, 0]
    let openings : ExtGlListList :=
      .cons (extZeros 1) (.cons (extZeros 3) (.cons (extZeros 7) .nil))
    let bs : ExtGlList := extZeros 3
    let las : NatList := .cons 1 (.cons 2 (.cons 3 .nil))
    0 + 3 = arities.length ∧ cumLogArity arities 0 ≤ 6 ∧
    natListToList las = arities.drop 0 ∧
    LRel ExtRel (extGlListToList bs) (betas.toList.drop 0) ∧
    LRel ExtListRel (extGlListListToList openings)
      ((List.range 3).map fun k => sibs (0 + k)) ∧
    RollRel (6 - cumLogArity arities 0) (arities.drop 0) .nil (ros.toList.drop (0 + 1)) ∧
    (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 6 arities ros sibs betas 0 0).1)
      bs openings las (bitsOfNat (6 - cumLogArity arities 0) (0 >>> cumLogArity arities 0))
      (6 - cumLogArity arities 0) .nil 0 3).ok = 1 ∧
    (u64ListListToList (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 6 arities ros sibs betas 0 0).1)
      bs openings las (bitsOfNat (6 - cumLogArity arities 0) (0 >>> cumLogArity arities 0))
      (6 - cumLogArity arities 0) .nil 0 3).rows).map u64ListLen = [6, 12, 24] := by
  intro arities ros sibs betas openings bs las
  have h1 : 0 + 3 = arities.length := rfl
  have h2 : cumLogArity arities 0 ≤ 6 := by decide
  have h3 : natListToList las = arities.drop 0 := rfl
  have h4 : LRel ExtRel (extGlListToList bs) (betas.toList.drop 0) :=
    ⟨rfl, rfl, rfl, trivial⟩
  have h5 : LRel ExtListRel (extGlListListToList openings)
      ((List.range 3).map fun k => sibs (0 + k)) := by
    refine ⟨⟨rfl, trivial⟩, ⟨rfl, rfl, rfl, trivial⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩, trivial⟩
  have h6 : RollRel (6 - cumLogArity arities 0) (arities.drop 0) .nil
      (ros.toList.drop (0 + 1)) :=
    ⟨rfl, rfl, rfl, rfl⟩
  have h7 : (verifyQueryMulti
      (extGlOf (foldChainMulti (F := Goldilocks) 6 arities ros sibs betas 0 0).1)
      bs openings las (bitsOfNat (6 - cumLogArity arities 0) (0 >>> cumLogArity arities 0))
      (6 - cumLogArity arities 0) .nil 0 3).ok = 1 := by
    simp [arities, openings, bs, las, verifyQueryMulti, bitsOfNat, reconEvals2, reconEvals4,
      reconEvals8, rollinArity, extZeros, extGlOf]
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  rw [verifyQueryMulti_rows_multi 6 0 0 3 (by decide) arities ros sibs betas 3 0
    openings bs las .nil h1 h2 h3 h4 h5 h6 h7]
  simp [u64ListLen_flatRowMulti, chainRow_size, arities, List.range_succ]

end WireBridge
