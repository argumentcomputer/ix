import IxCCAiur.Compression.WireBridge.MirrorClosed

/-! # `pcsLayoutOk` from the mirror's acceptance (`WireBridge.PcsLayoutDerived`)

`pcsLayoutOk` compares four things the mirror's PCS check computes from its own rounds with
CertiFRI's pinned opening claims: the bytes absorbed after `ζ`, that some value is claimed, the
widest opened matrix and the largest number of (matrix, point) openings at one log-height. All
four follow from the relations between the mirror's rounds and CertiFRI's claims that the
mirror's acceptance already gives.

* **The rows.** Every matrix of the claims is `matrixOpening k pts rows`, which zips the points
  with the rows. The claimed values are the rows' values once every matrix has at most as many
  rows as points (`mo_vals`); the claimed width is the first row's width (`mo_width`); the number
  of points is the smaller of the two counts (`mo_numPoints`). `shapeOk` fixes the rows of the
  main, lookup and quotient matrices (two, two and one, the main ones with the pins pushed as a
  third), and the mirror's `appendPinRows` gives every fixed matrix exactly three rows
  (`appendPinRows_three`).
* **The bytes** (`obs_eq`). The mirror writes its four rounds matrix by matrix, row by row; the
  rounds are related to CertiFRI's rows, so the bytes are those of the rows' values in batch,
  matrix, point, column order, which are CertiFRI's claimed values.
* **The widest matrix** (`maxW_eq`). Both sides take the largest first-row width.
* **The openings per height** (`maxOpen_eq`). Under pinning the mirror counts, at a log-height
  `h`, six openings per active circuit of log-height `h` (main at three points, lookup at two,
  quotient at one) and three per such circuit with a fixed trace. CertiFRI's count at `h` is the
  multiplicity of `h` in the list of the log-heights of its (matrix, point) openings, which is the
  same number (`openingsAtHeight_eq`, `count_reps`). The heights both sides range over are the
  log-heights of the active circuits.
* **A claimed value.** Every circuit has a main column (`mainWidthOk`), so the first row of the
  first active circuit's main matrix is not empty.

`pcsLayoutOk_of_rels` states this for any PCS arguments related to CertiFRI's claims as the
mirror's acceptance relates them; `pcsLayoutOk_of_shard` derives those relations for one shard
the mirror's `verifyShardWithFloor` accepts; `pcsLayoutOk_of_root` and `pcsLayoutOk_shardClaims`
state it for every shard of an accepted root run, at the PCS arguments and claims of
`MirrorPcsShard.layout`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

namespace PcsLayout

/-! ## Lists of naturals -/

theorem max2Nat_eq (a b : Nat) : max2Nat a b = max a b := by
  unfold max2Nat
  simp only [Nat.max_def]
  split <;> split <;> omega

theorem foldr_max_append (l1 l2 : List Nat) :
    (l1 ++ l2).foldr max 0 = max (l1.foldr max 0) (l2.foldr max 0) := by
  induction l1 with
  | nil => simp
  | cons x l ih => rw [List.cons_append, List.foldr_cons, List.foldr_cons, ih, Nat.max_assoc]

theorem foldr_max_le {l : List Nat} {b : Nat} (h : ∀ x ∈ l, x ≤ b) : l.foldr max 0 ≤ b := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons x l ih =>
    rw [List.foldr_cons]
    exact Nat.max_le.mpr ⟨h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem le_foldr_max {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons y l ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

/-- Two maxima agree when every value of one family is a value of the other. -/
theorem foldr_max_congr {α β : Type} (l1 : List α) (l2 : List β) (f : α → Nat) (g : β → Nat)
    (h12 : ∀ x ∈ l1, ∃ y ∈ l2, f x = g y) (h21 : ∀ y ∈ l2, ∃ x ∈ l1, g y = f x) :
    (l1.map f).foldr max 0 = (l2.map g).foldr max 0 := by
  apply Nat.le_antisymm
  · refine foldr_max_le fun v hv => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hv
    obtain ⟨y, hy, hxy⟩ := h12 x hx
    rw [hxy]
    exact le_foldr_max (List.mem_map_of_mem hy)
  · refine foldr_max_le fun v hv => ?_
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    obtain ⟨x, hx, hxy⟩ := h21 y hy
    rw [hxy]
    exact le_foldr_max (List.mem_map_of_mem hx)

/-- The number of log-degrees `ld` of `l` with `ld + lb = h`. -/
def cnt (lb : Nat) (l : List Nat) (h : Nat) : Nat := l.countP fun ld => ld + lb == h

/-- Each log-degree of `l`, shifted by `lb`, `n` times. -/
def reps (lb n : Nat) (l : List Nat) : List Nat := l.flatMap fun ld => List.replicate n (ld + lb)

theorem count_reps (lb n : Nat) (l : List Nat) (h : Nat) :
    (reps lb n l).count h = n * cnt lb l h := by
  induction l with
  | nil => simp [reps, cnt]
  | cons x l ih =>
    simp only [reps, cnt, List.flatMap_cons, List.count_append, List.count_replicate,
      List.countP_cons] at ih ⊢
    rw [ih]
    split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero, Nat.zero_add]
    omega

theorem mem_reps {lb n : Nat} {l : List Nat} {h : Nat} :
    h ∈ reps lb n l ↔ 0 < n ∧ ∃ ld ∈ l, h = ld + lb := by
  unfold reps
  simp only [List.mem_flatMap, List.mem_replicate]
  constructor
  · rintro ⟨ld, hld, hn, rfl⟩
    exact ⟨Nat.pos_of_ne_zero hn, ld, hld, rfl⟩
  · rintro ⟨hn, ld, hld, rfl⟩
    exact ⟨ld, hld, Nat.pos_iff_ne_zero.mp hn, rfl⟩

/-! ## Matrices built by `matrixOpening` -/

/-- The values of a matrix, row by row. -/
def rowsVals {E : Type} (R : Array (Array E)) : List E := R.toList.flatMap (·.toList)

/-- The width of the first row of a matrix, zero without rows. -/
def firstW {E : Type} (R : Array (Array E)) : Nat := (R.getD 0 #[]).size

/-- The values CertiFRI claims for a matrix, point by point. -/
abbrev mVals (m : MatrixOpening GoldilocksExt3) : List GoldilocksExt3 :=
  m.points.toList.flatMap (·.values.toList)

/-- The log-heights of the openings of matrices, one per (matrix, point). -/
def hts (lb : Nat) (ms : List (MatrixOpening GoldilocksExt3)) : List Nat :=
  ms.flatMap fun m => List.replicate m.points.size (m.logDegree + lb)

theorem firstW_of_toList {E : Type} {R : Array (Array E)} {r0 : Array E} {rs : List (Array E)}
    (h : R.toList = r0 :: rs) : firstW R = r0.size := by
  unfold firstW
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  rfl

theorem firstW_of_toList_nil {E : Type} {R : Array (Array E)} (h : R.toList = []) :
    firstW R = 0 := by
  unfold firstW
  rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, h]
  rfl

theorem zip_flatMap_snd {α β γ : Type} (f : β → List γ) :
    ∀ (l1 : List α) (l2 : List β), l2.length ≤ l1.length →
      (l1.zip l2).flatMap (fun p => f p.2) = l2.flatMap f
  | _, [], _ => by simp
  | [], _ :: _, h => by simp at h
  | _ :: l1, _ :: l2, h => by
    simp only [List.zip_cons_cons, List.flatMap_cons]
    rw [zip_flatMap_snd f l1 l2 (by simp only [List.length_cons] at h; omega)]

theorem mo_vals (k : Nat) (pts : List GoldilocksExt3) (rows : Array (Array GoldilocksExt3))
    (h : rows.size ≤ pts.length) : mVals (matrixOpening k pts rows) = rowsVals rows := by
  unfold mVals matrixOpening rowsVals
  simp only [List.flatMap_map]
  exact zip_flatMap_snd (·.toList) pts rows.toList (by simpa using h)

theorem mo_width (k : Nat) (pts : List GoldilocksExt3) (rows : Array (Array GoldilocksExt3))
    (h : pts ≠ []) : claimedWidth (matrixOpening k pts rows) = firstW rows := by
  obtain ⟨p0, ps, rfl⟩ := List.exists_cons_of_ne_nil h
  cases hr : rows.toList with
  | nil =>
    rw [firstW_of_toList_nil hr]
    unfold claimedWidth matrixOpening
    simp [hr]
  | cons r0 rs =>
    rw [firstW_of_toList hr]
    unfold claimedWidth matrixOpening
    simp [hr]

theorem mo_numPoints (k : Nat) (pts : List GoldilocksExt3) (rows : Array (Array GoldilocksExt3)) :
    (matrixOpening k pts rows).points.size = min pts.length rows.size := by
  unfold matrixOpening
  simp

theorem vals_mos (pts : Nat → List GoldilocksExt3) (Q : List (Nat × Array (Array GoldilocksExt3)))
    (h : ∀ q ∈ Q, q.2.size ≤ (pts q.1).length) :
    (Q.map fun q => matrixOpening q.1 (pts q.1) q.2).flatMap mVals =
      (Q.map (·.2)).flatMap rowsVals := by
  rw [List.flatMap_map, List.flatMap_map]
  exact flatMap_congr_mem fun q hq => mo_vals _ _ _ (h q hq)

theorem widths_mos (pts : Nat → List GoldilocksExt3)
    (Q : List (Nat × Array (Array GoldilocksExt3))) (h : ∀ k, pts k ≠ []) :
    (Q.map fun q => matrixOpening q.1 (pts q.1) q.2).map claimedWidth =
      (Q.map (·.2)).map firstW := by
  simp only [List.map_map]
  exact List.map_congr_left fun q _ => mo_width _ _ _ (h q.1)

theorem hts_mos (lb n : Nat) (pts : Nat → List GoldilocksExt3)
    (Q : List (Nat × Array (Array GoldilocksExt3)))
    (h : ∀ q ∈ Q, (pts q.1).length = n ∧ q.2.size = n) :
    hts lb (Q.map fun q => matrixOpening q.1 (pts q.1) q.2) = reps lb n (Q.map (·.1)) := by
  unfold hts reps
  rw [List.flatMap_map, List.flatMap_map]
  refine flatMap_congr_mem fun q hq => ?_
  rw [mo_numPoints, (h q hq).1, (h q hq).2, Nat.min_self]
  rfl

/-! ## CertiFRI's claims -/

theorem claimValues_toList' (claims : PcsClaims) :
    (claimValues claims).toList =
      claims.toList.flatMap fun c => c.matrices.toList.flatMap mVals := by
  unfold claimValues
  rw [List.toList_toArray]

theorem maxWidth_claimShape (claims : PcsClaims) :
    maxWidth (claimShape claims) =
      (claims.toList.flatMap fun c => c.matrices.toList.map claimedWidth).foldr max 0 := by
  unfold maxWidth claimShape
  congr 1
  generalize claims.toList = l
  induction l with
  | nil => rfl
  | cons c cs ih =>
    rw [List.map_cons, List.flatten_cons, List.map_append, ih, List.flatMap_cons, List.map_map]
    rfl

theorem batchPts_heights (lb b : Nat) :
    ∀ (mi : Nat) (ms : List (MatrixOpening GoldilocksExt3)),
      (batchPts lb b mi ms).map (·.1.logHeight) = hts lb ms
  | _, [] => rfl
  | mi, m :: ms => by
    rw [batchPts, List.map_append, batchPts_heights lb b (mi + 1) ms, List.map_map]
    unfold hts
    rw [List.flatMap_cons]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp

theorem claimsPts_heights (lb : Nat) :
    ∀ (b : Nat) (cs : List (CommitmentOpening GoldilocksExt3 Digest)),
      (claimsPts lb b cs).map (·.1.logHeight) = cs.flatMap fun c => hts lb c.matrices.toList
  | _, [] => rfl
  | b, c :: cs => by
    rw [claimsPts, List.map_append, claimsPts_heights lb (b + 1) cs, batchPts_heights,
      List.flatMap_cons]

/-- **CertiFRI's largest number of openings at one height**: the largest multiplicity in the
list of the log-heights of all (matrix, point) openings. -/
theorem maxOpenings_claims (lb : Nat) (claims : PcsClaims) :
    maxOpeningsPerHeight lb (claimShape claims) =
      (((claims.toList.flatMap fun c => hts lb c.matrices.toList).map fun h =>
        (claims.toList.flatMap fun c => hts lb c.matrices.toList).count h)).foldr max 0 := by
  have hps : (pointRefs lb (claimShape claims)).map (·.logHeight) =
      claims.toList.flatMap fun c => hts lb c.matrices.toList := by
    rw [pointRefs_claimShape, List.map_map]
    exact claimsPts_heights lb 0 claims.toList
  unfold maxOpeningsPerHeight
  simp only
  rw [← hps, List.map_map]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply, List.count_eq_countP]
  rw [List.countP_map, List.countP_eq_length_filter]
  rfl

/-! ## The mirror's PCS arguments -/

theorem extGlListLen_eq : ∀ x : ExtGlList, extGlListLen x = (extGlListToList x).length
  | .nil => rfl
  | .cons _ r => by
    rw [extGlListLen, extGlListToList, List.length_cons, extGlListLen_eq r, Nat.add_comm]

theorem roundMaxWidth_rel : ∀ (r : OpenedRound) (A : List (Array (Array GoldilocksExt3)))
    (acc : Nat), LRel ExtListListRel (openedRoundToList r) A →
    roundMaxWidth r acc = max acc ((A.map firstW).foldr max 0)
  | .nil, [], acc, _ => by simp [roundMaxWidth]
  | .nil, _ :: _, _, h => absurd h id
  | .cons _ _, [], _, h => absurd h id
  | .cons mat rest, R :: A, acc, h => by
    obtain ⟨hm, hA⟩ := h
    unfold ExtListListRel at hm
    cases mat with
    | nil =>
      have hR : R.toList = [] := by
        cases hR : R.toList with
        | nil => rfl
        | cons _ _ => rw [hR] at hm; exact absurd hm id
      rw [show roundMaxWidth (.cons .nil rest) acc = roundMaxWidth rest acc from by
        simp [roundMaxWidth], roundMaxWidth_rel rest A acc hA, List.map_cons, List.foldr_cons,
        firstW_of_toList_nil hR, Nat.zero_max]
    | cons row0 rows =>
      cases hR : R.toList with
      | nil => rw [hR] at hm; exact absurd hm id
      | cons r0 rs =>
        rw [hR] at hm
        simp only [extGlListListToList] at hm
        have hlen := LRel.length_eq hm.1
        rw [show roundMaxWidth (.cons (.cons row0 rows) rest) acc =
            roundMaxWidth rest (max2Nat acc (extGlListLen row0)) from by simp [roundMaxWidth],
          roundMaxWidth_rel rest A _ hA, max2Nat_eq, extGlListLen_eq, hlen, Array.length_toList,
          List.map_cons, List.foldr_cons, firstW_of_toList hR, Nat.max_assoc]

theorem onto_round_rows (x : OpenedRound) (A : List (Array (Array GoldilocksExt3)))
    (L : List UInt8) (h : LRel ExtListListRel (openedRoundToList x) A) :
    roundOnto x (ofUInt8List L) = ofUInt8List ((A.flatMap rowsVals).flatMap extBytes ++ L) := by
  rw [onto_round x A L h]
  simp only [rowsVals, List.flatMap_assoc]

/-- The rows CertiFRI holds for the mirror's fixed round: none without one, rows related to it
with one. -/
def PrepRows (A4 : List (Array (Array GoldilocksExt3))) : PreprocessedOpt → Prop
  | .noPreprocessed => A4 = []
  | .somePreprocessed r => LRel ExtListListRel (openedRoundToList r) A4

/-- Every matrix of the mirror's fixed round has three rows. -/
def PrepThree (po : PreprocessedOpt) : Prop :=
  ∀ r, po = .somePreprocessed r → ∀ mat ∈ openedRoundToList r, (extGlListListToList mat).length = 3

/-- **The mirror's absorbed bytes** are the bytes of the values of the rows of its rounds. -/
theorem obs_eq {a : PcsArgs} {A1 A2 A3 A4 : List (Array (Array GoldilocksExt3))}
    (h1 : LRel ExtListListRel (openedRoundToList a.stage1) A1)
    (h2 : LRel ExtListListRel (openedRoundToList a.stage2) A2)
    (h3 : LRel ExtListListRel (openedRoundToList a.qOpened) A3) (h4 : PrepRows A4 a.prepOpt) :
    a.obs = ofUInt8List (((A1 ++ A2 ++ A3 ++ A4).flatMap rowsVals).flatMap extBytes) := by
  have hp : prepOnto a.prepOpt .nil = ofUInt8List ((A4.flatMap rowsVals).flatMap extBytes) := by
    cases hpo : a.prepOpt with
    | noPreprocessed =>
      rw [hpo] at h4
      change A4 = [] at h4
      subst h4
      rfl
    | somePreprocessed r =>
      rw [hpo] at h4
      have := onto_round_rows r A4 [] h4
      rw [List.append_nil] at this
      exact this
  unfold PcsArgs.obs
  rw [hp, onto_round_rows _ _ _ h3, onto_round_rows _ _ _ h2, onto_round_rows _ _ _ h1]
  simp only [List.flatMap_append, List.append_assoc]

/-- **The mirror's widest matrix** is the largest first-row width of the rows of its rounds. -/
theorem maxW_eq {a : PcsArgs} {A1 A2 A3 A4 : List (Array (Array GoldilocksExt3))}
    (h1 : LRel ExtListListRel (openedRoundToList a.stage1) A1)
    (h2 : LRel ExtListListRel (openedRoundToList a.stage2) A2)
    (h3 : LRel ExtListListRel (openedRoundToList a.qOpened) A3) (h4 : PrepRows A4 a.prepOpt) :
    a.maxW = ((A1 ++ A2 ++ A3 ++ A4).map firstW).foldr max 0 := by
  unfold PcsArgs.maxW
  simp only [List.map_append, foldr_max_append]
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at h4
    change A4 = [] at h4
    subst h4
    simp only
    rw [roundMaxWidth_rel _ _ _ h3, roundMaxWidth_rel _ _ _ h2, roundMaxWidth_rel _ _ _ h1]
    simp only [List.map_nil, List.foldr_nil, Nat.zero_max, Nat.max_zero]
  | somePreprocessed r =>
    rw [hpo] at h4
    simp only
    rw [roundMaxWidth_rel _ _ _ h4, roundMaxWidth_rel _ _ _ h3, roundMaxWidth_rel _ _ _ h2,
      roundMaxWidth_rel _ _ _ h1, Nat.zero_max]

theorem maxOpeningsAcrossHeights_eq (lb : Nat) (lds : NatList) (po : PreprocessedOpt)
    (pis : OptIdxList) (pin : Nat) :
    ∀ (hs : NatList) (acc : Nat), maxOpeningsAcrossHeights hs lb lds po pis pin acc =
      max acc (((natListToList hs).map fun h => openingsAtHeight h lb lds po pis pin).foldr max 0)
  | .nil, acc => by simp [maxOpeningsAcrossHeights, natListToList]
  | .cons h rest, acc => by
    simp only [maxOpeningsAcrossHeights, natListToList, List.map_cons, List.foldr_cons,
      maxOpeningsAcrossHeights_eq lb lds po pis pin rest, max2Nat_eq, Nat.max_assoc]

/-- The openings the mirror counts for a circuit with a fixed trace under pinning, if there is a
fixed round. -/
def fixW : PreprocessedOpt → Nat
  | .noPreprocessed => 0
  | .somePreprocessed _ => 3

/-- **The mirror's openings at a height under pinning**: six per active circuit at that height,
and three more per such circuit with a fixed trace when there is a fixed round. -/
theorem openingsAtHeight_eq (h lb : Nat) (po : PreprocessedOpt) :
    ∀ (lds : NatList) (pis : OptIdxList),
      (optIdxListToList pis).length = (natListToList lds).length →
      openingsAtHeight h lb lds po pis 1 =
        6 * cnt lb (natListToList lds) h + fixW po * cnt lb (natListToList (prepLds lds pis)) h
  | .nil, .nil, _ => by simp [openingsAtHeight, natListToList, prepLds, cnt]
  | .nil, .cons _ _, hl => by simp [optIdxListToList, natListToList] at hl
  | .cons _ _, .nil, hl => by simp [optIdxListToList, natListToList] at hl
  | .cons ld lds, .cons pi pis, hl => by
    have ih := openingsAtHeight_eq h lb po lds pis
      (by simpa [optIdxListToList, natListToList] using hl)
    simp only [openingsAtHeight]
    rw [ih]
    cases pi <;> cases po <;>
      simp only [prepLds, natListToList, cnt, List.countP_cons, fixW] <;>
      split <;> simp only [Nat.mul_add, Nat.mul_one, Nat.add_zero] <;> omega

theorem mem_insertHeightDesc_of : ∀ (acc : NatList) (lh x : Nat),
    (x ∈ natListToList acc ∨ x = lh) → x ∈ natListToList (insertHeightDesc acc lh)
  | .nil, lh, x, h => by
    rcases h with h | rfl
    · simp [natListToList] at h
    · simp [insertHeightDesc, natListToList]
  | .cons h0 rest, lh, x, hx => by
    simp only [insertHeightDesc]
    split
    · rename_i heq
      rcases hx with hx | rfl
      · exact hx
      · simp only [natListToList, List.mem_cons]
        exact Or.inl (beq_iff_eq.mp heq).symm
    · split
      · simp only [natListToList, List.mem_cons] at hx ⊢
        rcases hx with hx | rfl
        · exact Or.inr hx
        · exact Or.inl rfl
      · simp only [natListToList, List.mem_cons] at hx ⊢
        rcases hx with (rfl | hx) | rfl
        · exact Or.inl rfl
        · exact Or.inr (mem_insertHeightDesc_of rest lh x (Or.inl hx))
        · exact Or.inr (mem_insertHeightDesc_of rest _ _ (Or.inr rfl))

theorem mem_collectHeightsDesc_of : ∀ (lds acc : NatList) (lb x : Nat),
    (x ∈ natListToList acc ∨ ∃ ld ∈ natListToList lds, x = ld + lb) →
      x ∈ natListToList (collectHeightsDesc lds lb acc)
  | .nil, acc, lb, x, h => by
    rcases h with h | ⟨ld, hld, _⟩
    · exact h
    · simp [natListToList] at hld
  | .cons ld rest, acc, lb, x, h => by
    simp only [collectHeightsDesc]
    apply mem_collectHeightsDesc_of rest _ lb x
    rcases h with h | ⟨ld', hld', rfl⟩
    · exact Or.inl (mem_insertHeightDesc_of acc _ x (Or.inl h))
    · simp only [natListToList, List.mem_cons] at hld'
      rcases hld' with rfl | hld'
      · exact Or.inl (mem_insertHeightDesc_of acc _ _ (Or.inr rfl))
      · exact Or.inr ⟨ld', hld', rfl⟩

theorem mem_hs (lds : NatList) (lb x : Nat) :
    x ∈ natListToList (collectHeightsDesc lds lb .nil) ↔ ∃ ld ∈ natListToList lds, x = ld + lb := by
  constructor
  · intro hx
    rcases mem_collectHeightsDesc_inv lds .nil lb x hx with h | h
    · simp [natListToList] at h
    · exact h
  · intro hx
    exact mem_collectHeightsDesc_of lds .nil lb x (Or.inr hx)

/-- **The mirror's largest number of openings at one height** is the largest multiplicity of a
list of heights whose multiplicities are the mirror's counts and whose members are the active
circuits' log-heights. -/
theorem maxOpen_eq {a : PcsArgs} (hpin : a.pinning = 1)
    (hPI : (optIdxListToList a.prepIndices).length = (natListToList a.logDegrees).length)
    (HC : List Nat)
    (hcount : ∀ h, HC.count h = 6 * cnt a.logBlowup (natListToList a.logDegrees) h +
      fixW a.prepOpt * cnt a.logBlowup (natListToList (prepLds a.logDegrees a.prepIndices)) h)
    (hmem : ∀ x, x ∈ HC ↔ ∃ ld ∈ natListToList a.logDegrees, x = ld + a.logBlowup) :
    a.maxOpen = (HC.map fun h => HC.count h).foldr max 0 := by
  unfold PcsArgs.maxOpen
  rw [hpin, maxOpeningsAcrossHeights_eq, Nat.zero_max]
  apply foldr_max_congr
  · intro x hx
    refine ⟨x, (hmem x).mpr ((mem_hs _ _ _).mp hx), ?_⟩
    rw [openingsAtHeight_eq _ _ _ _ _ hPI, hcount]
  · intro y hy
    refine ⟨y, (mem_hs _ _ _).mpr ((hmem y).mp hy), ?_⟩
    rw [openingsAtHeight_eq _ _ _ _ _ hPI, hcount]

/-- Every matrix of the round `appendPinRows` builds has three rows. -/
theorem appendPinRows_three : ∀ (round : OpenedRound) (pins : ExtGlListList),
    (appendPinRows round pins).ok = 1 →
    ∀ mat ∈ openedRoundToList (appendPinRows round pins).round,
      (extGlListListToList mat).length = 3
  | .nil, .nil, _ => by simp [appendPinRows, openedRoundToList]
  | .nil, .cons _ _, h => by simp [appendPinRows] at h
  | .cons mat rest, .nil, h => by simp [appendPinRows] at h
  | .cons .nil rest, .cons _ _, h => by simp [appendPinRows] at h
  | .cons (.cons _ .nil) rest, .cons _ _, h => by simp [appendPinRows] at h
  | .cons (.cons _ (.cons _ (.cons _ _))) rest, .cons _ _, h => by simp [appendPinRows] at h
  | .cons (.cons r0 (.cons r1 .nil)) rest, .cons pin pinsRest, h => by
    simp only [appendPinRows] at h ⊢
    intro mat hmat
    simp only [openedRoundToList, List.mem_cons] at hmat
    rcases hmat with rfl | hmat
    · rfl
    · exact appendPinRows_three rest pinsRest h mat hmat

theorem lrel_rows_size {r : OpenedRound} {A : List (Array (Array GoldilocksExt3))}
    (h : LRel ExtListListRel (openedRoundToList r) A) {n : Nat}
    (hn : ∀ mat ∈ openedRoundToList r, (extGlListListToList mat).length = n) :
    ∀ R ∈ A, R.size = n := by
  intro R hR
  obtain ⟨mat, hmat, hrel⟩ := lrel_exists_of_mem_right h R hR
  rw [← Array.length_toList, ← LRel.length_eq hrel, hn mat hmat]

/-! ## CertiFRI's pinned claims -/

/-- The row counts and the main widths `shapeOk` fixes. -/
theorem shapeOk_rows {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (h : Stark.shapeOkWith qlog sys P = true) :
    activeIndices P.active ≠ [] ∧ P.active.size = sys.circuits.size ∧
      P.logDegrees.size = (activeIndices P.active).length ∧
      P.stage2Opened.size = (activeIndices P.active).length ∧
      P.quotientOpened.size = (activeIndices P.active).length ∧
      ∀ x ∈ (activeIndices P.active).zipIdx,
        (P.stage1Opened.getD x.2 #[]).size = 2 ∧
        (P.stage1Opened.getD x.2 #[]).all
          (·.size == (sys.circuits.getD x.1 default).mainWidth) = true ∧
        (P.stage2Opened.getD x.2 #[]).size = 2 ∧ (P.quotientOpened.getD x.2 #[]).size = 1 := by
  unfold Stark.shapeOkWith at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, h3⟩, h4⟩, -⟩, -⟩, -⟩, h8⟩, h9⟩, -⟩, -⟩, h12⟩ := h
  refine ⟨?_, h2, h4, h8, h9, fun x hx => ?_⟩
  · intro h0
    rw [h0] at h3
    simp at h3
  · have hx' := List.all_eq_true.mp h12 x hx
    obtain ⟨ci, pos⟩ := x
    simp only [rowsOk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx'
    obtain ⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, ⟨hs1, hw1⟩⟩, ⟨hs2, -⟩⟩, -⟩, ⟨hq, -⟩⟩ := hx'
    exact ⟨hs1, hw1, hs2, hq⟩

/-- The main rows of the active circuits under pinning. -/
abbrev mainRows (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pins : Array (Array GoldilocksExt3)) : List (Array (Array GoldilocksExt3)) :=
  (activeIndices P.active).zipIdx.map fun x => stage1Rows sys P pins x.1 x.2

theorem mainRows_ne {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hmw : Stark.Admissible.mainWidthOk sys = true)
    (pins : Array (Array GoldilocksExt3)) : (mainRows sys P pins).flatMap rowsVals ≠ [] := by
  obtain ⟨hne, hasz, -, -, -, hrows⟩ := shapeOk_rows hsh
  obtain ⟨ci, rest, hact⟩ := List.exists_cons_of_ne_nil hne
  have hx : (ci, 0) ∈ (activeIndices P.active).zipIdx := by
    rw [hact]
    simp [List.zipIdx_cons]
  obtain ⟨hs1, hw1, -, -⟩ := hrows (ci, 0) hx
  have hci : ci < sys.circuits.size := by
    have : ci ∈ activeIndices P.active := by rw [hact]; exact List.mem_cons_self
    unfold activeIndices at this
    rw [← hasz]
    exact List.mem_range.mp (List.mem_filter.mp this).1
  have hpos : 0 < (sys.circuits.getD ci default).mainWidth := by
    unfold Stark.Admissible.mainWidthOk at hmw
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hci, Option.getD_some]
    exact of_decide_eq_true (Array.all_eq_true.mp hmw ci hci)
  dsimp only at hs1 hw1
  have h0 : 0 < (P.stage1Opened.getD 0 #[]).size := by omega
  have hw0 := Array.all_eq_true.mp hw1 0 h0
  simp only [beq_iff_eq] at hw0
  intro hnil
  unfold mainRows at hnil
  rw [hact] at hnil
  simp only [List.zipIdx_cons, List.map_cons, List.flatMap_cons, List.append_eq_nil_iff] at hnil
  have h1 := hnil.1
  unfold rowsVals stage1Rows at h1
  rw [Array.toList_push, List.flatMap_append, List.append_eq_nil_iff,
    List.flatMap_eq_nil_iff] at h1
  have hz := h1.1 _ (Array.getElem_mem_toList h0)
  have : (P.stage1Opened.getD 0 #[])[0].size = 0 := by
    rw [← Array.length_toList, hz]
    rfl
  omega

/-- **The first three batches of the pinned claims.** Their values are the values of the main,
lookup and quotient rows, their claimed widths the first-row widths of these rows, and their
openings three, two and one per active circuit at its log-height. -/
theorem first3 {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (lb : Nat) :
    let cs := (openingClaimsPinned sys P ζ z0 pins).toList
    let A := mainRows sys P pins ++ P.stage2Opened.toList ++ P.quotientOpened.toList
    (cs.flatMap fun c => c.matrices.toList.flatMap mVals) =
        A.flatMap rowsVals ++ (cs.drop 3).flatMap (fun c => c.matrices.toList.flatMap mVals) ∧
      (cs.flatMap fun c => c.matrices.toList.map claimedWidth) =
        A.map firstW ++ (cs.drop 3).flatMap (fun c => c.matrices.toList.map claimedWidth) ∧
      (cs.flatMap fun c => hts lb c.matrices.toList) =
        reps lb 3 P.logDegrees.toList ++ reps lb 2 P.logDegrees.toList ++
          reps lb 1 P.logDegrees.toList ++
            (cs.drop 3).flatMap (fun c => hts lb c.matrices.toList) := by
  intro cs A
  obtain ⟨-, -, hlds, hs2, hq, hrows⟩ := shapeOk_rows hsh
  have hcl : cs = _ := toList_openingClaimsPinned sys P ζ z0 pins
  let Q1 := (activeIndices P.active).zipIdx.map fun x =>
    (P.logDegrees.getD x.2 0, stage1Rows sys P pins x.1 x.2)
  let Q2 := (activeIndices P.active).zipIdx.map fun x =>
    (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])
  let Q3 := (activeIndices P.active).zipIdx.map fun x =>
    (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])
  let p3 : Nat → List GoldilocksExt3 := fun k => [ζ, nextPoint (F := Goldilocks) k ζ, z0]
  let p2 : Nat → List GoldilocksExt3 := fun k => [ζ, nextPoint (F := Goldilocks) k ζ]
  let p1 : Nat → List GoldilocksExt3 := fun _ => [ζ]
  have hn1 : ∀ q ∈ Q1, (p3 q.1).length = 3 ∧ q.2.size = 3 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    refine ⟨rfl, ?_⟩
    show ((P.stage1Opened.getD x.2 #[]).push _).size = 3
    rw [Array.size_push, (hrows x hx).1]
  have hn2 : ∀ q ∈ Q2, (p2 q.1).length = 2 ∧ q.2.size = 2 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, (hrows x hx).2.2.1⟩
  have hn3 : ∀ q ∈ Q3, (p1 q.1).length = 1 ∧ q.2.size = 1 := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hq
    exact ⟨rfl, (hrows x hx).2.2.2⟩
  have e1 : Q1.map (·.2) = mainRows sys P pins := by
    simp only [Q1, mainRows, List.map_map]
    rfl
  have e2 : Q2.map (·.2) = P.stage2Opened.toList := by
    simp only [Q2, List.map_map]
    exact zipIdx_map_getD _ _ _ hs2.symm
  have e3 : Q3.map (·.2) = P.quotientOpened.toList := by
    simp only [Q3, List.map_map]
    exact zipIdx_map_getD _ _ _ hq.symm
  have l1 : Q1.map (·.1) = P.logDegrees.toList := by
    simp only [Q1, List.map_map]
    exact zipIdx_map_getD _ _ _ hlds.symm
  have l2 : Q2.map (·.1) = P.logDegrees.toList := by
    simp only [Q2, List.map_map]
    exact zipIdx_map_getD _ _ _ hlds.symm
  have l3 : Q3.map (·.1) = P.logDegrees.toList := by
    simp only [Q3, List.map_map]
    exact zipIdx_map_getD _ _ _ hlds.symm
  have hm1 : cs.flatMap (fun c => c.matrices.toList.flatMap mVals) =
      (Q1.map fun q => matrixOpening q.1 (p3 q.1) q.2).flatMap mVals ++
        (Q2.map fun q => matrixOpening q.1 (p2 q.1) q.2).flatMap mVals ++
        (Q3.map fun q => matrixOpening q.1 (p1 q.1) q.2).flatMap mVals ++
        (cs.drop 3).flatMap (fun c => c.matrices.toList.flatMap mVals) := by
    conv_lhs => rw [hcl]
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.append_assoc]
    rfl
  have hm2 : cs.flatMap (fun c => c.matrices.toList.map claimedWidth) =
      (Q1.map fun q => matrixOpening q.1 (p3 q.1) q.2).map claimedWidth ++
        (Q2.map fun q => matrixOpening q.1 (p2 q.1) q.2).map claimedWidth ++
        (Q3.map fun q => matrixOpening q.1 (p1 q.1) q.2).map claimedWidth ++
        (cs.drop 3).flatMap (fun c => c.matrices.toList.map claimedWidth) := by
    conv_lhs => rw [hcl]
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.append_assoc]
    rfl
  have hm3 : cs.flatMap (fun c => hts lb c.matrices.toList) =
      hts lb (Q1.map fun q => matrixOpening q.1 (p3 q.1) q.2) ++
        hts lb (Q2.map fun q => matrixOpening q.1 (p2 q.1) q.2) ++
        hts lb (Q3.map fun q => matrixOpening q.1 (p1 q.1) q.2) ++
        (cs.drop 3).flatMap (fun c => hts lb c.matrices.toList) := by
    conv_lhs => rw [hcl]
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.append_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hm1, vals_mos p3 Q1 (fun q hq => Nat.le_of_eq ((hn1 q hq).2.trans (hn1 q hq).1.symm)),
      vals_mos p2 Q2 (fun q hq => Nat.le_of_eq ((hn2 q hq).2.trans (hn2 q hq).1.symm)),
      vals_mos p1 Q3 (fun q hq => Nat.le_of_eq ((hn3 q hq).2.trans (hn3 q hq).1.symm)),
      e1, e2, e3]
    simp only [A, List.flatMap_append, List.append_assoc]
  · rw [hm2, widths_mos p3 Q1 (fun _ => List.cons_ne_nil _ _),
      widths_mos p2 Q2 (fun _ => List.cons_ne_nil _ _),
      widths_mos p1 Q3 (fun _ => List.cons_ne_nil _ _), e1, e2, e3]
    simp only [A, List.map_append, List.append_assoc]
  · rw [hm3, hts_mos lb 3 p3 Q1 hn1, hts_mos lb 2 p2 Q2 hn2, hts_mos lb 1 p1 Q3 hn3, l1, l2, l3]

/-- **The fixed batch of the pinned claims**, from `FixedClaimsRel` and the mirror's fixed
matrices of three rows. -/
theorem fixed_parts {lds : NatList} {pis : OptIdxList} {ζ z0 : GoldilocksExt3}
    {cP : List (CommitmentOpening GoldilocksExt3 Digest)} {po : PreprocessedOpt}
    (hFix : FixedClaimsRel lds pis ζ z0 cP po) (h3 : PrepThree po) (lb : Nat) :
    ∃ A4, PrepRows A4 po ∧
      cP.flatMap (fun c => c.matrices.toList.flatMap mVals) = A4.flatMap rowsVals ∧
      cP.flatMap (fun c => c.matrices.toList.map claimedWidth) = A4.map firstW ∧
      cP.flatMap (fun c => hts lb c.matrices.toList) =
        reps lb (fixW po) (natListToList (prepLds lds pis)) := by
  cases po with
  | noPreprocessed =>
    change cP = [] at hFix
    subst hFix
    refine ⟨[], rfl, rfl, rfl, ?_⟩
    simp [reps, fixW]
  | somePreprocessed r =>
    obtain ⟨c4, fl, rfl, hm4, hld4, hr4⟩ := hFix
    have hsz := lrel_rows_size hr4 (h3 r rfl)
    let p3 : Nat → List GoldilocksExt3 := fun k => [ζ, nextPoint (F := Goldilocks) k ζ, z0]
    have hn : ∀ q ∈ fl, (p3 q.1).length = 3 ∧ q.2.size = 3 :=
      fun q hq => ⟨rfl, hsz q.2 (List.mem_map_of_mem hq)⟩
    refine ⟨fl.map (fun q : Nat × Array (Array GoldilocksExt3) => q.2), hr4, ?_, ?_, ?_⟩
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm4]
      exact vals_mos p3 fl (fun q hq => Nat.le_of_eq ((hn q hq).2.trans (hn q hq).1.symm))
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm4]
      exact widths_mos p3 fl (fun _ => List.cons_ne_nil _ _)
    · rw [List.flatMap_cons, List.flatMap_nil, List.append_nil, hm4, hld4]
      exact hts_mos lb 3 p3 fl hn

end PcsLayout

open PcsLayout

/-! ## `pcsLayoutOk` -/

/-- **`pcsLayoutOk` from the relations of the mirror's rounds to CertiFRI's pinned claims.** For
PCS arguments under pinning, a proof passing CertiFRI's `shapeOk` under a system whose circuits
all have a main column, the mirror's log-degrees CertiFRI's with one fixed flag per circuit, the
mirror's main round related to the pinned main rows (`Stage1ClaimsRel`), its lookup and
quotient rounds to the proof's, its fixed round to the fixed batch (`FixedClaimsRel`) with three
rows per matrix, `pcsLayoutOk` holds at the pinned claims, at any `ζ` and `z₀`. -/
theorem pcsLayoutOk_of_rels {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)}
    (hpin : a.pinning = 1) (hlb : params.logBlowup = a.logBlowup)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hmw : Stark.Admissible.mainWidthOk sys = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hPI : (optIdxListToList a.prepIndices).length = (natListToList a.logDegrees).length)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt)
    (hP3 : PrepThree a.prepOpt) :
    pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true := by
  have hS1' : LRel ExtListListRel (openedRoundToList a.stage1) (mainRows sys P pins) := hS1
  obtain ⟨A4, h4, hv4, hw4, hh4⟩ := fixed_parts hFix hP3 a.logBlowup
  obtain ⟨hv, hw, hh⟩ := first3 (ζ := ζ) (z0 := z0) (pins := pins) hsh a.logBlowup
  have hvals : (claimValues (openingClaimsPinned sys P ζ z0 pins)).toList =
      (mainRows sys P pins ++ P.stage2Opened.toList ++ P.quotientOpened.toList ++ A4).flatMap
        rowsVals := by
    rw [claimValues_toList', hv, hv4]
    simp only [List.flatMap_append, List.append_assoc]
  unfold pcsLayoutOk
  simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, beq_iff_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · rw [obs_eq hS1' hS2 hQ h4, obs3ListBytes_ext, hvals]
  · intro h0
    have : (claimValues (openingClaimsPinned sys P ζ z0 pins)).toList = [] :=
      List.eq_nil_of_length_eq_zero (by rw [Array.length_toList]; exact h0)
    simp only [hvals, List.flatMap_append, List.append_assoc, List.append_eq_nil_iff] at this
    exact mainRows_ne hsh hmw pins this.1
  · rw [maxW_eq hS1' hS2 hQ h4, maxWidth_claimShape, hw, hw4]
    simp only [List.map_append, List.append_assoc]
  · rw [maxOpenings_claims, hlb, hh, hh4]
    apply maxOpen_eq hpin hPI
    · intro h
      simp only [List.count_append, count_reps, ← hLD]
      omega
    · intro x
      simp only [List.mem_append, mem_reps, ← hLD]
      constructor
      · rintro (((⟨-, h⟩ | ⟨-, h⟩) | ⟨-, h⟩) | ⟨-, ld, hld, rfl⟩)
        · exact h
        · exact h
        · exact h
        · exact ⟨ld, mem_prepLds hld, rfl⟩
      · intro h
        exact Or.inl (Or.inl (Or.inl ⟨by decide, h⟩))

/-! ## One shard the mirror accepts -/

/-- The mirror's fixed round of a shard under pinning has three rows per matrix. -/
theorem prepThree_of_pinned {z0 : ExtGl} {lds : NatList} {lb : Nat} {acirc : SysCircuitList}
    {aprep : OptIdxList} {pins : ExtGlListList} {stage1 : OpenedRound} {prepOpt : PreprocessedOpt}
    (h : (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).ok = 1) :
    PrepThree (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).prepOpt := by
  obtain ⟨-, hnone, hsome⟩ := pinnedOpenings_parts h
  intro r hr
  cases hpo : prepOpt with
  | noPreprocessed =>
    rw [hnone hpo] at hr
    cases hr
  | somePreprocessed r0 =>
    obtain ⟨hap, hpe⟩ := hsome r0 hpo
    rw [hpe] at hr
    cases hr
    exact appendPinRows_three _ _ hap

/-- **`pcsLayoutOk` of one shard from the mirror.** For a shard the mirror's
`verifyShardWithFloor` accepts under pinning, from the input `input`, at the point `z0m` and with
the claimed values `pinsM`, against a CertiFRI shard proof related to it (`ShardRel`) passing
`shapeOk`: under a ranked key related to CertiFRI's whose circuits all have a main column,
`pinsM` related to CertiFRI's `pins` passing `shardPinsOk`, and every circuit with a fixed trace
active, `pcsLayoutOk` holds at the mirror's PCS arguments and CertiFRI's pinned claims, at any
`ζ` and `z₀`. -/
theorem pcsLayoutOk_of_shard {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) (hp1 : m.params.pinning = 1)
    (hmw : Stark.Admissible.mainWidthOk sys = true)
    {header : StarkWire.ShardHeader} {shard : Nat} {p : StarkWire.ShardProof} {input : ByteList}
    {lch fch z0m : ExtGl} {pinsM : ExtGlListList}
    (hok : (verifyShardWithFloor 1 m header shard p input lch fch z0m pinsM).ok = 1)
    {P : Wire.ShardProof} (hP : ShardRel p P)
    {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hshape : Stark.shapeOkWith qlog sys P = true)
    (hpins : Stark.shardPinsOk sys P.active pins = true)
    (hfa : FixedActive sys P.active) (ζ z0 : GoldilocksExt3) :
    pcsLayoutOk (shardPcsArgs m p input shard z0m pinsM) sys.fri
      (openingClaimsPinned sys P ζ z0 pins) = true := by
  have hsa := verifyShard_core_sound (show (verifyShard m header shard p input lch fch z0m pinsM).ok = 1
    from hok)
  have hfri := toPinnedSystem_fri hs
  have hlb : sys.fri.logBlowup = m.params.logBlowup := by rw [hfri, hrel.1.1]; rfl
  obtain ⟨hsc, hsp, -⟩ := verifyShard_select hok
  have hpo : (pinnedOpenings 1 z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1 := by
    have h := hsa.pinned_openings_ok
    rwa [hp1] at h
  have hS1 := stage1ClaimsRel_of_pinnedWith hrel hchk hs hP hshape hsc hsp hpr hpins hpo
  have hFix := fixedClaimsRel_of_pinnedWith hrel hchk hs hrank hP hshape hfa hsc hsp
    hsa.prep_presence_match hpr hpins hpo ζ z0
  have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
  have hPI : (optIdxListToList (selectActivePrep m.prepIndices p.active).prepIndices).length =
      (natListToList p.logDegrees).length := by
    have hf := congrArg List.length (flags_select _ _ _ hP.1 hsp)
    rw [List.length_map, List.length_map, ← activeIndices_eq_activeList] at hf
    obtain ⟨-, hlds, -, -⟩ := shapeOk_facts hshape
    rw [hf, hLD]
    exact hlds.symm.trans Array.length_toList.symm
  refine pcsLayoutOk_of_rels (a := shardPcsArgs m p input shard z0m pinsM) (params := sys.fri)
    (ζ := ζ) (z0 := z0) (pins := pins) hp1 hlb hshape hmw hLD hPI ?_ hP.2.2.2.2.2.2.2.2.2.2
    hP.2.2.2.2.2.2.2.1 ?_ ?_
  · show Stage1ClaimsRel (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins
    rw [hp1]
    exact hS1
  · show FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0 _
      (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact hFix
  · show PrepThree (pinnedOpenings m.params.pinning z0m p.logDegrees m.params.logBlowup
        (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt
    rw [hp1]
    exact prepThree_of_pinned hpo

/-! ## Every shard of an accepted root run -/

/-- **`pcsLayoutOk` of every shard of an accepted batch.** If the mirror's root verifier accepts
the bytes `kb`, `cb`, `pb`, CertiFRI decodes `kb` to a key `k` passing `Pinned.keyOk` and `pb`
to the pinned batch `a`, and shard `i`'s proof passes `shapeOk`, then `pcsLayoutOk` holds at the
mirror's PCS arguments of the shard and CertiFRI's pinned claims of the shard at any `ζ` and
`z₀`. -/
theorem pcsLayoutOk_of_root
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true)
    (ζ z0 : GoldilocksExt3) :
    pcsLayoutOk (mirrorShardArgs (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri
      (openingClaimsPinned S P ζ z0 (a.pinned.getD i #[])) = true := by
  obtain ⟨hpin, -, S₀, hS₀, -, -, -, -, hmw⟩ := Ix.Cert.MultiStark.Pinned.keyOk_checks hkey
  obtain rfl : S = S₀ := Option.some.inj (hS.symm.trans hS₀)
  obtain ⟨hrel, -, hpb, -⟩ := verifyRootBytesWithFloor_decoders hacc hk
  have hp1 : (readSystem (ofBytes kb.data.toList)).val.params.pinning = 1 := by
    rw [hrel.1.2.2.2.2.2.2.2, hpin]; rfl
  have hcan := verifyRootBytesWithFloor_canonical hacc
  rw [hp1] at hcan
  obtain ⟨a', ha', hrelB⟩ := hpb hpin hcan
  rw [ha] at ha'
  cases ha'
  obtain ⟨hsys1, -, hvb, -⟩ := verifyRootBytesWithFloor_assertClaims hacc
  rw [hp1] at hvb
  obtain ⟨-, -, hplen, -, -, hshs⟩ := verifyBatchWithFloor_parts hvb
  have hne0 := ne_of_eq_of_ne hshs (by decide : (1 : Nat) ≠ 0)
  obtain ⟨hpins, hfa⟩ := pins_fixedActive_of_root hacc hk hkey ha hS i p P hp hP'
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
  have hrank : OptIdxRanked 0 (readSystem (ofBytes kb.data.toList)).val.prepIndices :=
    (readSystem_sound _ hsys1).2.2.2.2.2.1.prepIndices_ranked
  exact pcsLayoutOk_of_shard hrel (decodeKey_check hk) hS hrank hp1 hmw hok hPrel
    (pins_rel hrelB.2 i) hsh hpins hfa ζ z0

/-- **The runnable check `pcsLayoutOk` of `MirrorPcsShard.layout`, derived.** At the arguments
`MirrorRunnableFull` names for shard `i`, `pcsLayoutOk` follows from the mirror's root
acceptance, the key checks and CertiFRI's `shapeOk` of the shard's proof. -/
theorem pcsLayoutOk_shardClaims
    {r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7 : Nat} {kb cb pb : ByteArray} {k : Key}
    (hacc : verifyRootBytesWithFloor 1 r0 r1 r2 r3 r4 r5 r6 r7 s0 s1 s2 s3 s4 s5 s6 s7
      (ofBytes kb.data.toList) (ofBytes cb.data.toList) (ofBytes pb.data.toList) = 1)
    (hk : decodeKey kb = some k) (hkey : Ix.Cert.MultiStark.Pinned.keyOk k = true)
    {a : PinnedBatch} {S : System Goldilocks Digest} (ha : decodeBatchPinned pb = some a)
    (hS : k.toPinnedSystem = some S) {i : Nat} {p : StarkWire.ShardProof} {P : Wire.ShardProof}
    (hp : (shardProofListToList (readBatchProof 1 (ofBytes pb.data.toList)).val.proofs)[i]? =
      some p)
    (hP' : a.batch.proofs[i]? = some P) {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog S P = true) :
    pcsLayoutOk (mirrorShardArgs (readSystem (ofBytes kb.data.toList)).val
        (readBatchProof 1 (ofBytes pb.data.toList)).val i p) S.fri (shardClaims k S a i P) = true :=
  pcsLayoutOk_of_root hacc hk hkey ha hS hp hP' hsh _ _

end WireBridge
