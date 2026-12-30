import IxCCAiur.Compression.WireBridge.ReducedOpenings
import IxCCAiur.Compression.WireBridge.PcsQueryLoop

/-! # The mirror's buckets after one query's batch openings (`WireBridge.BucketSemantics`)

`queryBuckets` walks the four input batches of one query, matrix by matrix and point by point,
and adds each opening into the bucket of its matrix's log-height: the opening takes the next
unused opening weight of that bucket, and its column sum (`colAccModel`), times that weight, is
added to the bucket's accumulator of the opening's point slot (`0` for `ζ`, `1` for `ζ·g`, `2`
for `z₀`).

The openings of a query, in the mirror's order, form the list `queryItems` of
`(log-height, slot, column sum)`; `matItems` lists those of one matrix, one per opened point in
order. `BucketsOk` states the content of a bucket list after a prefix `items` of that list: every
bucket of height `h`, if `L` lists the openings of `items` at `h`, has `|L|` weights consumed and
carries `slotSum W s L 0` in slot `s` (`W n` the `n`-th opening weight); the heights are distinct
and every opening is at the height of a bucket.

`queryBuckets_spec`: when the batch openings accept, starting from `initBuckets` (one bucket per
height, every weight unused, zero accumulators) the buckets satisfy `BucketsOk` for the whole of
`queryItems`, at the same heights.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Openings and buckets as lists -/

/-- One opening of a query: the log-height of its matrix, the slot of its point and its column
sum. -/
abbrev OpenItem := Nat × Nat × Fp3Model

/-- The openings at log-height `h`, as (slot, column sum), in order. -/
def itemsAt (h : Nat) (items : List OpenItem) : List (Nat × Fp3Model) :=
  (items.filter fun i => i.1 == h).map Prod.snd

theorem itemsAt_append (h : Nat) (xs ys : List OpenItem) :
    itemsAt h (xs ++ ys) = itemsAt h xs ++ itemsAt h ys := by
  simp [itemsAt, List.filter_append]

theorem itemsAt_of_ne {h : Nat} {ys : List OpenItem} (hy : ∀ i ∈ ys, i.1 ≠ h) :
    itemsAt h ys = [] := by
  unfold itemsAt
  rw [List.filter_eq_nil_iff.mpr (fun i hi => by simpa using hy i hi), List.map_nil]

def bucketsToList : BucketList → List Bucket
  | .nil => []
  | .cons b rest => b :: bucketsToList rest

/-- The heights of a bucket list. -/
def bucketHeights (bs : BucketList) : List Nat := (bucketsToList bs).map Bucket.height

/-- The openings of one matrix of log-height `h` with opened row `px`, one per point. -/
def matItems (cw : List Fp3Model) (h : Nat) (px : U64List) (pts : List ExtGlList) :
    List OpenItem :=
  (pts.zipIdx).map fun (pz, s) =>
    (h, s, colAccModel cw ((extGlListToList pz).map toF3) (laneModel px))

/-- The openings of one round, matrix by matrix. -/
def roundItems (cw : List Fp3Model) (lb : Nat) : NatList → U64ListList → OpenedRound →
    List OpenItem
  | .cons ld ldRest, .cons px brRest, .cons mat opRest =>
    matItems cw (ld + lb) px (extGlListListToList mat) ++ roundItems cw lb ldRest brRest opRest
  | _, _, _ => []

/-- The openings of the fixed round: one matrix per position with a fixed index. -/
def prepItems (cw : List Fp3Model) (lb : Nat) : NatList → OptIdxList → U64ListList → OpenedRound →
    List OpenItem
  | .cons _ ldRest, .cons .noIdx piRest, rows, round => prepItems cw lb ldRest piRest rows round
  | .cons ld ldRest, .cons (.someIdx _) piRest, .cons px brRest, .cons mat prRest =>
    matItems cw (ld + lb) px (extGlListListToList mat) ++
      prepItems cw lb ldRest piRest brRest prRest
  | _, _, _, _ => []

/-- The openings of the fixed round, none without one. -/
def prepOptItems (cw : List Fp3Model) (lb : Nat) (lds : NatList) (pis : OptIdxList)
    (rowsP : U64ListList) : PreprocessedOpt → List OpenItem
  | .noPreprocessed => []
  | .somePreprocessed round => prepItems cw lb lds pis rowsP round

/-- The openings of one query, in the mirror's order: the main trace, the lookup trace, the
quotient and the fixed traces. -/
def queryItems (cw : List Fp3Model) (lb : Nat) (lds : NatList)
    (rowsS1 rowsS2 rowsQ rowsP : U64ListList)
    (stage1 stage2 qOpened : OpenedRound) (prepOpt : PreprocessedOpt) (pis : OptIdxList) :
    List OpenItem :=
  roundItems cw lb lds rowsS1 stage1 ++ roundItems cw lb lds rowsS2 stage2 ++
    roundItems cw lb lds rowsQ qOpened ++ prepOptItems cw lb lds pis rowsP prepOpt

/-! ## The content of the buckets -/

/-- A bucket after the openings `L` at its height: `|L|` weights consumed, slot `s` carrying
`slotSum W s L 0`. -/
def BucketOkL (Wl : List Fp3Model) (L : List (Nat × Fp3Model)) (b : Bucket) : Prop :=
  (extGlListToList b.openWs).map toF3 = Wl.drop L.length ∧
    toF3 b.ro0 = slotSum (fun n => Wl.getD n 0) 0 L 0 ∧
    toF3 b.ro1 = slotSum (fun n => Wl.getD n 0) 1 L 0 ∧
    toF3 b.ro2 = slotSum (fun n => Wl.getD n 0) 2 L 0

/-- **The buckets after the openings `items`**: each bucket has the content of the openings at
its height, the heights are distinct, and every opening is at the height of a bucket. -/
structure BucketsOk (Wl : List Fp3Model) (items : List OpenItem) (bs : BucketList) : Prop where
  each : ∀ b ∈ bucketsToList bs, BucketOkL Wl (itemsAt b.height items) b
  nodup : (bucketHeights bs).Nodup
  mem : ∀ i ∈ items, i.1 ∈ bucketHeights bs
  slot : ∀ i ∈ items, i.2.1 < 3

theorem slotSum_append {K : Type} [Field K] (W : Nat → K) (s : Nat) :
    ∀ (L L' : List (Nat × K)) (off : Nat),
      slotSum W s (L ++ L') off = slotSum W s L off + slotSum W s L' (off + L.length)
  | [], L', off => by simp [slotSum]
  | (s', v) :: rest, L', off => by
    rw [List.cons_append, slotSum, slotSum, slotSum_append W s rest L' (off + 1)]
    simp only [List.length_cons]
    rw [show off + 1 + rest.length = off + (rest.length + 1) by omega]
    ring

/-- A bucket that is not at the height of new openings keeps its content. -/
theorem bucketOk_append_ne {Wl : List Fp3Model} {items new : List OpenItem} {b : Bucket}
    (hb : BucketOkL Wl (itemsAt b.height items) b) (hne : ∀ i ∈ new, i.1 ≠ b.height) :
    BucketOkL Wl (itemsAt b.height (items ++ new)) b := by
  rw [itemsAt_append, itemsAt_of_ne hne, List.append_nil]
  exact hb

theorem matItems_one (cw : List Fp3Model) (h : Nat) (px : U64List) (pz0 : ExtGlList) :
    matItems cw h px [pz0] =
      [(h, 0, colAccModel cw ((extGlListToList pz0).map toF3) (laneModel px))] := rfl

theorem matItems_two (cw : List Fp3Model) (h : Nat) (px : U64List) (pz0 pz1 : ExtGlList) :
    matItems cw h px [pz0, pz1] =
      [(h, 0, colAccModel cw ((extGlListToList pz0).map toF3) (laneModel px)),
        (h, 1, colAccModel cw ((extGlListToList pz1).map toF3) (laneModel px))] := rfl

theorem matItems_three (cw : List Fp3Model) (h : Nat) (px : U64List) (pz0 pz1 pz2 : ExtGlList) :
    matItems cw h px [pz0, pz1, pz2] =
      [(h, 0, colAccModel cw ((extGlListToList pz0).map toF3) (laneModel px)),
        (h, 1, colAccModel cw ((extGlListToList pz1).map toF3) (laneModel px)),
        (h, 2, colAccModel cw ((extGlListToList pz2).map toF3) (laneModel px))] := rfl

theorem fst_mem_matItems {cw : List Fp3Model} {h : Nat} {px : U64List} {pts : List ExtGlList}
    {i : OpenItem} (hi : i ∈ matItems cw h px pts) : i.1 = h := by
  unfold matItems at hi
  obtain ⟨⟨pz, s⟩, -, rfl⟩ := List.mem_map.mp hi
  rfl

theorem slot_lt_matItems {cw : List Fp3Model} {h : Nat} {px : U64List} {pts : List ExtGlList}
    {i : OpenItem} (hi : i ∈ matItems cw h px pts) : i.2.1 < pts.length := by
  unfold matItems at hi
  obtain ⟨⟨pz, s⟩, hs, rfl⟩ := List.mem_map.mp hi
  have := (List.mem_zipIdx hs).2.1
  simpa using this

theorem itemsAt_matItems_self (cw : List Fp3Model) (h : Nat) (px : U64List) (pts : List ExtGlList) :
    itemsAt h (matItems cw h px pts) = (matItems cw h px pts).map Prod.snd := by
  unfold itemsAt
  rw [List.filter_eq_self.mpr (fun i hi => by simp [fst_mem_matItems hi])]

/-! ## One opening update -/

section Update

variable (Wl : List Fp3Model) (colWs : ExtGlList)

/-- The conclusion of an accepted update at height `lh` with the openings `new`. -/
def UpdateOk (items new : List OpenItem) (lh : Nat) (bs out : BucketList) : Prop :=
  bucketHeights out = bucketHeights bs ∧ lh ∈ bucketHeights bs ∧
    ∀ b ∈ bucketsToList out, BucketOkL Wl (itemsAt b.height (items ++ new)) b

/-- From the update of the bucket at the head, the update of the whole list. -/
theorem updateOk_cons_hit {items new : List OpenItem} {lh : Nat} {b b' : Bucket} {rest : BucketList}
    (hnd : (bucketHeights (.cons b rest)).Nodup) (hall : ∀ c ∈ bucketsToList (.cons b rest),
      BucketOkL Wl (itemsAt c.height items) c)
    (hbh : b.height = lh) (hb'h : b'.height = b.height) (hnew : ∀ i ∈ new, i.1 = lh)
    (hb' : BucketOkL Wl (itemsAt b.height (items ++ new)) b') :
    UpdateOk Wl items new lh (.cons b rest) (.cons b' rest) := by
  refine ⟨by simp [bucketHeights, bucketsToList, hb'h], by
    simp [bucketHeights, bucketsToList, hbh], ?_⟩
  intro c hc
  simp only [bucketsToList, List.mem_cons] at hc
  rcases hc with rfl | hc
  · rw [hb'h]; exact hb'
  · have hnd' := hnd
    simp only [bucketHeights, bucketsToList, List.map_cons, List.nodup_cons] at hnd'
    have hne : c.height ≠ lh := by
      intro he
      apply hnd'.1
      rw [hbh, ← he]
      exact List.mem_map_of_mem hc
    exact bucketOk_append_ne (hall c (by simp [bucketsToList, hc]))
      (fun i hi he => hne (he ▸ hnew i hi))

theorem updateOk_cons_miss {items new : List OpenItem} {lh : Nat} {b : Bucket}
    {rest out : BucketList}
    (hb : BucketOkL Wl (itemsAt b.height items) b) (hbh : b.height ≠ lh)
    (hnew : ∀ i ∈ new, i.1 = lh) (ih : UpdateOk Wl items new lh rest out) :
    UpdateOk Wl items new lh (.cons b rest) (.cons b out) := by
  obtain ⟨h1, h2, h3⟩ := ih
  refine ⟨by simp [bucketHeights, bucketsToList] at h1 ⊢; exact h1, by
    simp only [bucketHeights, bucketsToList, List.map_cons, List.mem_cons] at h2 ⊢; exact Or.inr h2,
    ?_⟩
  intro c hc
  simp only [bucketsToList, List.mem_cons] at hc
  rcases hc with rfl | hc
  · exact bucketOk_append_ne hb (fun i hi he => hbh (he ▸ hnew i hi))
  · exact h3 c hc

theorem nodup_tail {b : Bucket} {rest : BucketList} (h : (bucketHeights (.cons b rest)).Nodup) :
    (bucketHeights rest).Nodup := by
  simp only [bucketHeights, bucketsToList, List.map_cons, List.nodup_cons] at h
  exact h.2

theorem bucketUpdate1pt_spec (items : List OpenItem) (lh : Nat) (px : U64List) (pz0 : ExtGlList) :
    ∀ bs : BucketList, (bucketUpdate1pt bs lh px pz0 colWs).ok ≠ 0 →
      (bucketHeights bs).Nodup →
      (∀ b ∈ bucketsToList bs, BucketOkL Wl (itemsAt b.height items) b) →
      UpdateOk Wl items (matItems ((extGlListToList colWs).map toF3) lh px [pz0]) lh bs
        (bucketUpdate1pt bs lh px pz0 colWs).buckets
  | .nil, h, _, _ => absurd rfl h
  | .cons b rest, h, hnd, hall => by
    have hb := hall b (by simp [bucketsToList])
    by_cases hbh : b.height = lh
    · have hc : (b.height == lh) = true := beq_iff_eq.mpr hbh
      unfold bucketUpdate1pt at h ⊢
      simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨hw0, h0, h1, h2⟩ := hb
      cases hw : b.openWs with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w0 ow1 =>
        simp only [hw] at h ⊢
        by_cases hl : (u64ListLen px != extGlListLen pz0) = true
        · rw [ite_eq_left hl] at h; exact absurd rfl h
        rw [ite_eq_right hl]
        dsimp only
        refine updateOk_cons_hit Wl hnd hall hbh ?_ (fun i hi => fst_mem_matItems hi) ?_
        · rfl
        rw [hw] at hw0
        simp only [extGlListToList, List.map_cons] at hw0
        obtain ⟨hwk, hwr⟩ := drop_eq_cons 0 hw0.symm
        rw [hbh] at h0 h1 h2 hwk hwr ⊢
        rw [itemsAt_append, itemsAt_matItems_self, matItems_one]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil]
          exact hwr.symm
        all_goals simp only [toF3_extAdd, toF3_extMul, toF3_roFold1pt, List.map_cons, List.map_nil,
          slotSum_append, slotSum, zero_add, h0, h1, h2, hwk]
        all_goals simp
    · unfold bucketUpdate1pt at h ⊢
      simp only [beq_iff_eq, hbh, ↓reduceIte] at h ⊢
      exact updateOk_cons_miss Wl hb hbh (fun i hi => fst_mem_matItems hi)
        (bucketUpdate1pt_spec items lh px pz0 rest h (nodup_tail hnd)
          (fun c hc => hall c (by simp [bucketsToList, hc])))

theorem bucketUpdate2pt_spec (items : List OpenItem) (lh : Nat) (px : U64List)
    (pz0 pz1 : ExtGlList) :
    ∀ bs : BucketList, (bucketUpdate2pt bs lh px pz0 pz1 colWs).ok ≠ 0 →
      (bucketHeights bs).Nodup →
      (∀ b ∈ bucketsToList bs, BucketOkL Wl (itemsAt b.height items) b) →
      UpdateOk Wl items (matItems ((extGlListToList colWs).map toF3) lh px [pz0, pz1]) lh bs
        (bucketUpdate2pt bs lh px pz0 pz1 colWs).buckets
  | .nil, h, _, _ => absurd rfl h
  | .cons b rest, h, hnd, hall => by
    have hb := hall b (by simp [bucketsToList])
    by_cases hbh : b.height = lh
    · have hc : (b.height == lh) = true := beq_iff_eq.mpr hbh
      unfold bucketUpdate2pt at h ⊢
      simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨hw0, h0, h1, h2⟩ := hb
      cases hw : b.openWs with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w0 ow1 =>
      cases ow1 with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w1 ow2 =>
        simp only [hw] at h ⊢
        by_cases hl : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1)
          = true
        · rw [ite_eq_left hl] at h; exact absurd rfl h
        rw [ite_eq_right hl]
        dsimp only
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hl
        obtain ⟨e0, e1⟩ := toF3_roFold2pt px pz0 pz1 colWs hl.1.symm hl.2.symm
        refine updateOk_cons_hit Wl hnd hall hbh ?_ (fun i hi => fst_mem_matItems hi) ?_
        · rfl
        rw [hw] at hw0
        simp only [extGlListToList, List.map_cons] at hw0
        obtain ⟨hwk, hwr⟩ := drop_eq_cons 0 hw0.symm
        obtain ⟨hwk1, hwr1⟩ := drop_eq_cons 0 hwr
        rw [hbh] at h0 h1 h2 hwk hwk1 hwr1 ⊢
        rw [itemsAt_append, itemsAt_matItems_self, matItems_two]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil]
          rw [← hwr1]
        all_goals simp only [toF3_extAdd, toF3_extMul, e0, e1, List.map_cons, List.map_nil,
          slotSum_append, slotSum, zero_add, h0, h1, h2, hwk, hwk1]
        all_goals simp
    · unfold bucketUpdate2pt at h ⊢
      simp only [beq_iff_eq, hbh, ↓reduceIte] at h ⊢
      exact updateOk_cons_miss Wl hb hbh (fun i hi => fst_mem_matItems hi)
        (bucketUpdate2pt_spec items lh px pz0 pz1 rest h (nodup_tail hnd)
          (fun c hc => hall c (by simp [bucketsToList, hc])))

theorem bucketUpdate3pt_spec (items : List OpenItem) (lh : Nat) (px : U64List)
    (pz0 pz1 pz2 : ExtGlList) :
    ∀ bs : BucketList, (bucketUpdate3pt bs lh px pz0 pz1 pz2 colWs).ok ≠ 0 →
      (bucketHeights bs).Nodup →
      (∀ b ∈ bucketsToList bs, BucketOkL Wl (itemsAt b.height items) b) →
      UpdateOk Wl items (matItems ((extGlListToList colWs).map toF3) lh px [pz0, pz1, pz2]) lh bs
        (bucketUpdate3pt bs lh px pz0 pz1 pz2 colWs).buckets
  | .nil, h, _, _ => absurd rfl h
  | .cons b rest, h, hnd, hall => by
    have hb := hall b (by simp [bucketsToList])
    by_cases hbh : b.height = lh
    · have hc : (b.height == lh) = true := beq_iff_eq.mpr hbh
      unfold bucketUpdate3pt at h ⊢
      simp only [hc, ↓reduceIte] at h ⊢
      obtain ⟨hw0, h0, h1, h2⟩ := hb
      cases hw : b.openWs with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w0 ow1 =>
      cases ow1 with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w1 ow2 =>
      cases ow2 with
      | nil => simp only [hw] at h; exact absurd rfl h
      | cons w2 ow3 =>
        simp only [hw] at h ⊢
        by_cases hl : (u64ListLen px != extGlListLen pz0 || u64ListLen px != extGlListLen pz1 ||
            u64ListLen px != extGlListLen pz2) = true
        · rw [ite_eq_left hl] at h; exact absurd rfl h
        rw [ite_eq_right hl]
        dsimp only
        simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, not_not] at hl
        obtain ⟨e0, e1, e2⟩ := toF3_roFold3pt px pz0 pz1 pz2 colWs hl.1.1.symm hl.1.2.symm
          hl.2.symm
        refine updateOk_cons_hit Wl hnd hall hbh ?_ (fun i hi => fst_mem_matItems hi) ?_
        · rfl
        rw [hw] at hw0
        simp only [extGlListToList, List.map_cons] at hw0
        obtain ⟨hwk, hwr⟩ := drop_eq_cons 0 hw0.symm
        obtain ⟨hwk1, hwr1⟩ := drop_eq_cons 0 hwr
        obtain ⟨hwk2, hwr2⟩ := drop_eq_cons 0 hwr1
        rw [hbh] at h0 h1 h2 hwk hwk1 hwk2 hwr2 ⊢
        rw [itemsAt_append, itemsAt_matItems_self, matItems_three]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [List.map_cons, List.map_nil, List.length_append, List.length_cons,
            List.length_nil]
          rw [← hwr2]
        all_goals simp only [toF3_extAdd, toF3_extMul, e0, e1, e2, List.map_cons, List.map_nil,
          slotSum_append, slotSum, zero_add, h0, h1, h2, hwk, hwk1, hwk2]
        all_goals simp
    · unfold bucketUpdate3pt at h ⊢
      simp only [beq_iff_eq, hbh, ↓reduceIte] at h ⊢
      exact updateOk_cons_miss Wl hb hbh (fun i hi => fst_mem_matItems hi)
        (bucketUpdate3pt_spec items lh px pz0 pz1 pz2 rest h (nodup_tail hnd)
          (fun c hc => hall c (by simp [bucketsToList, hc])))

theorem bucketsOk_of_update {items new : List OpenItem} {lh : Nat} {bs out : BucketList}
    (hbs : BucketsOk Wl items bs) (hu : UpdateOk Wl items new lh bs out)
    (hnew : ∀ i ∈ new, i.1 = lh) (hslot : ∀ i ∈ new, i.2.1 < 3) :
    BucketsOk Wl (items ++ new) out := by
  obtain ⟨hh, hlh, heach⟩ := hu
  refine ⟨heach, hh ▸ hbs.nodup, fun i hi => ?_, fun i hi => ?_⟩
  rw [hh]
  rcases List.mem_append.mp hi with hi | hi
  · exact hbs.mem i hi
  · rw [hnew i hi]; exact hlh
  · rcases List.mem_append.mp hi with hi | hi
    · exact hbs.slot i hi
    · exact hslot i hi

end Update

/-! ## One round -/

section Rounds

variable (Wl : List Fp3Model) (colWs : ExtGlList) (lb : Nat)

/-- **A round opened at two points.** -/
theorem openBatch2pt_spec : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound) (items : List OpenItem),
    (openBatch2pt bs lb lds rows opened colWs).ok ≠ 0 → BucketsOk Wl items bs →
    BucketsOk Wl (items ++ roundItems ((extGlListToList colWs).map toF3) lb lds rows opened)
        (openBatch2pt bs lb lds rows opened colWs).buckets ∧
      bucketHeights (openBatch2pt bs lb lds rows opened colWs).buckets = bucketHeights bs
  | .nil, bs, .nil, .nil, items, _, hbs => by
    simp only [openBatch2pt, roundItems, List.append_nil]
    exact ⟨hbs, by trivial⟩
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 (.cons pz1 .nil)) opRest, items, h,
      hbs => by
    have e : openBatch2pt bs lb (.cons ld ldRest) (.cons px brRest)
        (.cons (.cons pz0 (.cons pz1 .nil)) opRest) colWs =
        if (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).ok == 0 then
          { ok := 0, buckets := .nil }
        else openBatch2pt (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).buckets lb ldRest brRest
          opRest colWs := by
      simp only [openBatch2pt]
    rw [e] at h ⊢
    by_cases hr : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h ⊢
    have hu := bucketUpdate2pt_spec Wl colWs items (ld + lb) px pz0 pz1 bs hr hbs.nodup hbs.each
    obtain ⟨ih1, ih2⟩ := openBatch2pt_spec ldRest _ brRest opRest _ h
      (bucketsOk_of_update Wl hbs hu (fun i hi => fst_mem_matItems hi)
        (fun i hi => lt_of_lt_of_le (slot_lt_matItems hi) (by simp)))
    refine ⟨?_, ih2.trans hu.1⟩
    simpa [roundItems, extGlListListToList, List.append_assoc] using ih1
  | .nil, _, .cons _ _, _, _, h, _ => by simp [openBatch2pt] at h
  | .nil, _, .nil, .cons _ _, _, h, _ => by simp [openBatch2pt] at h
  | .cons _ _, _, .nil, _, _, h, _ => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .nil, _, h, _ => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, _, h, _ => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ .nil) _, _, h, _ => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ (.cons _ _))) _, _, h, _ => by
    simp [openBatch2pt] at h

/-- **A round opened at three points.** -/
theorem openBatch3pt_spec : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound) (items : List OpenItem),
    (openBatch3pt bs lb lds rows opened colWs).ok ≠ 0 → BucketsOk Wl items bs →
    BucketsOk Wl (items ++ roundItems ((extGlListToList colWs).map toF3) lb lds rows opened)
        (openBatch3pt bs lb lds rows opened colWs).buckets ∧
      bucketHeights (openBatch3pt bs lb lds rows opened colWs).buckets = bucketHeights bs
  | .nil, bs, .nil, .nil, items, _, hbs => by
    simp only [openBatch3pt, roundItems, List.append_nil]
    exact ⟨hbs, by trivial⟩
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest,
      items, h, hbs => by
    have e : openBatch3pt bs lb (.cons ld ldRest) (.cons px brRest)
        (.cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest) colWs =
        if (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok == 0 then
          { ok := 0, buckets := .nil }
        else openBatch3pt (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).buckets lb ldRest
          brRest opRest colWs := by
      simp only [openBatch3pt]
    rw [e] at h ⊢
    by_cases hr : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h ⊢
    have hu := bucketUpdate3pt_spec Wl colWs items (ld + lb) px pz0 pz1 pz2 bs hr hbs.nodup
      hbs.each
    obtain ⟨ih1, ih2⟩ := openBatch3pt_spec ldRest _ brRest opRest _ h
      (bucketsOk_of_update Wl hbs hu (fun i hi => fst_mem_matItems hi)
        (fun i hi => lt_of_lt_of_le (slot_lt_matItems hi) (by simp)))
    refine ⟨?_, ih2.trans hu.1⟩
    simpa [roundItems, extGlListListToList, List.append_assoc] using ih1
  | .nil, _, .cons _ _, _, _, h, _ => by simp [openBatch3pt] at h
  | .nil, _, .nil, .cons _ _, _, h, _ => by simp [openBatch3pt] at h
  | .cons _ _, _, .nil, _, _, h, _ => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .nil, _, h, _ => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, _, h, _ => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ .nil) _, _, h, _ => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ .nil)) _, _, h, _ => by
    simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ (.cons _ (.cons _ _)))) _, _, h, _ => by
    simp [openBatch3pt] at h

/-- **The quotient round, opened at one point.** -/
theorem openQuotient_spec : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound) (items : List OpenItem),
    (openQuotient bs lb lds rows opened colWs).ok ≠ 0 → BucketsOk Wl items bs →
    BucketsOk Wl (items ++ roundItems ((extGlListToList colWs).map toF3) lb lds rows opened)
        (openQuotient bs lb lds rows opened colWs).buckets ∧
      bucketHeights (openQuotient bs lb lds rows opened colWs).buckets = bucketHeights bs
  | .nil, bs, .nil, .nil, items, _, hbs => by
    simp only [openQuotient, roundItems, List.append_nil]
    exact ⟨hbs, by trivial⟩
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 .nil) opRest, items, h, hbs => by
    have e : openQuotient bs lb (.cons ld ldRest) (.cons px brRest)
        (.cons (.cons pz0 .nil) opRest) colWs =
        if (bucketUpdate1pt bs (ld + lb) px pz0 colWs).ok == 0 then
          { ok := 0, buckets := .nil }
        else openQuotient (bucketUpdate1pt bs (ld + lb) px pz0 colWs).buckets lb ldRest brRest
          opRest colWs := by
      simp only [openQuotient]
    rw [e] at h ⊢
    by_cases hr : (bucketUpdate1pt bs (ld + lb) px pz0 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h ⊢
    have hu := bucketUpdate1pt_spec Wl colWs items (ld + lb) px pz0 bs hr hbs.nodup hbs.each
    obtain ⟨ih1, ih2⟩ := openQuotient_spec ldRest _ brRest opRest _ h
      (bucketsOk_of_update Wl hbs hu (fun i hi => fst_mem_matItems hi)
        (fun i hi => lt_of_lt_of_le (slot_lt_matItems hi) (by simp)))
    refine ⟨?_, ih2.trans hu.1⟩
    simpa [roundItems, extGlListListToList, List.append_assoc] using ih1
  | .nil, _, .cons _ _, _, _, h, _ => by simp [openQuotient] at h
  | .nil, _, .nil, .cons _ _, _, h, _ => by simp [openQuotient] at h
  | .cons _ _, _, .nil, _, _, h, _ => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .nil, _, h, _ => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, _, h, _ => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ _)) _, _, h, _ => by
    simp [openQuotient] at h

/-- **The fixed round opened at two points.** -/
theorem openPrep_spec : ∀ (lds : NatList) (bs : BucketList) (pis : OptIdxList)
    (rows : U64ListList) (opened : OpenedRound) (items : List OpenItem),
    (openPrep bs lb lds pis rows opened colWs).ok ≠ 0 → BucketsOk Wl items bs →
    BucketsOk Wl (items ++ prepItems ((extGlListToList colWs).map toF3) lb lds pis rows opened)
        (openPrep bs lb lds pis rows opened colWs).buckets ∧
      bucketHeights (openPrep bs lb lds pis rows opened colWs).buckets = bucketHeights bs
  | .nil, bs, .nil, .nil, .nil, items, _, hbs => by
    simp only [openPrep, prepItems, List.append_nil]
    exact ⟨hbs, by trivial⟩
  | .cons _ ldRest, bs, .cons .noIdx piRest, rows, opened, items, h, hbs => by
    simp only [openPrep, prepItems] at h ⊢
    exact openPrep_spec ldRest bs piRest rows opened items h hbs
  | .cons ld ldRest, bs, .cons (.someIdx v) piRest, .cons px brRest,
      .cons (.cons pz0 (.cons pz1 .nil)) opRest, items, h, hbs => by
    have e : openPrep bs lb (.cons ld ldRest) (.cons (.someIdx v) piRest) (.cons px brRest)
        (.cons (.cons pz0 (.cons pz1 .nil)) opRest) colWs =
        if (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).ok == 0 then
          { ok := 0, buckets := .nil }
        else openPrep (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).buckets lb ldRest piRest
          brRest opRest colWs := by
      simp only [openPrep]
    rw [e] at h ⊢
    by_cases hr : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h ⊢
    have hu := bucketUpdate2pt_spec Wl colWs items (ld + lb) px pz0 pz1 bs hr hbs.nodup hbs.each
    obtain ⟨ih1, ih2⟩ := openPrep_spec ldRest _ piRest brRest opRest _ h
      (bucketsOk_of_update Wl hbs hu (fun i hi => fst_mem_matItems hi)
        (fun i hi => lt_of_lt_of_le (slot_lt_matItems hi) (by simp)))
    refine ⟨?_, ih2.trans hu.1⟩
    simpa [prepItems, extGlListListToList, List.append_assoc] using ih1
  | .nil, _, .cons _ _, _, _, _, h, _ => by simp [openPrep] at h
  | .nil, _, .nil, .cons _ _, _, _, h, _ => by simp [openPrep] at h
  | .nil, _, .nil, .nil, .cons _ _, _, h, _ => by simp [openPrep] at h
  | .cons _ _, _, .nil, _, _, _, h, _ => by simp [openPrep] at h
  | .cons _ _, _, .cons (.someIdx _) _, .nil, _, _, h, _ => by simp [openPrep] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .nil, _, h, _ => by simp [openPrep] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons .nil _, _, h, _ => by
    simp [openPrep] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ .nil) _, _, h, _ => by
    simp [openPrep] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ (.cons _ (.cons _ _))) _, _,
      h, _ => by
    simp [openPrep] at h

/-- **The fixed round opened at three points.** -/
theorem openPrep3pt_spec : ∀ (lds : NatList) (bs : BucketList) (pis : OptIdxList)
    (rows : U64ListList) (opened : OpenedRound) (items : List OpenItem),
    (openPrep3pt bs lb lds pis rows opened colWs).ok ≠ 0 → BucketsOk Wl items bs →
    BucketsOk Wl (items ++ prepItems ((extGlListToList colWs).map toF3) lb lds pis rows opened)
        (openPrep3pt bs lb lds pis rows opened colWs).buckets ∧
      bucketHeights (openPrep3pt bs lb lds pis rows opened colWs).buckets = bucketHeights bs
  | .nil, bs, .nil, .nil, .nil, items, _, hbs => by
    simp only [openPrep3pt, prepItems, List.append_nil]
    exact ⟨hbs, by trivial⟩
  | .cons _ ldRest, bs, .cons .noIdx piRest, rows, opened, items, h, hbs => by
    simp only [openPrep3pt, prepItems] at h ⊢
    exact openPrep3pt_spec ldRest bs piRest rows opened items h hbs
  | .cons ld ldRest, bs, .cons (.someIdx v) piRest, .cons px brRest,
      .cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest, items, h, hbs => by
    have e : openPrep3pt bs lb (.cons ld ldRest) (.cons (.someIdx v) piRest) (.cons px brRest)
        (.cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest) colWs =
        if (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok == 0 then
          { ok := 0, buckets := .nil }
        else openPrep3pt (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).buckets lb ldRest
          piRest brRest opRest colWs := by
      simp only [openPrep3pt]
    rw [e] at h ⊢
    by_cases hr : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h ⊢
    have hu := bucketUpdate3pt_spec Wl colWs items (ld + lb) px pz0 pz1 pz2 bs hr hbs.nodup
      hbs.each
    obtain ⟨ih1, ih2⟩ := openPrep3pt_spec ldRest _ piRest brRest opRest _ h
      (bucketsOk_of_update Wl hbs hu (fun i hi => fst_mem_matItems hi)
        (fun i hi => lt_of_lt_of_le (slot_lt_matItems hi) (by simp)))
    refine ⟨?_, ih2.trans hu.1⟩
    simpa [prepItems, extGlListListToList, List.append_assoc] using ih1
  | .nil, _, .cons _ _, _, _, _, h, _ => by simp [openPrep3pt] at h
  | .nil, _, .nil, .cons _ _, _, _, h, _ => by simp [openPrep3pt] at h
  | .nil, _, .nil, .nil, .cons _ _, _, h, _ => by simp [openPrep3pt] at h
  | .cons _ _, _, .nil, _, _, _, h, _ => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .nil, _, _, h, _ => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .nil, _, h, _ => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons .nil _, _, h, _ => by
    simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ .nil) _, _, h, _ => by
    simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ (.cons _ .nil)) _, _, h, _ => by
    simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _,
      .cons (.cons _ (.cons _ (.cons _ (.cons _ _)))) _, _, h, _ => by
    simp [openPrep3pt] at h

end Rounds

/-! ## The initial buckets -/

theorem mem_insertHeightDesc : ∀ (hs : NatList) (lh x : Nat),
    x ∈ natListToList (insertHeightDesc hs lh) → x = lh ∨ x ∈ natListToList hs
  | .nil, lh, x, hx => by simpa [insertHeightDesc, natListToList] using hx
  | .cons h rest, lh, x, hx => by
    by_cases he : h = lh
    · subst he
      rw [show insertHeightDesc (.cons h rest) h = .cons h rest by simp [insertHeightDesc]] at hx
      exact Or.inr hx
    · by_cases hlt : h < lh
      · rw [show insertHeightDesc (.cons h rest) lh = .cons lh (.cons h rest) by
          simp [insertHeightDesc, he, hlt]] at hx
        simp only [natListToList, List.mem_cons] at hx ⊢
        tauto
      · rw [show insertHeightDesc (.cons h rest) lh = .cons h (insertHeightDesc rest lh) by
          simp [insertHeightDesc, he, hlt]] at hx
        simp only [natListToList, List.mem_cons] at hx ⊢
        rcases hx with hx | hx
        · exact Or.inr (Or.inl hx)
        · rcases mem_insertHeightDesc rest lh x hx with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inr h')

/-- `insertHeightDesc` keeps a list strictly decreasing. -/
theorem insertHeightDesc_sorted : ∀ (hs : NatList) (lh : Nat),
    (natListToList hs).Pairwise (· > ·) →
      (natListToList (insertHeightDesc hs lh)).Pairwise (· > ·)
  | .nil, lh, _ => by simp [insertHeightDesc, natListToList]
  | .cons h rest, lh, hp => by
    by_cases he : h = lh
    · subst he
      rw [show insertHeightDesc (.cons h rest) h = .cons h rest by simp [insertHeightDesc]]
      exact hp
    · by_cases hlt : h < lh
      · rw [show insertHeightDesc (.cons h rest) lh = .cons lh (.cons h rest) by
          simp [insertHeightDesc, he, hlt]]
        simp only [natListToList, List.pairwise_cons, List.mem_cons] at hp ⊢
        refine ⟨fun x hx => ?_, hp⟩
        rcases hx with rfl | hx
        · exact hlt
        · exact lt_trans (hp.1 x hx) hlt
      · rw [show insertHeightDesc (.cons h rest) lh = .cons h (insertHeightDesc rest lh) by
          simp [insertHeightDesc, he, hlt]]
        simp only [natListToList, List.pairwise_cons] at hp ⊢
        refine ⟨fun x hx => ?_, insertHeightDesc_sorted rest lh hp.2⟩
        rcases mem_insertHeightDesc rest lh x hx with rfl | hx
        · omega
        · exact hp.1 x hx

/-- **The heights of the mirror's buckets are strictly decreasing.** -/
theorem collectHeightsDesc_sorted : ∀ (lds acc : NatList) (lb : Nat),
    (natListToList acc).Pairwise (· > ·) →
      (natListToList (collectHeightsDesc lds lb acc)).Pairwise (· > ·)
  | .nil, _, _, h => h
  | .cons ld rest, acc, lb, h => by
    simp only [collectHeightsDesc]
    exact collectHeightsDesc_sorted rest _ lb (insertHeightDesc_sorted acc (ld + lb) h)

theorem bucketHeights_buildInitBuckets (ws : ExtGlList) : ∀ hs : NatList,
    bucketHeights (buildInitBuckets hs ws) = natListToList hs
  | .nil => rfl
  | .cons h rest => by
    simp only [buildInitBuckets, bucketHeights, bucketsToList, List.map_cons, natListToList]
    exact congrArg _ (bucketHeights_buildInitBuckets ws rest)

/-- **The initial buckets**: one per height, no weight consumed, zero accumulators. -/
theorem bucketsOk_buildInitBuckets (ws : ExtGlList) (hs : NatList)
    (hnd : (natListToList hs).Nodup) :
    BucketsOk ((extGlListToList ws).map toF3) [] (buildInitBuckets hs ws) := by
  refine ⟨?_, by rw [bucketHeights_buildInitBuckets]; exact hnd, (fun i hi => by cases hi),
    (fun i hi => by cases hi)⟩
  intro b hb
  have hall : ∀ hs : NatList, ∀ b ∈ bucketsToList (buildInitBuckets hs ws),
      b.openWs = ws ∧ b.ro0 = extZero ∧ b.ro1 = extZero ∧ b.ro2 = extZero := by
    intro hs
    induction hs with
    | nil => intro b hb; cases hb
    | cons h rest ih =>
      intro b hb
      simp only [buildInitBuckets, bucketsToList, List.mem_cons] at hb
      rcases hb with rfl | hb
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact ih b hb
  obtain ⟨h1, h2, h3, h4⟩ := hall hs b hb
  simp [BucketOkL, itemsAt, slotSum, h1, h2, h3, h4, toF3_extZero]

/-! ## One query -/

/-- **The buckets after the batch openings of one query.** When the batch openings of
`queryBuckets` accept from buckets with no opening yet, the buckets after them have the content
of all the openings of the query (`queryItems`) and the same heights. -/
theorem queryBuckets_spec (Wl : List Fp3Model) {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {bs : BucketList} {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound}
    {prepOpt : PreprocessedOpt} {pis : OptIdxList} {lds : NatList} {lb pinning : Nat}
    (h : (queryBuckets rowsS1 rowsS2 rowsQ rowsP bs colWs stage1 stage2 qOpened prepOpt pis lds lb
      pinning).ok ≠ 0)
    (hbs : BucketsOk Wl [] bs) :
    BucketsOk Wl (queryItems ((extGlListToList colWs).map toF3) lb lds rowsS1 rowsS2 rowsQ rowsP
        stage1 stage2 qOpened prepOpt pis)
        (queryBuckets rowsS1 rowsS2 rowsQ rowsP bs colWs stage1 stage2 qOpened prepOpt pis lds lb
          pinning).buckets ∧
      bucketHeights (queryBuckets rowsS1 rowsS2 rowsQ rowsP bs colWs stage1 stage2 qOpened prepOpt
        pis lds lb pinning).buckets = bucketHeights bs := by
  unfold queryBuckets at h ⊢
  dsimp only at h ⊢
  have h1 : ∀ b1 : OpenBatchOut,
      b1 = (if pinning == 1 then openBatch3pt bs lb lds rowsS1 stage1 colWs
        else openBatch2pt bs lb lds rowsS1 stage1 colWs) →
      b1.ok ≠ 0 →
      BucketsOk Wl ([] ++ roundItems ((extGlListToList colWs).map toF3) lb lds rowsS1 stage1)
        b1.buckets ∧ bucketHeights b1.buckets = bucketHeights bs := by
    intro b1 hb1 hok
    by_cases hp : (pinning == 1) = true
    · rw [ite_eq_left hp] at hb1; subst hb1
      exact openBatch3pt_spec Wl colWs lb lds bs rowsS1 stage1 [] hok hbs
    · rw [ite_eq_right hp] at hb1; subst hb1
      exact openBatch2pt_spec Wl colWs lb lds bs rowsS1 stage1 [] hok hbs
  generalize hb1 : (if pinning == 1 then openBatch3pt bs lb lds rowsS1 stage1 colWs
    else openBatch2pt bs lb lds rowsS1 stage1 colWs) = b1 at h ⊢
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  rw [ite_eq_right (show ¬ (b1.ok == 0) = true by simpa using c1)] at h ⊢
  obtain ⟨k1, e1⟩ := h1 b1 hb1.symm c1
  by_cases c2 : (openBatch2pt b1.buckets lb lds rowsS2 stage2 colWs).ok = 0
  · simp [c2] at h
  rw [ite_eq_right (show ¬ ((openBatch2pt b1.buckets lb lds rowsS2 stage2 colWs).ok == 0) = true
    by simpa using c2)] at h ⊢
  obtain ⟨k2, e2⟩ := openBatch2pt_spec Wl colWs lb lds b1.buckets rowsS2 stage2 _ c2 k1
  generalize openBatch2pt b1.buckets lb lds rowsS2 stage2 colWs = b2 at h k2 e2 ⊢
  by_cases c3 : (openQuotient b2.buckets lb lds rowsQ qOpened colWs).ok = 0
  · simp [c3] at h
  rw [ite_eq_right (show ¬ ((openQuotient b2.buckets lb lds rowsQ qOpened colWs).ok == 0) = true
    by simpa using c3)] at h ⊢
  obtain ⟨k3, e3⟩ := openQuotient_spec Wl colWs lb lds b2.buckets rowsQ qOpened _ c3 k2
  generalize openQuotient b2.buckets lb lds rowsQ qOpened colWs = b3 at h k3 e3 ⊢
  have hfin : BucketsOk Wl (queryItems ((extGlListToList colWs).map toF3) lb lds rowsS1 rowsS2
        rowsQ rowsP stage1 stage2 qOpened prepOpt pis)
        (openPrepBatch b3.buckets rowsP prepOpt pis lds lb colWs pinning).buckets ∧
      bucketHeights (openPrepBatch b3.buckets rowsP prepOpt pis lds lb colWs pinning).buckets =
        bucketHeights b3.buckets := by
    unfold queryItems
    cases prepOpt with
    | noPreprocessed =>
      simp only [openPrepBatch, prepOptItems, List.append_nil]
      exact ⟨by simpa using k3, trivial⟩
    | somePreprocessed round =>
      simp only [openPrepBatch, prepOptItems] at h ⊢
      by_cases hp : (pinning == 1) = true
      · rw [ite_eq_left hp] at h ⊢
        have := openPrep3pt_spec Wl colWs lb lds b3.buckets pis rowsP round _ h k3
        simpa [List.append_assoc] using this
      · rw [ite_eq_right hp] at h ⊢
        have := openPrep_spec Wl colWs lb lds b3.buckets pis rowsP round _ h k3
        simpa [List.append_assoc] using this
  exact ⟨hfin.1, hfin.2.trans (e3.trans (e2.trans e1))⟩

end WireBridge
