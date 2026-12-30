import IxCCAiur.Compression.WireBridge.PinnedLevels
import IxCCAiur.Compression.WireBridge.ClosurePairs

/-! # The rounds of an accepted query against CertiFRI's batches (`WireBridge.PinnedRounds`)

The two halves of the batch-by-batch agreement of `itemsAgree_of_rounds`:

* **The shape of an accepted query.** When the batch openings of a query accept under pinning,
  every round has one opened row and one matrix per log-degree, and each matrix of the main
  trace and of the fixed traces has three points, of the lookup trace two, of the quotient one
  (`RoundShape`, `queryBuckets_shape`).
* **The rows** (`rowsAgree_of_words`): the mirror's opened rows of a batch at query `t` related
  to CertiFRI's (`Words3Rel`, from `FriRel`) give `RowsAgree`.
* **The claims** (`claimRoundAgree_of_list`): CertiFRI's matrices of a batch built by
  `matrixOpening` from a list of (log-degree, rows), with opening points that are those of the
  slots, the mirror's round related to the rows (`ExtListListRel`) and of the accepted shape
  give `ClaimRoundAgree`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## The shape of an accepted query -/

/-- One opened row and one matrix of `k` points per log-degree. -/
def RoundShape (k : Nat) : NatList → U64ListList → OpenedRound → Prop
  | .nil, .nil, .nil => True
  | .cons _ lds, .cons _ pxs, .cons mat mats =>
    (extGlListListToList mat).length = k ∧ RoundShape k lds pxs mats
  | _, _, _ => False

section Shape

variable (colWs : ExtGlList) (lb : Nat)

theorem openBatch2pt_shape : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound), (openBatch2pt bs lb lds rows opened colWs).ok ≠ 0 →
    RoundShape 2 lds rows opened
  | .nil, _, .nil, .nil, _ => trivial
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 (.cons pz1 .nil)) opRest, h => by
    refine ⟨rfl, ?_⟩
    unfold openBatch2pt at h
    dsimp only at h
    by_cases hr : (bucketUpdate2pt bs (ld + lb) px pz0 pz1 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h
    exact openBatch2pt_shape ldRest _ brRest opRest h
  | .nil, _, .cons _ _, _, h => by simp [openBatch2pt] at h
  | .nil, _, .nil, .cons _ _, h => by simp [openBatch2pt] at h
  | .cons _ _, _, .nil, _, h => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .nil, h => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, h => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ .nil) _, h => by simp [openBatch2pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ (.cons _ _))) _, h => by
    simp [openBatch2pt] at h

theorem openBatch3pt_shape : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound), (openBatch3pt bs lb lds rows opened colWs).ok ≠ 0 →
    RoundShape 3 lds rows opened
  | .nil, _, .nil, .nil, _ => trivial
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest,
      h => by
    refine ⟨rfl, ?_⟩
    unfold openBatch3pt at h
    dsimp only at h
    by_cases hr : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h
    exact openBatch3pt_shape ldRest _ brRest opRest h
  | .nil, _, .cons _ _, _, h => by simp [openBatch3pt] at h
  | .nil, _, .nil, .cons _ _, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .nil, _, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .nil, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ .nil) _, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ .nil)) _, h => by simp [openBatch3pt] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ (.cons _ (.cons _ _)))) _, h => by
    simp [openBatch3pt] at h

theorem openQuotient_shape : ∀ (lds : NatList) (bs : BucketList) (rows : U64ListList)
    (opened : OpenedRound), (openQuotient bs lb lds rows opened colWs).ok ≠ 0 →
    RoundShape 1 lds rows opened
  | .nil, _, .nil, .nil, _ => trivial
  | .cons ld ldRest, bs, .cons px brRest, .cons (.cons pz0 .nil) opRest, h => by
    refine ⟨rfl, ?_⟩
    unfold openQuotient at h
    dsimp only at h
    by_cases hr : (bucketUpdate1pt bs (ld + lb) px pz0 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h
    exact openQuotient_shape ldRest _ brRest opRest h
  | .nil, _, .cons _ _, _, h => by simp [openQuotient] at h
  | .nil, _, .nil, .cons _ _, h => by simp [openQuotient] at h
  | .cons _ _, _, .nil, _, h => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .nil, h => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .cons .nil _, h => by simp [openQuotient] at h
  | .cons _ _, _, .cons _ _, .cons (.cons _ (.cons _ _)) _, h => by simp [openQuotient] at h

theorem openPrep3pt_shape : ∀ (lds : NatList) (bs : BucketList) (pis : OptIdxList)
    (rows : U64ListList) (opened : OpenedRound),
    (openPrep3pt bs lb lds pis rows opened colWs).ok ≠ 0 →
    RoundShape 3 (prepLds lds pis) rows opened
  | .nil, _, .nil, .nil, .nil, _ => trivial
  | .cons _ ldRest, bs, .cons .noIdx piRest, rows, opened, h => by
    simp only [openPrep3pt, prepLds] at h ⊢
    exact openPrep3pt_shape ldRest bs piRest rows opened h
  | .cons ld ldRest, bs, .cons (.someIdx v) piRest, .cons px brRest,
      .cons (.cons pz0 (.cons pz1 (.cons pz2 .nil))) opRest, h => by
    simp only [prepLds]
    refine ⟨rfl, ?_⟩
    unfold openPrep3pt at h
    dsimp only at h
    by_cases hr : (bucketUpdate3pt bs (ld + lb) px pz0 pz1 pz2 colWs).ok = 0
    · simp [hr] at h
    rw [ite_eq_right (by simpa using hr)] at h
    exact openPrep3pt_shape ldRest _ piRest brRest opRest h
  | .nil, _, .cons _ _, _, _, h => by simp [openPrep3pt] at h
  | .nil, _, .nil, .cons _ _, _, h => by simp [openPrep3pt] at h
  | .nil, _, .nil, .nil, .cons _ _, h => by simp [openPrep3pt] at h
  | .cons _ _, _, .nil, _, _, h => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .nil, _, h => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .nil, h => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons .nil _, h => by simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ .nil) _, h => by
    simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _, .cons (.cons _ (.cons _ .nil)) _, h => by
    simp [openPrep3pt] at h
  | .cons _ _, _, .cons (.someIdx _) _, .cons _ _,
      .cons (.cons _ (.cons _ (.cons _ (.cons _ _)))) _, h => by
    simp [openPrep3pt] at h

end Shape

/-- The fixed round's shape: none without a fixed round. -/
def PrepShape (lds : NatList) (pis : OptIdxList) (rowsP : U64ListList) :
    PreprocessedOpt → Prop
  | .noPreprocessed => True
  | .somePreprocessed round => RoundShape 3 (prepLds lds pis) rowsP round

/-- **The shape of an accepted query under pinning.** -/
theorem queryBuckets_shape {rowsS1 rowsS2 rowsQ rowsP : U64ListList} {bs : BucketList}
    {colWs : ExtGlList} {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt}
    {pis : OptIdxList} {lds : NatList} {lb : Nat}
    (h : (queryBuckets rowsS1 rowsS2 rowsQ rowsP bs colWs stage1 stage2 qOpened prepOpt pis lds lb
      1).ok ≠ 0) :
    RoundShape 3 lds rowsS1 stage1 ∧ RoundShape 2 lds rowsS2 stage2 ∧
      RoundShape 1 lds rowsQ qOpened ∧ PrepShape lds pis rowsP prepOpt := by
  unfold queryBuckets at h
  simp only [beq_self_eq_true, ↓reduceIte] at h
  generalize hb1 : openBatch3pt bs lb lds rowsS1 stage1 colWs = b1 at h
  by_cases c1 : b1.ok = 0
  · simp [c1] at h
  rw [ite_eq_right (show ¬ (b1.ok == 0) = true by simpa using c1)] at h
  have s1 := openBatch3pt_shape colWs lb lds bs rowsS1 stage1 (by rw [hb1]; exact c1)
  generalize hb2 : openBatch2pt b1.buckets lb lds rowsS2 stage2 colWs = b2 at h
  by_cases c2 : b2.ok = 0
  · simp [c2] at h
  rw [ite_eq_right (show ¬ (b2.ok == 0) = true by simpa using c2)] at h
  have s2 := openBatch2pt_shape colWs lb lds b1.buckets rowsS2 stage2 (by rw [hb2]; exact c2)
  generalize hb3 : openQuotient b2.buckets lb lds rowsQ qOpened colWs = b3 at h
  by_cases c3 : b3.ok = 0
  · simp [c3] at h
  rw [ite_eq_right (show ¬ (b3.ok == 0) = true by simpa using c3)] at h
  have s3 := openQuotient_shape colWs lb lds b2.buckets rowsQ qOpened (by rw [hb3]; exact c3)
  refine ⟨s1, s2, s3, ?_⟩
  cases prepOpt with
  | noPreprocessed => trivial
  | somePreprocessed round =>
    simp only [openPrepBatch, beq_self_eq_true, ↓reduceIte] at h
    exact openPrep3pt_shape colWs lb lds b3.buckets pis rowsP round h

/-! ## The rows -/

theorem laneModel_of_words {px : U64List} {r : Array Goldilocks}
    (h : LRel U64Rel (u64ListToList px) r.toList) :
    laneModel px = r.toList.map Goldilocks.toZMod := by
  unfold laneModel
  generalize u64ListToList px = l at h
  generalize r.toList = l' at h
  induction l generalizing l' with
  | nil => cases l' with
    | nil => rfl
    | cons _ _ => exact absurd h id
  | cons x xs ih =>
    cases l' with
    | nil => exact absurd h id
    | cons y ys =>
      obtain ⟨hx, hxs⟩ := h
      rw [List.map_cons, List.map_cons, ih ys hxs, glValBytes_of_rel hx, toZMod_eq_cast]

/-- **The rows of one batch.** -/
theorem rowsAgree_of_words (rows : Array (Array (Array Goldilocks))) (b : Nat)
    (R : Array (Array Goldilocks)) (hR : rows.getD b #[] = R) (k : Nat) :
    ∀ (mi : Nat) (lds : NatList) (pxs : U64ListList) (round : OpenedRound),
      RoundShape k lds pxs round → LRel WordsRel (u64ListListToList pxs) (R.toList.drop mi) →
      RowsAgree rows b mi lds pxs
  | _, .nil, .nil, .nil, _, _ => trivial
  | mi, .cons _ lds, .cons px pxs, .cons _ round, ⟨_, hs⟩, hw => by
    simp only [u64ListListToList] at hw
    cases hd : R.toList.drop mi with
    | nil => rw [hd] at hw; exact absurd hw id
    | cons r rest =>
      rw [hd] at hw
      obtain ⟨hpx, hrest⟩ := hw
      obtain ⟨hget, hdrop⟩ := drop_eq_cons #[] hd
      refine ⟨?_, rowsAgree_of_words rows b R hR k (mi + 1) lds pxs round hs
        (by rw [hdrop]; exact hrest)⟩
      have : openedRow rows b mi = r := by
        unfold openedRow
        rw [hR, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD]
        exact hget
      rw [this]
      exact laneModel_of_words hpx
  | _, .nil, .cons _ _, _, h, _ => absurd h id
  | _, .nil, .nil, .cons _ _, h, _ => absurd h id
  | _, .cons _ _, .nil, _, h, _ => absurd h id
  | _, .cons _ _, .cons _ _, .nil, h, _ => absurd h id

/-- The `t`-th query's rows of related batch openings are related. -/
theorem words2_rowsAt : ∀ (L : U64List3) (A : Array (Array (Array Goldilocks))),
    Words3Rel L A → ∀ t, LRel WordsRel (u64ListListToList (rowsAt L t)) (A.getD t #[]).toList := by
  intro L A h t
  unfold Words3Rel at h
  have key : ∀ (L : U64List3) (l : List (Array (Array Goldilocks))),
      LRel Words2Rel (u64List3ToList L) l →
      ∀ t, LRel WordsRel (u64ListListToList (rowsAt L t)) (l.getD t #[]).toList := by
    intro L
    induction L with
    | nil =>
      intro l hl t
      cases l with
      | nil => simp [rowsAt, u64ListListToList, LRel]
      | cons _ _ => exact absurd hl id
    | cons x xs ih =>
      intro l hl t
      cases l with
      | nil => exact absurd hl id
      | cons y ys =>
        obtain ⟨hxy, hrest⟩ := hl
        cases t with
        | zero => exact hxy
        | succ t => exact ih ys hrest t
  have := key L A.toList h t
  rwa [List.getD_eq_getElem?_getD, Array.getElem?_toList, ← Array.getD_eq_getD_getElem?] at this

/-! ## The claims -/

theorem lrel_points (zeta z0 : ExtGl) (lb ld : Nat) :
    ∀ (s : Nat) (L : List ExtGlList) (pts : List GoldilocksExt3)
      (rows : List (Array GoldilocksExt3)),
      LRel ExtListRel L rows → L.length ≤ pts.length →
      (∀ i, i < pts.length → GoldilocksExt3.toModel pts[i]! =
        slotPt zeta z0 lb (ld + lb) (s + i)) →
      LRel (fun (q : ExtGlList × Nat) (pt : PointOpening GoldilocksExt3) =>
          (extGlListToList q.1).map toF3 = pt.values.toList.map GoldilocksExt3.toModel ∧
            GoldilocksExt3.toModel pt.point = slotPt zeta z0 lb (ld + lb) q.2)
        (L.zipIdx s) ((pts.zip rows).map fun pr => { point := pr.1, values := pr.2 })
  | _, [], _, [], _, _, _ => by simp [LRel]
  | s, pz :: L, z :: pts, r :: rows, ⟨hr, hrs⟩, hlen, hp => by
    rw [List.zipIdx_cons, List.zip_cons_cons, List.map_cons]
    refine ⟨⟨map_toF3_of_lrel hr, ?_⟩, lrel_points zeta z0 lb ld (s + 1) L pts rows hrs
      (by simp at hlen; omega) (fun i hi => ?_)⟩
    · have := hp 0 (by simp)
      simpa using this
    · have := hp (i + 1) (by simp; omega)
      rw [show s + (i + 1) = s + 1 + i by omega] at this
      simpa using this
  | _, [], _, _ :: _, h, _, _ => absurd h id
  | _, _ :: _, _, [], h, _, _ => absurd h id
  | _, _ :: _, [], _ :: _, _, hlen, _ => by simp at hlen

/-- **The claims of one batch.** CertiFRI's matrices built by `matrixOpening` from a list of
(log-degree, rows), with the points `ptsF ld` of the slots, against a mirror round of the
accepted shape whose matrices are related to the rows. -/
theorem claimRoundAgree_of_list (zeta z0 : ExtGl) (lb k : Nat) (ptsF : Nat → List GoldilocksExt3) :
    ∀ (fl : List (Nat × Array (Array GoldilocksExt3))) (lds : NatList) (pxs : U64ListList)
      (round : OpenedRound),
      (∀ q ∈ fl, k ≤ (ptsF q.1).length ∧ ∀ i, i < (ptsF q.1).length →
        GoldilocksExt3.toModel (ptsF q.1)[i]! = slotPt zeta z0 lb (q.1 + lb) i) →
      natListToList lds = fl.map (·.1) →
      LRel ExtListListRel (openedRoundToList round) (fl.map (·.2)) →
      RoundShape k lds pxs round →
      ClaimRoundAgree zeta z0 lb lds round
        (fl.map fun q => matrixOpening q.1 (ptsF q.1) q.2)
  | [], .nil, .nil, .nil, _, _, _, _ => trivial
  | (ld', R) :: fl, .cons ld lds, .cons _ pxs, .cons mat round, hpts, hld, hrows, ⟨hk, hs⟩ => by
    simp only [natListToList, List.map_cons, List.cons.injEq] at hld
    obtain ⟨rfl, hld⟩ := hld
    simp only [List.map_cons, openedRoundToList] at hrows
    obtain ⟨hmat, hrest⟩ := hrows
    have hp := hpts (ld, R) List.mem_cons_self
    refine ⟨rfl, ?_, claimRoundAgree_of_list zeta z0 lb k ptsF fl lds pxs round
      (fun q hq => hpts q (List.mem_cons_of_mem _ hq)) hld hrest hs⟩
    unfold matrixOpening
    exact lrel_points zeta z0 lb ld 0 (extGlListListToList mat) (ptsF ld) R.toList hmat
      (by rw [hk]; exact hp.1) (fun i hi => by rw [Nat.zero_add]; exact hp.2 i hi)
  | [], .cons _ _, _, _, _, hld, _, _ => by simp [natListToList] at hld
  | _ :: _, .nil, _, _, _, hld, _, _ => by simp [natListToList] at hld
  | [], .nil, _, .cons _ _, _, _, hrows, _ => by
    simp [openedRoundToList] at hrows; exact absurd hrows id
  | [], .nil, .cons _ _, .nil, _, _, _, h => absurd h id
  | _ :: _, .cons _ _, .nil, _, _, _, _, h => absurd h id
  | _ :: _, .cons _ _, .cons _ _, .nil, _, _, _, h => absurd h id

end WireBridge
