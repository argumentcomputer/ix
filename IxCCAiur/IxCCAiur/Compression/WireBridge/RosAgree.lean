import IxCCAiur.Compression.WireBridge.RollBuckets
import IxCCAiur.Compression.WireBridge.PcsQueriesAgree

/-! # `MirrorRosAgree` from the agreement of the openings (`WireBridge.RosAgree`)

`MirrorRosAgree` asks, at every query, that the mirror's finalized buckets carry CertiFRI's
reduced openings and that no opening point of CertiFRI's claims is the query's point. Both sides
reduce, at each log-height `h`, the openings of that height in order:

* CertiFRI's reduced opening of level `j` (`queryRos`) is `Σ_k W k · v_k / (z_k - x)` over the
  opening groups of the level (`levelOpenings`, `openingRefs` filtered by height), `W` its opening
  weights, `v_k` the column sum of group `k` and `z_k` its point (`toModel_queryRos`);
* the mirror's finalized bucket of height `h` is `Σ_k W k · v_k / (P_{s_k} - x)` over its openings
  at `h` (`finRel_items`), with its own opening weights.

`ItemsAgree` states that the two lists of openings are the same: in `openingRefs` order, each of
CertiFRI's opening groups has the log-height, the point and the column sum (for any column
weights) of the mirror's opening at the same position in `queryItems`, its point being the point
of the opening's slot. Under `ItemsAgree` at every query, `mirrorRosAgree_of_items` derives
`MirrorRosAgree`: the weights agree (`tensorWeights_model`, `pcsLayoutOk`), so every finalized
bucket carries CertiFRI's reduced opening of its level (`rollRel_of_heights` for the levels
without a bucket, whose reduced opening is zero), and the distinctness check follows from the
nonzero differences of `finalizeBuckets`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Lists -/

theorem lrel_exists_of_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, LRel R xs ys → ∀ x ∈ xs, ∃ y ∈ ys, R x y
  | [], [], _, _, hx => absurd hx (List.not_mem_nil)
  | _ :: _, _ :: _, ⟨hr, hrs⟩, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨y, hy, hxy⟩ := lrel_exists_of_mem hrs x hx
      exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩

theorem lrel_exists_of_mem_right {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, LRel R xs ys → ∀ y ∈ ys, ∃ x ∈ xs, R x y
  | [], [], _, _, hy => absurd hy (List.not_mem_nil)
  | _ :: _, _ :: _, ⟨hr, hrs⟩, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hxy⟩ := lrel_exists_of_mem_right hrs y hy
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem foldr_max_mem : ∀ (l : List Nat), l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: rest, _ => by
    have ih := foldr_max_mem (b :: rest) (List.cons_ne_nil _ _)
    rw [List.foldr_cons]
    rcases Nat.le_total a ((b :: rest).foldr max 0) with h | h
    · rw [max_eq_right h]; exact List.mem_cons_of_mem _ ih
    · rw [max_eq_left h]; exact List.mem_cons_self

theorem le_foldr_max_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.foldr max 0 := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem mem_collectHeightsDesc_inv : ∀ (lds acc : NatList) (lb x : Nat),
    x ∈ natListToList (collectHeightsDesc lds lb acc) →
      x ∈ natListToList acc ∨ ∃ ld ∈ natListToList lds, x = ld + lb
  | .nil, _, _, _, hx => Or.inl hx
  | .cons ld rest, acc, lb, x, hx => by
    simp only [collectHeightsDesc] at hx
    rcases mem_collectHeightsDesc_inv rest _ lb x hx with hx | ⟨ld', hld', rfl⟩
    · rcases mem_insertHeightDesc acc (ld + lb) x hx with rfl | hx
      · exact Or.inr ⟨ld, by simp [natListToList], rfl⟩
      · exact Or.inl hx
    · exact Or.inr ⟨ld', by simp [natListToList, hld'], rfl⟩

theorem toList_drop_one {α : Type} (a : Array α) (d : α) (R : Nat) (h : a.size = R + 1) :
    a.toList.drop 1 = (List.range R).map fun k => a.getD (k + 1) d := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    simp only [List.getElem_drop, List.getElem_map, List.getElem_range, Array.getElem_toList]
    have hi : i + 1 < a.size := by simp at h2; omega
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]
    congr 1
    omega

/-! ## The roll-in relation from heights -/

/-- **`RollRel` from the heights.** Roll-in buckets of strictly decreasing heights in
`[logCur - R, logCur)`, each carrying the value `g` of its height, against the values of `g` at
the heights `logCur - 1, …, logCur - R`, `g` zero at the heights without a bucket. -/
theorem rollRel_of_heights (g : Nat → GoldilocksExt3) : ∀ (R logCur : Nat) (rbl : RollBucketList),
    R ≤ logCur →
    (rollBucketListToList rbl).Pairwise (fun a b => a.height > b.height) →
    (∀ rb ∈ rollBucketListToList rbl, rb.height < logCur ∧ logCur - R ≤ rb.height) →
    (∀ rb ∈ rollBucketListToList rbl, rb.ro = extGlOf (g rb.height)) →
    (∀ h, logCur - R ≤ h → h < logCur → (∀ rb ∈ rollBucketListToList rbl, rb.height ≠ h) →
      g h = 0) →
    RollRel logCur (List.replicate R 1) rbl ((List.range R).map fun k => g (logCur - 1 - k))
  | 0, _, .nil, _, _, _, _, _ => rfl
  | 0, logCur, .cons b _, _, _, hh, _, _ => by
    have := hh b (by simp [rollBucketListToList])
    omega
  | R + 1, logCur, rbl, hR, hp, hh, hro, hz => by
    rw [List.replicate_succ, List.range_succ_eq_map, List.map_cons, List.map_map]
    have hfun : ((fun k => g (logCur - 1 - k)) ∘ Nat.succ) =
        fun k => g (logCur - 1 - 1 - k) := by
      funext k; simp only [Function.comp_apply]; congr 1; omega
    rw [hfun, Nat.sub_zero]
    cases rbl with
    | nil =>
      refine ⟨hz (logCur - 1) (by omega) (by omega) (by simp [rollBucketListToList]), ?_⟩
      exact rollRel_of_heights g R (logCur - 1) .nil (by omega) List.Pairwise.nil
        (by simp [rollBucketListToList]) (by simp [rollBucketListToList])
        (fun h h1 h2 _ => hz h (by omega) (by omega) (by simp [rollBucketListToList]))
    | cons b rest =>
      simp only [rollBucketListToList, List.pairwise_cons, List.mem_cons, forall_eq_or_imp]
        at hp hh hro
      by_cases hb : b.height = logCur - 1
      · refine Or.inl ⟨hb, by rw [hro.1, hb], ?_⟩
        refine rollRel_of_heights g R (logCur - 1) rest (by omega) hp.2
          (fun rb hrb => ?_) hro.2 (fun h h1 h2 hne => hz h (by omega) (by omega) ?_)
        · have := hh.2 rb hrb
          have := hp.1 rb hrb
          omega
        · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
          exact ⟨by omega, hne⟩
      · refine Or.inr ⟨hb, hz (logCur - 1) (by omega) (by omega) ?_, ?_⟩
        · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
          refine ⟨hb, fun rb hrb => ?_⟩
          have := hp.1 rb hrb
          have := hh.1
          omega
        · refine rollRel_of_heights g R (logCur - 1) (.cons b rest) (by omega)
            (by simp only [rollBucketListToList, List.pairwise_cons]; exact hp) ?_ ?_ ?_
          · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
            refine ⟨⟨by omega, by omega⟩, fun rb hrb => ?_⟩
            have := hh.2 rb hrb
            have := hp.1 rb hrb
            omega
          · simp only [rollBucketListToList, List.mem_cons, forall_eq_or_imp]
            exact hro
          · intro h h1 h2 hne
            exact hz h (by omega) (by omega) hne

/-! ## CertiFRI's reduced openings in the field model -/

/-- `Σ_k W k · v_k / (z_k - x)` over a list of (point `z_k`, column sum `v_k`), in order. -/
def wsum (Wl : List Fp3Model) (x : Fp3Model) (L : List (Fp3Model × Fp3Model)) : Fp3Model :=
  ((L.zipIdx).map fun (c, k) => Wl.getD k 0 * c.2 * (c.1 - x)⁻¹).sum

theorem toModel_foldl_opening (sched : TensorSchedule GoldilocksExt3) (x : GoldilocksExt3) :
    ∀ (ops : List (Nat × GoldilocksExt3 × Array GoldilocksExt3 × Array Goldilocks))
      (a : GoldilocksExt3),
      GoldilocksExt3.toModel (ops.foldl (fun acc (oIdx, z, claimed, opened) =>
          acc + tensorOpeningTerm sched.colWeights (sched.openWeights.getD oIdx 0) z x claimed
            opened) a) =
        GoldilocksExt3.toModel a + (ops.map fun (oIdx, z, claimed, opened) =>
          GoldilocksExt3.toModel (sched.openWeights.getD oIdx 0) *
            GoldilocksExt3.toModel (tensorColAcc sched.colWeights claimed opened) *
            (GoldilocksExt3.toModel z - GoldilocksExt3.toModel x)⁻¹).sum
  | [], a => by simp
  | (oIdx, z, claimed, opened) :: rest, a => by
    rw [List.foldl_cons, toModel_foldl_opening sched x rest, List.map_cons, List.sum_cons]
    simp only [tensorOpeningTerm, GoldilocksExt3.toModel_add, GoldilocksExt3.toModel_mul,
      GoldilocksExt3.toModel_inv, GoldilocksExt3.toModel_sub]
    ring

theorem getD_map_toModel (A : Array GoldilocksExt3) (k : Nat) :
    (A.toList.map GoldilocksExt3.toModel).getD k 0 = GoldilocksExt3.toModel (A.getD k 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, Array.getD_eq_getD_getElem?,
    Array.getElem?_toList]
  cases A[k]? <;> simp [GoldilocksExt3.toModel_zero]

/-- **CertiFRI's reduced opening of one level, in the field model.** -/
theorem toModel_reducedOpeningTensor (sched : TensorSchedule GoldilocksExt3) (x : GoldilocksExt3)
    (L : List OpeningRef) (pt : OpeningRef → GoldilocksExt3)
    (cl : OpeningRef → Array GoldilocksExt3) (op : OpeningRef → Array Goldilocks) :
    GoldilocksExt3.toModel (reducedOpeningTensor sched x
        (L.zipIdx.map fun p => (p.2, pt p.1, cl p.1, op p.1))) =
      wsum (sched.openWeights.toList.map GoldilocksExt3.toModel) (GoldilocksExt3.toModel x)
        (L.map fun o => (GoldilocksExt3.toModel (pt o),
          GoldilocksExt3.toModel (tensorColAcc sched.colWeights (cl o) (op o)))) := by
  unfold reducedOpeningTensor wsum
  rw [toModel_foldl_opening, GoldilocksExt3.toModel_zero, zero_add, List.zipIdx_map,
    List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro ⟨o, k⟩ _
  simp only [Function.comp_apply, Prod.map, id, getD_map_toModel]

/-- **CertiFRI's reduced opening of level `j` of query `t`, in the field model**: `wsum` over
the opening groups of the level, at the coset point of the level. -/
theorem toModel_queryRos (params : FriParams) (claims : PcsClaims)
    (sched : TensorSchedule GoldilocksExt3) (proof : PcsProof) (t index j : Nat)
    (hj : j ≤ numRounds params (claimShape claims)) :
    GoldilocksExt3.toModel ((queryRos params (claimShape claims) (pcsLevels params claims) sched
        (claimPoints claims) (claimValues claims) proof t index).getD j 0) =
      wsum (sched.openWeights.toList.map GoldilocksExt3.toModel)
        (GoldilocksExt3.toModel (cosetPoint (F := Goldilocks)
          (logMaxHeight params.logBlowup (claimShape claims)) j (index >>> j)))
        ((levelOpenings params.logBlowup (claimShape claims)
          (logMaxHeight params.logBlowup (claimShape claims)) j).map fun o =>
          (GoldilocksExt3.toModel ((claimPoints claims).getD o.pointIdx 0),
            GoldilocksExt3.toModel (tensorColAcc sched.colWeights
              (claimedRow (claimValues claims) o)
              (openedRow (queryRows proof t) o.batch o.matrix))))
    := by
  have hj' : j < numRounds params (claimShape claims) + 1 := by omega
  have hlev : pcsLevels params claims j = levelOpenings params.logBlowup (claimShape claims)
      (logMaxHeight params.logBlowup (claimShape claims)) j := by
    unfold pcsLevels
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
    simp [hj']
  unfold queryRos reducedOpeningsTensor
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_ofFn]
  simp only [hj', ↓reduceDIte, Option.getD_some]
  rw [hlev]
  exact toModel_reducedOpeningTensor sched _ _ (fun o => (claimPoints claims).getD o.pointIdx 0)
    (fun o => claimedRow (claimValues claims) o)
    (fun o => openedRow (queryRows proof t) o.batch o.matrix)

/-! ## The two lists of openings -/

/-- CertiFRI's opening groups of a shape at one query, in `openingRefs` order: log-height, point
and column sum with the column weights `cw`. -/
def certItems (cw : List Fp3Model) (lb : Nat) (shape : ClaimShape)
    (points values : Array GoldilocksExt3) (rows : Array (Array (Array Goldilocks))) :
    List (Nat × Fp3Model × Fp3Model) :=
  (openingRefs lb shape).map fun o =>
    (o.logHeight, GoldilocksExt3.toModel (points.getD o.pointIdx 0),
      colAccModel cw ((claimedRow values o).toList.map GoldilocksExt3.toModel)
        ((openedRow rows o.batch o.matrix).toList.map Goldilocks.toZMod))

/-- The mirror's openings with the point of their slot. -/
def ptItems (zeta z0 : ExtGl) (lb : Nat) (items : List OpenItem) :
    List (Nat × Fp3Model × Fp3Model) :=
  items.map fun i => (i.1, slotPt zeta z0 lb i.1 i.2.1, i.2.2)

/-- **The openings agree**: CertiFRI's opening groups, in order, are the mirror's openings, with
the same log-height and column sum and the point of the opening's slot. -/
def ItemsAgree (cw : List Fp3Model) (lb : Nat) (shape : ClaimShape)
    (points values : Array GoldilocksExt3) (rows : Array (Array (Array Goldilocks)))
    (zeta z0 : ExtGl) (items : List OpenItem) : Prop :=
  certItems cw lb shape points values rows = ptItems zeta z0 lb items

/-- **One level of CertiFRI's claims is the mirror's openings at its height.** -/
theorem levelOpenings_of_itemsAgree {cw : List Fp3Model} {lb : Nat} {shape : ClaimShape}
    {points values : Array GoldilocksExt3} {rows : Array (Array (Array Goldilocks))}
    {zeta z0 : ExtGl} {items : List OpenItem}
    (hag : ItemsAgree cw lb shape points values rows zeta z0 items)
    {n j : Nat} (hle : ∀ i ∈ items, i.1 ≤ n) (hj : j ≤ n) :
    (levelOpenings lb shape n j).map (fun o =>
        (GoldilocksExt3.toModel (points.getD o.pointIdx 0),
          colAccModel cw ((claimedRow values o).toList.map GoldilocksExt3.toModel)
            ((openedRow rows o.batch o.matrix).toList.map Goldilocks.toZMod))) =
      (itemsAt (n - j) items).map fun c => (slotPt zeta z0 lb (n - j) c.1, c.2) := by
  have e1 : (levelOpenings lb shape n j).map (fun o =>
        (GoldilocksExt3.toModel (points.getD o.pointIdx 0),
          colAccModel cw ((claimedRow values o).toList.map GoldilocksExt3.toModel)
            ((openedRow rows o.batch o.matrix).toList.map Goldilocks.toZMod))) =
      ((certItems cw lb shape points values rows).filter fun c => c.1 + j == n).map
        fun c => c.2 := by
    unfold levelOpenings certItems
    rw [List.filter_map, List.map_map]
    rfl
  rw [e1, hag]
  unfold ptItems itemsAt
  rw [List.filter_map, List.map_map, List.map_map]
  have hf : items.filter ((fun c : Nat × Fp3Model × Fp3Model => c.1 + j == n) ∘
      fun i : OpenItem => (i.1, slotPt zeta z0 lb i.1 i.2.1, i.2.2)) =
      items.filter fun i => i.1 == n - j := by
    apply List.filter_congr
    intro i hi
    have := hle i hi
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    omega
  rw [hf]
  apply List.map_congr_left
  intro i hi
  have hi1 : i.1 = n - j := by simpa using (List.mem_filter.mp hi).2
  simp only [Function.comp_apply, hi1]

/-- The mirror's finalized reduced opening as `wsum`. -/
theorem wsum_itemsAt (Wl : List Fp3Model) (x : Fp3Model) (zeta z0 : ExtGl) (lb h : Nat)
    (L : List (Nat × Fp3Model)) :
    wsum Wl x (L.map fun c => (slotPt zeta z0 lb h c.1, c.2)) =
      ((L.zipIdx 0).map fun (o, k) => Wl.getD k 0 * o.2 * (slotPt zeta z0 lb h o.1 - x)⁻¹).sum := by
  unfold wsum
  rw [List.zipIdx_map, List.map_map]
  rfl

theorem openingRefs_go_heights : ∀ (ps : List PointRef) (k v : Nat),
    (openingRefs.go ps k v).map (fun o => (o.logHeight, o.pointIdx)) =
      (ps.zipIdx k).map fun c => (c.1.logHeight, c.2)
  | [], _, _ => rfl
  | p :: ps, k, v => by
    simp only [openingRefs.go, List.map_cons, List.zipIdx_cons, openingRefs_go_heights ps (k + 1)]

/-- Every opening point of a shape is the point of an opening group of its height. -/
theorem exists_openingRef_of_pointRef {lb : Nat} {shape : ClaimShape} {p : PointRef} {k : Nat}
    (h : (p, k) ∈ (pointRefs lb shape).zipIdx) :
    ∃ o ∈ openingRefs lb shape, o.logHeight = p.logHeight ∧ o.pointIdx = k := by
  have hm : (p.logHeight, k) ∈ (openingRefs lb shape).map (fun o => (o.logHeight, o.pointIdx)) := by
    unfold openingRefs
    rw [openingRefs_go_heights]
    exact List.mem_map.mpr ⟨(p, k), h, rfl⟩
  obtain ⟨o, ho, he⟩ := List.mem_map.mp hm
  simp only [Prod.mk.injEq] at he
  exact ⟨o, ho, he.1, he.2⟩

/-! ## One query -/

theorem lrel_finRel_heights {zeta z0 : ExtGl} {lb n idx : Nat} :
    ∀ {xs : List Bucket} {ys : List RollBucket}, LRel (FinRel zeta z0 lb n idx) xs ys →
      ys.map RollBucket.height = xs.map Bucket.height
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨hr, hrs⟩ => by
    simp only [List.map_cons, hr.1, lrel_finRel_heights hrs]

theorem size_queryRos (params : FriParams) (shape : ClaimShape) (levels : Nat → List OpeningRef)
    (sched : TensorSchedule GoldilocksExt3) (points values : Array GoldilocksExt3)
    (proof : PcsProof) (t index : Nat) :
    (queryRos params shape levels sched points values proof t index).size =
      numRounds params shape + 1 := by
  unfold queryRos reducedOpeningsTensor
  exact Array.size_ofFn

/-- **The reduced openings of one query from the agreement of the openings.** Take the mirror's
buckets after the openings `items` of a query (`BucketsOk`), at strictly decreasing heights
between `logBlowup` and the first domain's log-size `n`, the tallest at `n`, finalized at the
query's index (`FinRel`) into `b0` and `roRest`. If CertiFRI's opening groups at the query are the
openings `items` (`ItemsAgree`), with CertiFRI's weights those of the mirror, then `b0` carries
CertiFRI's reduced opening of level `0`, `roRest` the others along the binary schedule
(`RollRel`), and no opening point of CertiFRI's claims is the query's point. -/
theorem rosAgree_core {params : FriParams} {claims : PcsClaims} {proof : PcsProof}
    {sched : TensorSchedule GoldilocksExt3} {t idx : Nat}
    {zeta z0 : ExtGl} {Wl cw : List Fp3Model} {items : List OpenItem} {bs : BucketList}
    {b0 : RollBucket} {roRest : RollBucketList}
    (hn32 : logMaxHeight params.logBlowup (claimShape claims) ≤ 32)
    (hlf : params.logFinalPolyLen = 0)
    (hWl : Wl = sched.openWeights.toList.map GoldilocksExt3.toModel)
    (hcw : cw = sched.colWeights.toList.map GoldilocksExt3.toModel)
    (hB : BucketsOk Wl items bs)
    (hsort : (bucketHeights bs).Pairwise (· > ·))
    (hrange : ∀ h ∈ bucketHeights bs, params.logBlowup ≤ h ∧
      h ≤ logMaxHeight params.logBlowup (claimShape claims))
    (htop : logMaxHeight params.logBlowup (claimShape claims) ∈ bucketHeights bs)
    (hfin : LRel (FinRel zeta z0 params.logBlowup
      (logMaxHeight params.logBlowup (claimShape claims))
      idx) (bucketsToList bs) (b0 :: rollBucketListToList roRest))
    (hag : ItemsAgree cw params.logBlowup (claimShape claims) (claimPoints claims)
      (claimValues claims) (queryRows proof t) zeta z0 items) :
    b0.ro = extGlOf ((queryRos params (claimShape claims) (pcsLevels params claims) sched
      (claimPoints claims) (claimValues claims) proof t idx).getD 0 0) ∧
    RollRel (logMaxHeight params.logBlowup (claimShape claims))
      (List.replicate (numRounds params (claimShape claims)) 1) roRest
      ((queryRos params (claimShape claims) (pcsLevels params claims) sched
        (claimPoints claims) (claimValues claims) proof t idx).toList.drop 1) ∧
    (pointRefs params.logBlowup (claimShape claims)).zipIdx.all (fun (q, pointIdx) =>
      !((claimPoints claims).getD pointIdx 0 -
        cosetPoint (F := Goldilocks) (logMaxHeight params.logBlowup (claimShape claims))
          (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)
          (idx >>> (logMaxHeight params.logBlowup (claimShape claims) - q.logHeight)) == 0))
      = true := by
  set n := logMaxHeight params.logBlowup (claimShape claims) with hn
  set lb := params.logBlowup with hlbdef
  set ros := queryRos params (claimShape claims) (pcsLevels params claims) sched
    (claimPoints claims) (claimValues claims) proof t idx with hros
  have hR : numRounds params (claimShape claims) = n - lb := by
    unfold numRounds FriParams.logFinalHeight
    omega
  have hitemsle : ∀ i ∈ items, i.1 ≤ n := fun i hi => (hrange _ (hB.mem i hi)).2
  have hkey : ∀ h, lb ≤ h → h ≤ n → GoldilocksExt3.toModel (ros.getD (n - h) 0) =
      wsum Wl (queryPt n idx h)
        ((itemsAt h items).map fun c => (slotPt zeta z0 lb h c.1, c.2)) := by
    intro h h1 h2
    rw [hros, toModel_queryRos params claims sched proof t idx (n - h) (by rw [hR]; omega)]
    have hlev := levelOpenings_of_itemsAgree hag hitemsle (j := n - h) (Nat.sub_le _ _)
    rw [show n - (n - h) = h by omega] at hlev
    have hx : GoldilocksExt3.toModel (cosetPoint (F := Goldilocks) n (n - h) (idx >>> (n - h))) =
        queryPt n idx h := toModel_cosetPoint _ _ _
    rw [hx, ← hWl, ← hlev]
    congr 1
    apply List.map_congr_left
    intro o _
    rw [toModel_tensorColAcc, ← hcw]
  have hbucket : ∀ b rb, b ∈ bucketsToList bs → FinRel zeta z0 lb n idx b rb →
      rb.ro = extGlOf (ros.getD (n - b.height) 0) := by
    intro b rb hb hf
    have hr := hrange b.height (List.mem_map_of_mem hb)
    apply eq_extGlOf_of_toFp3 hf.2.1
    rw [finRel_items (hB.each b hb) hf hB.slot, hkey b.height hr.1 hr.2, wsum_itemsAt]
  have hempty : ∀ h, lb ≤ h → h ≤ n → h ∉ bucketHeights bs → ros.getD (n - h) 0 = 0 := by
    intro h h1 h2 hnot
    have hit : itemsAt h items = [] := by
      unfold itemsAt
      rw [List.filter_eq_nil_iff.mpr ?_, List.map_nil]
      intro i hi
      simp only [beq_iff_eq]
      intro he
      exact hnot (he ▸ hB.mem i hi)
    have := hkey h h1 h2
    rw [hit] at this
    simp only [List.map_nil, wsum, List.zipIdx_nil, List.sum_nil] at this
    exact Ix.Cert.MultiStark.goldilocksExt3_toModel_injective
      (this.trans GoldilocksExt3.toModel_zero.symm)
  have hheights := lrel_finRel_heights hfin
  rw [List.map_cons] at hheights
  have hsort' := hsort
  unfold bucketHeights at hsort' htop hrange
  rw [← hheights] at hsort' htop hrange
  rw [List.pairwise_cons] at hsort'
  have hb0h : b0.height = n := by
    have h1 := (hrange b0.height List.mem_cons_self).2
    rcases List.mem_cons.mp htop with h | h
    · exact h.symm
    · obtain ⟨rb, hrb, he⟩ := List.mem_map.mp h
      have := hsort'.1 _ (List.mem_map_of_mem hrb)
      omega
  have hlbn : lb ≤ n := by
    have := (hrange b0.height List.mem_cons_self).1
    omega
  obtain ⟨bfirst, hbf, hfb0⟩ := lrel_exists_of_mem_right hfin b0 List.mem_cons_self
  refine ⟨?_, ?_, ?_⟩
  · rw [hbucket bfirst b0 hbf hfb0, ← hfb0.1, hb0h, Nat.sub_self]
  · rw [hR, toList_drop_one ros 0 (n - lb) (by rw [size_queryRos, hR])]
    have hlist : ((List.range (n - lb)).map fun k => ros.getD (k + 1) 0) =
        (List.range (n - lb)).map fun k => (fun h => ros.getD (n - h) 0) (n - 1 - k) := by
      apply List.map_congr_left
      intro k hk
      have := List.mem_range.mp hk
      simp only
      congr 1
      omega
    rw [hlist]
    apply rollRel_of_heights (fun h => ros.getD (n - h) 0) (n - lb) n roRest (Nat.sub_le _ _)
    · have := hsort'.2
      rwa [List.pairwise_map] at this
    · intro rb hrb
      have h1 := hrange rb.height (List.mem_cons_of_mem _ (List.mem_map_of_mem hrb))
      have h2 := hsort'.1 rb.height (List.mem_map_of_mem hrb)
      omega
    · intro rb hrb
      obtain ⟨b, hb, hf⟩ := lrel_exists_of_mem_right hfin rb (List.mem_cons_of_mem _ hrb)
      rw [hbucket b rb hb hf, hf.1]
    · intro h h1 h2 hne
      apply hempty h (by omega) (by omega)
      unfold bucketHeights
      rw [← hheights]
      intro hm
      rcases List.mem_cons.mp hm with hm | hm
      · omega
      · obtain ⟨rb, hrb, he⟩ := List.mem_map.mp hm
        exact hne rb hrb he
  · rw [List.all_eq_true]
    intro ⟨q, k⟩ hmem
    obtain ⟨o, ho, hoh, hok⟩ := exists_openingRef_of_pointRef hmem
    have hc : (o.logHeight, GoldilocksExt3.toModel ((claimPoints claims).getD o.pointIdx 0),
        colAccModel cw ((claimedRow (claimValues claims) o).toList.map GoldilocksExt3.toModel)
          ((openedRow (queryRows proof t) o.batch o.matrix).toList.map Goldilocks.toZMod)) ∈
        ptItems zeta z0 lb items := by
      rw [← hag]
      exact List.mem_map_of_mem ho
    obtain ⟨i, hi, hie⟩ := List.mem_map.mp hc
    simp only [Prod.mk.injEq] at hie
    obtain ⟨hih, hip, -⟩ := hie
    obtain ⟨b, hb, hbh⟩ := List.mem_map.mp (hB.mem i hi)
    obtain ⟨rb, -, hf⟩ := lrel_exists_of_mem hfin b hb
    have hne := hf.2.2.1 i.2.1 (hB.slot i hi)
    rw [hbh, hip, hih, hok, hoh] at hne
    have hx : GoldilocksExt3.toModel (cosetPoint (F := Goldilocks) n (n - q.logHeight)
        (idx >>> (n - q.logHeight))) = queryPt n idx q.logHeight := toModel_cosetPoint _ _ _
    simp only [Bool.not_eq_true']
    rw [Bool.eq_false_iff]
    intro hbeq
    apply hne
    have := (GoldilocksExt3.beq_iff_toModel _ _).mp hbeq
    rw [GoldilocksExt3.toModel_sub, GoldilocksExt3.toModel_zero, hx] at this
    exact this

/-! ## `MirrorRosAgree` -/

/-- The openings of the mirror's query `t` on the opened rows of its input batches, with the
column weights `cw`. -/
abbrev PcsArgs.queryItemsAt (a : PcsArgs) (cw : List Fp3Model) (boS1 boS2 boQ : BatchMultiOpening)
    (p : U64List3) (t : Nat) : List OpenItem :=
  queryItems cw a.logBlowup a.logDegrees (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
    (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.stage1 a.stage2 a.qOpened a.prepOpt
    a.prepIndices

/-- **The openings agree at every query**: for the opened rows of the mirror's input batches, at
every query whose batch openings the mirror accepts and for any column weights, CertiFRI's opening
groups of the claims are the mirror's openings (`ItemsAgree`). -/
def PcsItemsAgree (a : PcsArgs) (params : FriParams) (claims : PcsClaims) (proof : PcsProof) :
    Prop :=
  ∀ (boS1 boS2 boQ : BatchMultiOpening) (io3 : BatchMultiOpeningList) (p : U64List3),
    a.opening.inputOpenings = .cons boS1 (.cons boS2 (.cons boQ io3)) →
    PrepRows a.prepOpt io3 p →
  ∀ t, t < params.numQueries →
    (queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
      (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
      a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning).ok ≠ 0 →
  ∀ cw : List Fp3Model,
    ItemsAgree cw params.logBlowup (claimShape claims) (claimPoints claims) (claimValues claims)
      (queryRows proof t) a.zeta a.z0 (a.queryItemsAt cw boS1 boS2 boQ p t)

/-- **`MirrorRosAgree` from the agreement of the openings.** For an accepted mirror PCS check
under pinning, CertiFRI parameters with the mirror's `logBlowup` and query count and a constant
final polynomial, claims whose first domain is the mirror's (`logMaxHeight = logGmax`) with the
mirror's log-degrees (`ShapeDegrees`), the runnable `pcsLayoutOk` (the same widest matrix and
largest number of openings at one height, so the same tensor weights), and openings that agree
at every query (`PcsItemsAgree`), `MirrorRosAgree` holds. -/
theorem mirrorRosAgree_of_items {a : PcsArgs} {params : FriParams} {claims : PcsClaims}
    {proof : PcsProof} (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape claims) = a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape claims))
    (hlay : pcsLayoutOk a params claims = true)
    (hitems : PcsItemsAgree a params claims proof) :
    MirrorRosAgree a params claims proof := by
  intro ch hag hw boS1 boS2 boQ io3 p hio hprep t ht hqb hfin b0 roRest hrb
  simp only [pcsLayoutOk, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    beq_iff_eq] at hlay
  obtain ⟨⟨⟨-, -⟩, hW⟩, hO⟩ := hlay
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  set Wl := (extGlListToList a.openWeights).map toF3 with hWldef
  set cw := (extGlListToList a.colWeights).map toF3 with hcwdef
  have hWl : Wl = ch.schedule.openWeights.toList.map GoldilocksExt3.toModel := by
    rw [hWldef, PcsArgs.openWeights, tensorWeights_model _ ch.schedule.openChallenges.toList _
      (map_toF3_of_lrel hag.open_), hw.2, hO]
    rfl
  have hcw : cw = ch.schedule.colWeights.toList.map GoldilocksExt3.toModel := by
    rw [hcwdef, PcsArgs.colWeights, tensorWeights_model _ ch.schedule.colChallenges.toList _
      (map_toF3_of_lrel hag.col), hw.1, hW]
    rfl
  have hsorted := collectHeightsDesc_sorted a.logDegrees .nil a.logBlowup List.Pairwise.nil
  have hinit : BucketsOk Wl [] a.initBuckets :=
    bucketsOk_buildInitBuckets a.openWeights a.heights
      (hsorted.imp fun h => Nat.ne_of_gt h)
  obtain ⟨hB, hheights⟩ := queryBuckets_spec Wl hqb hinit
  generalize hQB : queryBuckets (rowsAt boS1.openedValues t) (rowsAt boS2.openedValues t)
    (rowsAt boQ.openedValues t) (prepRowAt a.prepOpt p t) a.initBuckets a.colWeights a.stage1
    a.stage2 a.qOpened a.prepOpt a.prepIndices a.logDegrees a.logBlowup a.pinning = qb
    at hqb hfin hrb hB hheights
  rw [show a.heightInfos = buildHeightInfos a.heights a.logBlowup a.zeta from rfl] at hfin hrb
  rw [show bucketHeights a.initBuckets = natListToList a.heights from
    bucketHeights_buildInitBuckets _ _] at hheights
  have hlenIdx : bitListListLen a.indices = a.numQueries :=
    bitListListLen_sampleQueryIndices _ _ _
  have hidxLen : ch.indices.toList.length = a.numQueries := by
    rw [← hag.indices.length_eq]
    exact (len_bitListListToList _).trans hlenIdx
  have hbits : bitsAt a.indices t =
      bitsOfNat a.logGmax (ch.indices.getD t 0 >>> (a.logGmax - a.logGmax)) := by
    rw [bitsAt_eq_bitsOfNat (lg := a.logGmax) a.indices ch.indices.toList hag.indices hag.valid t
      (by omega), Nat.sub_self, Nat.shiftRight_zero]
    congr 1
    rw [Array.getD_eq_getD_getElem?, List.getD_eq_getElem?_getD, Array.getElem?_toList]
  rw [hbits, hpin] at hfin hrb
  have hmemH : ∀ h ∈ natListToList a.heights, ∃ ld ∈ natListToList a.logDegrees,
      h = ld + a.logBlowup := by
    intro h hh
    rcases mem_collectHeightsDesc_inv a.logDegrees .nil a.logBlowup h hh with hh | hh
    · simp [natListToList] at hh
    · exact hh
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hle : ∀ h ∈ natListToList a.heights, h ≤ a.logGmax := by
    intro h hh
    obtain ⟨ld, hld, rfl⟩ := hmemH h hh
    rw [← hn, hmaxeq, hlb]
    exact le_foldr_max_of_mem (List.mem_map_of_mem hld)
  have hfr := finalizeBuckets_spec a.zeta a.z0 a.logBlowup a.logGmax (ch.indices.getD t 0)
    (by omega) a.heights _ a.logGmax hheights hsorted hle le_rfl hfin
  rw [hrb] at hfr
  have hne : natListToList a.logDegrees ≠ [] := by
    intro h0
    have hh0 : natListToList a.heights = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro h hh
      obtain ⟨ld, hld, -⟩ := hmemH h hh
      rw [h0] at hld
      cases hld
    rw [hh0] at hheights
    have hbl := hfr.length_eq
    unfold bucketHeights at hheights
    rw [List.map_eq_nil_iff] at hheights
    rw [hheights] at hbl
    simp [rollBucketListToList] at hbl
  have htop : logMaxHeight params.logBlowup (claimShape claims) ∈
      bucketHeights qb.buckets := by
    rw [hheights, hmaxeq, hlb]
    obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp
      (foldr_max_mem _ (by simpa using hne) :
        ((natListToList a.logDegrees).map (· + a.logBlowup)).foldr max 0 ∈
          (natListToList a.logDegrees).map (· + a.logBlowup))
    rw [← hyeq]
    exact (mem_collectHeightsDesc a.logDegrees .nil a.logBlowup).2 y hy
  have hrange : ∀ h ∈ bucketHeights qb.buckets, params.logBlowup ≤ h ∧
        h ≤ logMaxHeight params.logBlowup (claimShape claims) := by
    intro h hh
    rw [hheights] at hh
    refine ⟨?_, by rw [hn]; exact hle h hh⟩
    obtain ⟨ld, -, rfl⟩ := hmemH h hh
    omega
  have hag' := hitems boS1 boS2 boQ io3 p hio hprep t ht (by rw [hQB]; exact hqb) cw
  rw [← hn, ← hlb] at hfr
  have hsorted' : (bucketHeights qb.buckets).Pairwise (· > ·) := by
    rw [hheights]; exact hsorted
  have hcore := rosAgree_core (sched := ch.schedule) (idx := ch.indices.getD t 0)
    (by omega) hlf hWl hcw hB hsorted' hrange htop hfr hag'
  obtain ⟨h1, h2, h3⟩ := hcore
  refine ⟨h1, ?_, h3⟩
  rw [← hn]
  exact h2

end WireBridge
