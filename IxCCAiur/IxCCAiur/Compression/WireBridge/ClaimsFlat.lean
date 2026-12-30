import IxCCAiur.Compression.WireBridge.RosAgree

/-! # CertiFRI's opening groups of nested claims (`WireBridge.ClaimsFlat`)

CertiFRI's verifier reads nested claims through their shape and two flat arrays: `openingRefs`
walks the opening points of the shape (`pointRefs`) and gives each the position of its point in
`claimPoints` and the start of its values in `claimValues`. `claimsPts` lists the opening points
of the nested claims directly, batch by batch, matrix by matrix, point by point, with the point
reference, the point and its claimed values.

`certItems_eq`: when every point of a matrix has as many values as the first (`widthsUniform`),
CertiFRI's opening groups at a query (`certItems`) are read off `claimsPts`: the opening point is
the entry's point and the claimed row its values.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-- One opening point of nested claims: its reference, the point and its claimed values. -/
abbrev PtEntry := PointRef × GoldilocksExt3 × Array GoldilocksExt3

/-- The opening points of the matrices `ms` of batch `b`, the first at position `mi`. -/
def batchPts (lb b : Nat) : Nat → List (MatrixOpening GoldilocksExt3) → List PtEntry
  | _, [] => []
  | mi, m :: ms =>
    m.points.toList.map (fun pt =>
      ((⟨b, mi, m.logDegree + lb, claimedWidth m⟩ : PointRef), pt.point, pt.values)) ++
      batchPts lb b (mi + 1) ms

/-- The opening points of the batches `cs`, the first at position `b`. -/
def claimsPts (lb : Nat) : Nat → List (CommitmentOpening GoldilocksExt3 Digest) → List PtEntry
  | _, [] => []
  | b, c :: cs => batchPts lb b 0 c.matrices.toList ++ claimsPts lb (b + 1) cs

/-! ## The shape, the points and the values -/

theorem pointRefs_batch (lb b : Nat) : ∀ (mi : Nat) (ms : List (MatrixOpening GoldilocksExt3)),
    ((ms.map fun m =>
        (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)).zipIdx mi).flatMap
      (fun (m, matrix) => List.replicate m.numPoints
        (⟨b, matrix, m.logDegree + lb, m.width⟩ : PointRef)) =
      (batchPts lb b mi ms).map (·.1)
  | _, [] => rfl
  | mi, m :: ms => by
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, pointRefs_batch lb b (mi + 1) ms,
      batchPts, List.map_append, List.map_map]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp

theorem pointRefs_claims (lb : Nat) :
    ∀ (b : Nat) (cs : List (CommitmentOpening GoldilocksExt3 Digest)),
    ((cs.map fun c => c.matrices.toList.map fun m =>
        (⟨m.logDegree, claimedWidth m, m.points.size⟩ : MatrixShape)).zipIdx b).flatMap
      (fun (mats, batch) => mats.zipIdx.flatMap fun (m, matrix) =>
        List.replicate m.numPoints (⟨batch, matrix, m.logDegree + lb, m.width⟩ : PointRef)) =
      (claimsPts lb b cs).map (·.1)
  | _, [] => rfl
  | b, c :: cs => by
    rw [List.map_cons, List.zipIdx_cons, List.flatMap_cons, pointRefs_claims lb (b + 1) cs,
      claimsPts, List.map_append]
    congr 1
    exact pointRefs_batch lb b 0 c.matrices.toList

/-- **The opening points of the shape of nested claims.** -/
theorem pointRefs_claimShape (lb : Nat) (claims : PcsClaims) :
    pointRefs lb (claimShape claims) = (claimsPts lb 0 claims.toList).map (·.1) := by
  unfold pointRefs claimShape
  exact pointRefs_claims lb 0 claims.toList

theorem claimPoints_claims (lb : Nat) :
    ∀ (b : Nat) (cs : List (CommitmentOpening GoldilocksExt3 Digest)),
    (cs.flatMap fun c => c.matrices.toList.flatMap fun m => m.points.toList.map (·.point)) =
      (claimsPts lb b cs).map (·.2.1)
  | _, [] => rfl
  | b, c :: cs => by
    rw [List.flatMap_cons, claimPoints_claims lb (b + 1) cs, claimsPts, List.map_append]
    congr 1
    have : ∀ (mi : Nat) (ms : List (MatrixOpening GoldilocksExt3)),
        (ms.flatMap fun m => m.points.toList.map (·.point)) =
          (batchPts lb b mi ms).map (·.2.1) := by
      intro mi ms
      induction ms generalizing mi with
      | nil => rfl
      | cons m ms ih =>
        rw [List.flatMap_cons, ih (mi + 1), batchPts, List.map_append, List.map_map]
        rfl
    exact this 0 _

/-- **The opening points of nested claims.** -/
theorem claimPoints_toList (lb : Nat) (claims : PcsClaims) :
    (claimPoints claims).toList = (claimsPts lb 0 claims.toList).map (·.2.1) := by
  unfold claimPoints
  rw [List.toList_toArray]
  exact claimPoints_claims lb 0 claims.toList

theorem claimValues_claims (lb : Nat) :
    ∀ (b : Nat) (cs : List (CommitmentOpening GoldilocksExt3 Digest)),
    (cs.flatMap fun c => c.matrices.toList.flatMap fun m =>
        m.points.toList.flatMap (·.values.toList)) =
      (claimsPts lb b cs).flatMap (·.2.2.toList)
  | _, [] => rfl
  | b, c :: cs => by
    rw [List.flatMap_cons, claimValues_claims lb (b + 1) cs, claimsPts, List.flatMap_append]
    congr 1
    have : ∀ (mi : Nat) (ms : List (MatrixOpening GoldilocksExt3)),
        (ms.flatMap fun m => m.points.toList.flatMap (·.values.toList)) =
          (batchPts lb b mi ms).flatMap (·.2.2.toList) := by
      intro mi ms
      induction ms generalizing mi with
      | nil => rfl
      | cons m ms ih =>
        rw [List.flatMap_cons, ih (mi + 1), batchPts, List.flatMap_append, List.flatMap_map]
    exact this 0 _

/-- **The claimed values of nested claims.** -/
theorem claimValues_toList (lb : Nat) (claims : PcsClaims) :
    (claimValues claims).toList = (claimsPts lb 0 claims.toList).flatMap (·.2.2.toList) := by
  unfold claimValues
  rw [List.toList_toArray]
  exact claimValues_claims lb 0 claims.toList

/-- Under `widthsUniform`, every opening point has as many values as its matrix's width. -/
theorem width_claimsPts {lb : Nat} {claims : PcsClaims} (hw : widthsUniform claims = true) :
    ∀ e ∈ claimsPts lb 0 claims.toList, e.2.2.size = e.1.width := by
  unfold widthsUniform at hw
  rw [Array.all_eq_true_iff_forall_mem] at hw
  have hb : ∀ (mi : Nat) (ms : List (MatrixOpening GoldilocksExt3)) (b : Nat),
      (∀ m ∈ ms, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      ∀ e ∈ batchPts lb b mi ms, e.2.2.size = e.1.width := by
    intro mi ms b h
    induction ms generalizing mi with
    | nil => intro e he; cases he
    | cons m ms ih =>
      intro e he
      rw [batchPts, List.mem_append] at he
      rcases he with he | he
      · obtain ⟨pt, hpt, rfl⟩ := List.mem_map.mp he
        exact h m List.mem_cons_self pt hpt
      · exact ih (mi + 1) (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) e he
  have hc : ∀ (b : Nat) (cs : List (CommitmentOpening GoldilocksExt3 Digest)),
      (∀ c ∈ cs, ∀ m ∈ c.matrices.toList, ∀ p ∈ m.points.toList, p.values.size = claimedWidth m) →
      ∀ e ∈ claimsPts lb b cs, e.2.2.size = e.1.width := by
    intro b cs h
    induction cs generalizing b with
    | nil => intro e he; cases he
    | cons c cs ih =>
      intro e he
      rw [claimsPts, List.mem_append] at he
      rcases he with he | he
      · exact hb 0 _ b (h c List.mem_cons_self) e he
      · exact ih (b + 1) (fun c' hc' => h c' (List.mem_cons_of_mem _ hc')) e he
  refine hc 0 claims.toList ?_
  intro c hc m hm p hp
  have h1 := hw c (Array.mem_toList_iff.mp hc)
  rw [Array.all_eq_true_iff_forall_mem] at h1
  have h2 := h1 m (Array.mem_toList_iff.mp hm)
  rw [Array.all_eq_true_iff_forall_mem] at h2
  exact beq_iff_eq.mp (h2 p (Array.mem_toList_iff.mp hp))

/-! ## The opening groups -/

theorem claimedRow_of_drop {values : Array GoldilocksExt3} {arr : Array GoldilocksExt3}
    {rest : List GoldilocksExt3} {o : OpeningRef} (hw : o.width = arr.size)
    (h : values.toList.drop o.valueStart = arr.toList ++ rest) :
    claimedRow values o = arr := by
  unfold claimedRow
  apply Array.ext
  · simp [hw]
  · intro c h1 h2
    rw [Array.getElem_ofFn, Array.getD_eq_getD_getElem?, ← Array.getElem?_toList]
    have e1 : values.toList[o.valueStart + c]? = (values.toList.drop o.valueStart)[c]? := by
      rw [List.getElem?_drop]
    rw [e1, h, List.getElem?_append_left (by simpa using h2), Array.getElem?_toList,
      Array.getElem?_eq_getElem h2, Option.getD_some]

theorem openingRefs_go_pts :
    ∀ (es : List PtEntry) (k v : Nat) (points values : Array GoldilocksExt3)
    (rp rv : List GoldilocksExt3),
    points.toList.drop k = es.map (·.2.1) ++ rp →
    values.toList.drop v = es.flatMap (·.2.2.toList) ++ rv →
    (∀ e ∈ es, e.2.2.size = e.1.width) →
    (openingRefs.go (es.map (·.1)) k v).map (fun o =>
        (o.batch, o.matrix, o.logHeight, points.getD o.pointIdx 0, claimedRow values o)) =
      es.map fun e => (e.1.batch, e.1.matrix, e.1.logHeight, e.2.1, e.2.2)
  | [], _, _, _, _, _, _, _, _, _ => rfl
  | e :: es, k, v, points, values, rp, rv, hp, hv, hw => by
    rw [List.map_cons, openingRefs.go, List.map_cons, List.map_cons]
    have hp' : points.toList.drop k = e.2.1 :: (es.map (·.2.1) ++ rp) := by
      rw [hp]; rfl
    obtain ⟨hpk, hpr⟩ := drop_eq_cons 0 hp'
    have hwe := hw e List.mem_cons_self
    have hv' : values.toList.drop v = e.2.2.toList ++ (es.flatMap (·.2.2.toList) ++ rv) := by
      rw [hv, List.flatMap_cons, List.append_assoc]
    have hcr : claimedRow values ⟨e.1.batch, e.1.matrix, e.1.logHeight, e.1.width, k, v⟩ = e.2.2 :=
      claimedRow_of_drop hwe.symm hv'
    have hv'' : values.toList.drop (v + e.1.width) = es.flatMap (·.2.2.toList) ++ rv := by
      rw [← List.drop_drop, hv', ← hwe, ← Array.length_toList, List.drop_left]
    have hpg : points.getD k 0 = e.2.1 := by
      rw [Array.getD_eq_getD_getElem?, ← Array.getElem?_toList, ← List.getD_eq_getElem?_getD]
      exact hpk
    rw [openingRefs_go_pts es (k + 1) (v + e.1.width) points values rp rv hpr hv''
      (fun e' he' => hw e' (List.mem_cons_of_mem _ he'))]
    simp only [hpg, hcr]

/-- **CertiFRI's opening groups of nested claims at one query.** -/
theorem certItems_eq (cw : List Fp3Model) (lb : Nat) (claims : PcsClaims)
    (rows : Array (Array (Array Goldilocks))) (hw : widthsUniform claims = true) :
    certItems cw lb (claimShape claims) (claimPoints claims) (claimValues claims) rows =
      (claimsPts lb 0 claims.toList).map fun e =>
        (e.1.logHeight, GoldilocksExt3.toModel e.2.1,
          colAccModel cw (e.2.2.toList.map GoldilocksExt3.toModel)
            ((openedRow rows e.1.batch e.1.matrix).toList.map Goldilocks.toZMod)) := by
  have hgo := openingRefs_go_pts (claimsPts lb 0 claims.toList) 0 0 (claimPoints claims)
    (claimValues claims) [] [] (by rw [List.drop_zero, List.append_nil, claimPoints_toList lb])
    (by rw [List.drop_zero, List.append_nil, claimValues_toList lb]) (width_claimsPts hw)
  have e1 : certItems cw lb (claimShape claims) (claimPoints claims) (claimValues claims) rows =
      ((openingRefs.go ((claimsPts lb 0 claims.toList).map (·.1)) 0 0).map (fun o =>
        (o.batch, o.matrix, o.logHeight, (claimPoints claims).getD o.pointIdx 0,
          claimedRow (claimValues claims) o))).map fun q =>
        (q.2.2.1, GoldilocksExt3.toModel q.2.2.2.1,
          colAccModel cw (q.2.2.2.2.toList.map GoldilocksExt3.toModel)
            ((openedRow rows q.1 q.2.1).toList.map Goldilocks.toZMod)) := by
    unfold certItems openingRefs
    rw [pointRefs_claimShape, List.map_map]
    rfl
  rw [e1, hgo, List.map_map]
  rfl

end WireBridge
