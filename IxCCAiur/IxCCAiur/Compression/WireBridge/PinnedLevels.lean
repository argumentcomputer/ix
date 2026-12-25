import IxCCAiur.Compression.WireBridge.ClaimsFlat

/-! # The openings agree batch by batch (`WireBridge.PinnedLevels`)

`ItemsAgree` compares CertiFRI's opening groups of nested claims (`claimsPts`, by
`certItems_eq`) with the mirror's openings of one query (`queryItems`). Both are concatenations
over the batches: the main trace, the lookup trace, the quotient and the fixed traces. Batch by
batch the comparison splits in two:

* `ClaimRoundAgree`: the mirror's round and CertiFRI's matrices of the batch, matrix by matrix,
  have the same log-degree, and every opened point of the mirror (its slot `s` and claimed values
  `pz`) is the point of CertiFRI's matrix at the same position, with the claimed values of `pz`
  and the point of slot `s`;
* `RowsAgree`: the mirror's opened row of every matrix is CertiFRI's at the query.

`itemsAgree_of_rounds` concludes `ItemsAgree` from the two for every batch, the fixed round
taking the log-degrees of the positions with a fixed index (`prepLds`).
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-- The claims of one mirror round against CertiFRI's matrices of one batch: matrix by matrix,
the log-degree, and point by point the claimed values and the point of the slot. -/
def ClaimRoundAgree (zeta z0 : ExtGl) (lb : Nat) :
    NatList → OpenedRound → List (MatrixOpening GoldilocksExt3) → Prop
  | .nil, .nil, [] => True
  | .cons ld lds, .cons mat mats, m :: ms =>
    m.logDegree = ld ∧
      LRel (fun (q : ExtGlList × Nat) (pt : PointOpening GoldilocksExt3) =>
          (extGlListToList q.1).map toF3 = pt.values.toList.map GoldilocksExt3.toModel ∧
            GoldilocksExt3.toModel pt.point = slotPt zeta z0 lb (ld + lb) q.2)
        ((extGlListListToList mat).zipIdx) m.points.toList ∧
      ClaimRoundAgree zeta z0 lb lds mats ms
  | _, _, _ => False

/-- The opened rows of one mirror round against CertiFRI's rows of batch `b` at a query, matrix by
matrix from position `mi`. -/
def RowsAgree (rows : Array (Array (Array Goldilocks))) (b : Nat) :
    Nat → NatList → U64ListList → Prop
  | _, .nil, .nil => True
  | mi, .cons _ lds, .cons px pxs =>
    laneModel px = (openedRow rows b mi).toList.map Goldilocks.toZMod ∧
      RowsAgree rows b (mi + 1) lds pxs
  | _, _, _ => False

/-- CertiFRI's opening point, as `certItems` reads it. -/
abbrev certItem (cw : List Fp3Model) (rows : Array (Array (Array Goldilocks))) (e : PtEntry) :
    Nat × Fp3Model × Fp3Model :=
  (e.1.logHeight, GoldilocksExt3.toModel e.2.1,
    colAccModel cw (e.2.2.toList.map GoldilocksExt3.toModel)
      ((openedRow rows e.1.batch e.1.matrix).toList.map Goldilocks.toZMod))

/-- The mirror's opening, as `ptItems` reads it. -/
abbrev ptItem (zeta z0 : ExtGl) (lb : Nat) (i : OpenItem) : Nat × Fp3Model × Fp3Model :=
  (i.1, slotPt zeta z0 lb i.1 i.2.1, i.2.2)

theorem map_eq_of_lrel {α β γ : Type} {R : α → β → Prop} {f : α → γ} {g : β → γ}
    (hfg : ∀ x y, R x y → f x = g y) :
    ∀ {xs : List α} {ys : List β}, LRel R xs ys → xs.map f = ys.map g
  | [], [], _ => rfl
  | _ :: _, _ :: _, ⟨h, hs⟩ => by
    rw [List.map_cons, List.map_cons, hfg _ _ h, map_eq_of_lrel hfg hs]

/-- **One batch.** -/
theorem batchPts_items (cw : List Fp3Model) (zeta z0 : ExtGl) (lb b : Nat)
    (rows : Array (Array (Array Goldilocks))) :
    ∀ (mi : Nat) (lds : NatList) (pxs : U64ListList) (round : OpenedRound)
      (ms : List (MatrixOpening GoldilocksExt3)),
      ClaimRoundAgree zeta z0 lb lds round ms → RowsAgree rows b mi lds pxs →
      (batchPts lb b mi ms).map (certItem cw rows) =
        (roundItems cw lb lds pxs round).map (ptItem zeta z0 lb)
  | _, .nil, .nil, .nil, [], _, _ => rfl
  | mi, .cons ld lds, .cons px pxs, .cons mat mats, m :: ms, ⟨hld, hpts, hc⟩, ⟨hrow, hr⟩ => by
    rw [batchPts, roundItems, List.map_append, List.map_append,
      batchPts_items cw zeta z0 lb b rows (mi + 1) lds pxs mats ms hc hr]
    congr 1
    rw [List.map_map, matItems, List.map_map]
    symm
    refine map_eq_of_lrel ?_ hpts
    intro q pt ⟨hv, hp⟩
    simp only [Function.comp_apply, certItem, ptItem, hld, hp, hv, hrow]
  | _, .nil, .nil, .cons _ _, _, h, _ => absurd h id
  | _, .nil, .nil, .nil, _ :: _, h, _ => absurd h id
  | _, .nil, .cons _ _, _, _, _, h => absurd h id
  | _, .cons _ _, .nil, _, _, _, h => absurd h id
  | _, .cons _ _, .cons _ _, .nil, _, h, _ => absurd h id
  | _, .cons _ _, .cons _ _, .cons _ _, [], h, _ => absurd h id

/-! ## The fixed round -/

/-- The log-degrees of the positions with a fixed index. -/
def prepLds : NatList → OptIdxList → NatList
  | .cons _ lds, .cons .noIdx pis => prepLds lds pis
  | .cons ld lds, .cons (.someIdx _) pis => .cons ld (prepLds lds pis)
  | _, _ => .nil

theorem prepItems_eq (cw : List Fp3Model) (lb : Nat) :
    ∀ (lds : NatList) (pis : OptIdxList) (pxs : U64ListList) (round : OpenedRound),
      prepItems cw lb lds pis pxs round = roundItems cw lb (prepLds lds pis) pxs round
  | .nil, _, _, _ => by simp [prepItems, prepLds, roundItems]
  | .cons _ _, .nil, _, _ => by simp [prepItems, prepLds, roundItems]
  | .cons _ lds, .cons .noIdx pis, pxs, round => by
    simp only [prepItems, prepLds]
    exact prepItems_eq cw lb lds pis pxs round
  | .cons ld lds, .cons (.someIdx _) pis, .nil, round => by
    cases round <;> simp [prepItems, prepLds, roundItems]
  | .cons ld lds, .cons (.someIdx _) pis, .cons px pxs, .nil => by
    simp [prepItems, prepLds, roundItems]
  | .cons ld lds, .cons (.someIdx _) pis, .cons px pxs, .cons mat round => by
    simp only [prepItems, prepLds, roundItems]
    rw [prepItems_eq cw lb lds pis pxs round]

/-! ## The four batches -/

/-- **The openings agree from the four batches.** For nested claims with uniform widths whose
batches are `c1`, `c2`, `c3` and, with a fixed round, `c4`: if every mirror round agrees with its
batch on the claims and on the rows, CertiFRI's opening groups at the query are the mirror's
openings. -/
theorem itemsAgree_of_rounds (cw : List Fp3Model) (zeta z0 : ExtGl) (lb : Nat)
    {claims : PcsClaims} {rows : Array (Array (Array Goldilocks))}
    (hw : widthsUniform claims = true)
    {c1 c2 c3 : CommitmentOpening GoldilocksExt3 Digest}
    {cP : List (CommitmentOpening GoldilocksExt3 Digest)}
    (hcl : claims.toList = [c1, c2, c3] ++ cP)
    {lds : NatList} {rowsS1 rowsS2 rowsQ rowsP : U64ListList}
    {stage1 stage2 qOpened : OpenedRound} {prepOpt : PreprocessedOpt} {pis : OptIdxList}
    (h1 : ClaimRoundAgree zeta z0 lb lds stage1 c1.matrices.toList)
    (r1 : RowsAgree rows 0 0 lds rowsS1)
    (h2 : ClaimRoundAgree zeta z0 lb lds stage2 c2.matrices.toList)
    (r2 : RowsAgree rows 1 0 lds rowsS2)
    (h3 : ClaimRoundAgree zeta z0 lb lds qOpened c3.matrices.toList)
    (r3 : RowsAgree rows 2 0 lds rowsQ)
    (hP : match prepOpt with
      | .noPreprocessed => cP = []
      | .somePreprocessed round => ∃ c4, cP = [c4] ∧
          ClaimRoundAgree zeta z0 lb (prepLds lds pis) round c4.matrices.toList ∧
          RowsAgree rows 3 0 (prepLds lds pis) rowsP) :
    ItemsAgree cw lb (claimShape claims) (claimPoints claims) (claimValues claims) rows zeta z0
      (queryItems cw lb lds rowsS1 rowsS2 rowsQ rowsP stage1 stage2 qOpened prepOpt pis) := by
  unfold ItemsAgree ptItems
  rw [certItems_eq cw lb claims rows hw, hcl]
  have e1 := batchPts_items cw zeta z0 lb 0 rows 0 lds rowsS1 stage1 _ h1 r1
  have e2 := batchPts_items cw zeta z0 lb 1 rows 0 lds rowsS2 stage2 _ h2 r2
  have e3 := batchPts_items cw zeta z0 lb 2 rows 0 lds rowsQ qOpened _ h3 r3
  have eP : (claimsPts lb 3 cP).map (certItem cw rows) =
      (prepOptItems cw lb lds pis rowsP prepOpt).map (ptItem zeta z0 lb) := by
    cases prepOpt with
    | noPreprocessed =>
      simp only at hP
      rw [hP]
      rfl
    | somePreprocessed round =>
      obtain ⟨c4, hc4, hc, hr⟩ := hP
      rw [hc4]
      simp only [claimsPts, prepOptItems, List.append_nil, prepItems_eq]
      exact batchPts_items cw zeta z0 lb 3 rows 0 _ rowsP round _ hc hr
  simp only [List.cons_append, List.nil_append, claimsPts, queryItems, List.map_append]
  rw [e1, e2, e3, eP, List.append_assoc, List.append_assoc]

end WireBridge
