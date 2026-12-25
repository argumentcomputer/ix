import IxCCAiur.Compression.WireBridge.PinnedRos

/-! # The main batch under pinning (`WireBridge.PinnedStage1`)

`Stage1ClaimsRel` asks that the mirror's stage-1 round be, matrix by matrix, the proof's two
stage-1 rows followed by the main pins of the active circuit. Under pinning the mirror builds its
stage-1 round with `appendPinRows` from the proof's stage-1 round and the main parts of the pins
(`splitPins`, `pinnedOpenings_stage1`), so `Stage1ClaimsRel` follows from the stage-1 round of the
proof (`RoundRel`, from `ShardRel`) and the agreement of the main parts of the pins with
CertiFRI's (`stage1ClaimsRel_of_mains`).

Without a fixed commitment and without a fixed round, `FixedClaimsRel` holds
(`fixedClaimsRel_none`). `stage1ClaimsRel_nil` and `fixedClaimsRel_none` are also instances of
the two relations.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

theorem appendPinRows_ok01 : ∀ (round : OpenedRound) (pins : ExtGlListList),
    (appendPinRows round pins).ok = 0 ∨ (appendPinRows round pins).ok = 1
  | .nil, .nil => Or.inr rfl
  | .nil, .cons _ _ => Or.inl rfl
  | .cons mat rest, pins => by
    unfold appendPinRows
    split
    · exact appendPinRows_ok01 rest _
    · exact Or.inl rfl

/-- **The mirror's stage-1 round under pinning** is `appendPinRows` of the proof's stage-1 round
and the main parts of the pins, and that append accepts. -/
theorem pinnedOpenings_stage1 {z0 : ExtGl} {lds : NatList} {lb : Nat} {acirc : SysCircuitList}
    {aprep : OptIdxList} {pins : ExtGlListList} {stage1 : OpenedRound} {prepOpt : PreprocessedOpt}
    (h : (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).ok = 1) :
    (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).stage1 =
        (appendPinRows stage1 (splitPins acirc aprep pins).mains).round ∧
      (appendPinRows stage1 (splitPins acirc aprep pins).mains).ok = 1 := by
  unfold pinnedOpenings at h ⊢
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at h ⊢
  split at h
  · cases h
  rename_i hz
  rw [ite_eq_right hz]
  split at h
  · cases h
  rename_i hsp
  rw [ite_eq_right hsp]
  split at h
  · cases h
  rename_i ha
  rw [ite_eq_right ha]
  have ha1 : (appendPinRows stage1 (splitPins acirc aprep pins).mains).ok ≠ 0 := by
    simpa using ha
  cases prepOpt with
  | noPreprocessed =>
    cases hf : (splitPins acirc aprep pins).fixeds with
    | nil => exact ⟨by simp, by
        rcases appendPinRows_ok01 stage1 (splitPins acirc aprep pins).mains with h0 | h1
        · exact absurd h0 ha1
        · exact h1⟩
    | cons _ _ => simp [hf] at h
  | somePreprocessed r =>
    simp only at h ⊢
    split at h
    · cases h
    rename_i hp
    rw [ite_eq_right hp]
    refine ⟨rfl, ?_⟩
    rcases appendPinRows_ok01 stage1 (splitPins acirc aprep pins).mains with h0 | h1
    · exact absurd h0 ha1
    · exact h1

/-- **`appendPinRows` appends each pin row to its matrix**, against related rows and pins. -/
theorem appendPinRows_rel : ∀ (round : OpenedRound) (pins : ExtGlListList)
    (R : List (Array (Array GoldilocksExt3))) (Pn : List (Array GoldilocksExt3)),
    (appendPinRows round pins).ok = 1 →
    LRel ExtListListRel (openedRoundToList round) R →
    LRel ExtListRel (extGlListListToList pins) Pn →
    LRel ExtListListRel (openedRoundToList (appendPinRows round pins).round)
      (List.zipWith (fun r p => r.push p) R Pn)
  | .nil, .nil, [], [], _, _, _ => trivial
  | .nil, .cons _ _, _, _, h, _, _ => by simp [appendPinRows] at h
  | .nil, .nil, _ :: _, _, _, hR, _ => absurd hR id
  | .nil, .nil, [], _ :: _, _, _, hP => absurd hP id
  | .cons mat rest, .nil, _, _, h, _, _ => by
    simp [appendPinRows] at h
  | .cons .nil rest, .cons _ _, _, _, h, _, _ => by
    simp [appendPinRows] at h
  | .cons (.cons _ .nil) rest, .cons _ _, _, _, h, _, _ => by
    simp [appendPinRows] at h
  | .cons (.cons _ (.cons _ (.cons _ _))) rest, .cons _ _, _, _, h, _, _ => by
    simp [appendPinRows] at h
  | .cons (.cons r0 (.cons r1 .nil)) rest, .cons pin pinsRest, Rm :: Rs, p :: Ps, h, hR, hP => by
    simp only [appendPinRows] at h ⊢
    simp only [openedRoundToList] at hR ⊢
    obtain ⟨hm, hRs⟩ := hR
    obtain ⟨hp, hPs⟩ := hP
    refine ⟨?_, appendPinRows_rel rest pinsRest Rs Ps h hRs hPs⟩
    unfold ExtListListRel at hm ⊢
    rw [Array.toList_push]
    simp only [extGlListListToList] at hm ⊢
    cases hRm : Rm.toList with
    | nil => rw [hRm] at hm; exact absurd hm id
    | cons a0 t0 =>
      cases t0 with
      | nil => rw [hRm] at hm; exact absurd hm.2 id
      | cons a1 t1 =>
        cases t1 with
        | cons _ _ => rw [hRm] at hm; exact absurd hm.2.2 id
        | nil =>
          rw [hRm] at hm
          exact ⟨hm.1, hm.2.1, hp, trivial⟩
  | .cons (.cons _ (.cons _ .nil)) _, .cons _ _, [], _, _, hR, _ => absurd hR id
  | .cons (.cons _ (.cons _ .nil)) _, .cons _ _, _ :: _, [], _, _, hP => absurd hP id

theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun x => f (g x) (h x)
  | [] => rfl
  | x :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map f g h l]

/-- The main parts of the pins of the active circuits, as CertiFRI's pinned claims take them. -/
def mainPinsList (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pins : Array (Array GoldilocksExt3)) : List (Array GoldilocksExt3) :=
  (activeIndices P.active).zipIdx.map fun x =>
    (pins.getD x.2 #[]).extract (pinnedFixedWidth sys x.1) (pins.getD x.2 #[]).size

/-- **`Stage1ClaimsRel` from the main pins.** The mirror's stage-1 round built by
`appendPinRows` from a round related to the proof's stage-1 openings (one per active circuit) and
main pins related to CertiFRI's (`mainPinsList`) is related to the pinned rows. -/
theorem stage1ClaimsRel_of_mains {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {pins : Array (Array GoldilocksExt3)} {s1 : OpenedRound} {mains : ExtGlListList}
    (hok : (appendPinRows s1 mains).ok = 1) (hR : RoundRel s1 P.stage1Opened)
    (hsz : (activeIndices P.active).length = P.stage1Opened.size)
    (hm : LRel ExtListRel (extGlListListToList mains) (mainPinsList sys P pins)) :
    Stage1ClaimsRel (appendPinRows s1 mains).round sys P pins := by
  have h := appendPinRows_rel s1 mains P.stage1Opened.toList _ hok hR hm
  rw [← zipIdx_map_getD _ P.stage1Opened #[] hsz, mainPinsList, zipWith_map_map] at h
  exact h

/-- `Stage1ClaimsRel` with no active circuit and an empty round. -/
theorem stage1ClaimsRel_nil (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pins : Array (Array GoldilocksExt3)) (h : activeIndices P.active = []) :
    Stage1ClaimsRel .nil sys P pins := by
  unfold Stage1ClaimsRel
  rw [h]
  trivial

/-- **No fixed batch**: without a fixed commitment the pinned claims have three batches, so
`FixedClaimsRel` holds without a fixed round. -/
theorem fixedClaimsRel_none {sys : System Goldilocks Digest} (P : Wire.ShardProof)
    (ζ z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) (lds : NatList)
    (pis : OptIdxList) (h : sys.preprocessedCommit = none) :
    FixedClaimsRel lds pis ζ z0 ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3)
      .noPreprocessed := by
  show (openingClaimsPinned sys P ζ z0 pins).toList.drop 3 = []
  unfold openingClaimsPinned
  rw [h]
  rfl

/-- `ItemsAgree` with no claims and no mirror opening. -/
theorem itemsAgree_nil (cw : List Fp3Model) (lb : Nat) (points values : Array GoldilocksExt3)
    (rows : Array (Array (Array Goldilocks))) (zeta z0 : ExtGl) :
    ItemsAgree cw lb [] points values rows zeta z0 [] := rfl

end WireBridge
