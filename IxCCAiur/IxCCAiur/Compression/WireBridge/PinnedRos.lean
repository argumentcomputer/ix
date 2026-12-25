import IxCCAiur.Compression.WireBridge.PinnedRounds
import IxCCAiur.Compression.WireBridge.ClaimsLayout

/-! # `MirrorRosAgree` at CertiFRI's pinned opening claims (`WireBridge.PinnedRos`)

`mirrorRosAgree_of_pinned` derives `MirrorRosAgree` at the claims `openingClaimsPinned sys P ζ z0
pins` from `mirrorRosAgree_of_items`, by `itemsAgree_of_rounds` at every query:

* the claims are, in order, the main matrices opened at `ζ`, `ζ·g`, `z₀` with the rows
  `stage1Rows` (the proof's two rows and the main pins), the lookup matrices at `ζ`, `ζ·g`, the
  quotient matrices at `ζ`, and with a fixed commitment the fixed batch
  (`toList_openingClaimsPinned`);
* the points are those of the slots (`toModel_slot0`, `toModel_slot1`, `toModel_slot2`), from
  `ζ`, `z₀` related to the mirror's;
* the rows of every batch are the mirror's at the query (`rowsAgree_of_words`, from `FriRel`);
* the claimed values of the lookup and quotient batches are the mirror's (`RoundRel`, from
  `ShardRel`); those of the main batch and of the fixed batch are the two relations
  `Stage1ClaimsRel` and `FixedClaimsRel`, which this module takes as hypotheses.

`pcsQueriesAgreeW_of_pinned` feeds this into `pcsQueriesAgreeW_of_rosAgree`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding
open Cryptix.CertiFRI.Exec.Stark

/-! ## The pinned claims -/

/-- The rows of the main matrix of the active circuit `ci` at position `pos` under pinning: its
rows at `ζ` and `ζ·g`, then its main pins. -/
def stage1Rows (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pins : Array (Array GoldilocksExt3)) (ci pos : Nat) : Array (Array GoldilocksExt3) :=
  (P.stage1Opened.getD pos #[]).push
    ((pins.getD pos #[]).extract (pinnedFixedWidth sys ci) (pins.getD pos #[]).size)

/-- **The pinned claims, batch by batch.** -/
theorem toList_openingClaimsPinned (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (ζ z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) :
    (openingClaimsPinned sys P ζ z0 pins).toList =
      [{ commitment := P.stage1Commit
         matrices := (((activeIndices P.active).zipIdx.map fun x =>
           (P.logDegrees.getD x.2 0, stage1Rows sys P pins x.1 x.2)).map fun q =>
             matrixOpening q.1 [ζ, nextPoint (F := Goldilocks) q.1 ζ, z0] q.2).toArray },
       { commitment := P.stage2Commit
         matrices := (((activeIndices P.active).zipIdx.map fun x =>
           (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])).map fun q =>
             matrixOpening q.1 [ζ, nextPoint (F := Goldilocks) q.1 ζ] q.2).toArray },
       { commitment := P.quotientCommit
         matrices := (((activeIndices P.active).zipIdx.map fun x =>
           (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])).map fun q =>
             matrixOpening q.1 [ζ] q.2).toArray }] ++
        (openingClaimsPinned sys P ζ z0 pins).toList.drop 3 := by
  simp only [List.map_map]
  unfold openingClaimsPinned
  cases sys.preprocessedCommit <;> rfl

/-- **The main batch's claimed values are the mirror's**: matrix by matrix, the mirror's stage-1
round is related to the pinned rows `stage1Rows` of the active circuits. -/
def Stage1ClaimsRel (stage1 : OpenedRound) (sys : System Goldilocks Digest) (P : Wire.ShardProof)
    (pins : Array (Array GoldilocksExt3)) : Prop :=
  LRel ExtListListRel (openedRoundToList stage1)
    ((activeIndices P.active).zipIdx.map fun x => stage1Rows sys P pins x.1 x.2)

/-- **The fixed batch's claims are the mirror's fixed round**: no batch after the first three
without a fixed round; with one, one batch whose matrices are built by `matrixOpening` at `ζ`,
`ζ·g`, `z₀` from a list of (log-degree, rows), the log-degrees those of the positions with a
fixed index (`prepLds`) and the mirror's fixed round related to the rows. -/
def FixedClaimsRel (lds : NatList) (pis : OptIdxList) (ζ z0 : GoldilocksExt3)
    (cP : List (CommitmentOpening GoldilocksExt3 Digest)) : PreprocessedOpt → Prop
  | .noPreprocessed => cP = []
  | .somePreprocessed round => ∃ (c4 : CommitmentOpening GoldilocksExt3 Digest)
      (fl : List (Nat × Array (Array GoldilocksExt3))),
      cP = [c4] ∧
        c4.matrices.toList =
          fl.map (fun q => matrixOpening q.1 [ζ, nextPoint (F := Goldilocks) q.1 ζ, z0] q.2) ∧
        natListToList (prepLds lds pis) = fl.map (·.1) ∧
        LRel ExtListListRel (openedRoundToList round) (fl.map (·.2))

/-! ## The points of the slots -/

theorem toModel_slot0 {zeta z0 : ExtGl} {ζ : GoldilocksExt3} (hz : ExtRel zeta ζ) (lb h : Nat) :
    GoldilocksExt3.toModel ζ = slotPt zeta z0 lb h 0 := by
  unfold slotPt
  rw [ite_eq_left rfl, hz, toF3_extGlOf]

theorem toModel_slot1 {zeta z0 : ExtGl} {ζ : GoldilocksExt3} (hz : ExtRel zeta ζ) (lb : Nat)
    {ld : Nat} (hld : ld < 33) :
    GoldilocksExt3.toModel (nextPoint (F := Goldilocks) ld ζ) = slotPt zeta z0 lb (ld + lb) 1 := by
  unfold slotPt nextPoint
  rw [ite_eq_right one_ne_zero, ite_eq_left rfl, GoldilocksExt3.toModel_mul, toModel_embed, hz,
    toF3_extGlOf, Nat.add_sub_cancel, cast_glTwoAdicGen hld, mul_comm]
  rfl

theorem toModel_slot2 {zeta z0 : ExtGl} {z0' : GoldilocksExt3} (hz0 : ExtRel z0 z0') (lb h : Nat) :
    GoldilocksExt3.toModel z0' = slotPt zeta z0 lb h 2 := by
  unfold slotPt
  rw [ite_eq_right (by decide), ite_eq_right (by decide), hz0, toF3_extGlOf]

theorem pts_slots {zeta z0 : ExtGl} {ζ z0' : GoldilocksExt3} (hz : ExtRel zeta ζ)
    (hz0 : ExtRel z0 z0') (lb : Nat) {ld : Nat} (hld : ld < 33) :
    (∀ i, i < 3 → GoldilocksExt3.toModel ([ζ, nextPoint (F := Goldilocks) ld ζ, z0'] : List _)[i]! =
      slotPt zeta z0 lb (ld + lb) i) ∧
    (∀ i, i < 2 → GoldilocksExt3.toModel ([ζ, nextPoint (F := Goldilocks) ld ζ] : List _)[i]! =
      slotPt zeta z0 lb (ld + lb) i) ∧
    (∀ i, i < 1 → GoldilocksExt3.toModel ([ζ] : List _)[i]! = slotPt zeta z0 lb (ld + lb) i) := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
    · exact toModel_slot0 hz _ _
    · exact toModel_slot1 hz lb hld
    · exact toModel_slot2 hz0 _ _
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact toModel_slot0 hz _ _
    · exact toModel_slot1 hz lb hld
  · rcases (by omega : i = 0) with rfl
    exact toModel_slot0 hz _ _

/-! ## Lists -/

theorem zipIdx_map_getD {α β : Type} (l : List α) (A : Array β) (d : β) (h : l.length = A.size) :
    (l.zipIdx.map fun x => A.getD x.2 d) = A.toList := by
  apply List.ext_getElem (by simp [h])
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add, Array.getElem_toList]
  have hi : i < A.size := by simpa using h2
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi, Option.getD_some]

theorem roundShape_length {k : Nat} : ∀ {lds : NatList} {pxs : U64ListList} {round : OpenedRound},
    RoundShape k lds pxs round →
      (natListToList lds).length = (openedRoundToList round).length
  | .nil, .nil, .nil, _ => rfl
  | .cons _ _, .cons _ _, .cons _ _, ⟨_, hs⟩ => by
    simp only [natListToList, openedRoundToList, List.length_cons, roundShape_length hs]

theorem queryRows_getD (proof : PcsProof) (t b : Nat)
    {O : BatchOpening Goldilocks (PrunedPaths Digest)}
    (h : proof.inputOpenings.toList[b]? = some O) :
    (queryRows proof t).getD b #[] = O.openedValues.getD t #[] := by
  unfold queryRows
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ← Array.getElem?_toList, h]
  rfl

theorem mem_prepLds : ∀ {lds : NatList} {pis : OptIdxList} {x : Nat},
    x ∈ natListToList (prepLds lds pis) → x ∈ natListToList lds
  | .nil, _, _, h => by simp [prepLds, natListToList] at h
  | .cons _ _, .nil, _, h => by simp [prepLds, natListToList] at h
  | .cons _ lds, .cons .noIdx pis, x, h => by
    simp only [prepLds] at h
    simp only [natListToList, List.mem_cons]
    exact Or.inr (mem_prepLds h)
  | .cons ld lds, .cons (.someIdx _) pis, x, h => by
    simp only [prepLds, natListToList, List.mem_cons] at h ⊢
    rcases h with h | h
    · exact Or.inl h
    · exact Or.inr (mem_prepLds h)

/-! ## `MirrorRosAgree` -/

/-- **`MirrorRosAgree` at CertiFRI's pinned opening claims.** For an accepted mirror PCS check
under pinning, the conditions of `mirrorRosAgree_of_items` at the claims
`openingClaimsPinned sys P ζ z0 pins`, the mirror's `ζ` and `z₀` related to `ζ` and `z0`, a shard
proof passing CertiFRI's `shapeOk` with claimed values of the layout of its bitmap under
`sys.FixedOk`, the mirror's log-degrees, lookup and quotient rounds and opening proof related to
the proof's (as `ShardRel` relates them), and the claimed values of the main batch
(`Stage1ClaimsRel`) and of the fixed batch (`FixedClaimsRel`) the mirror's, `MirrorRosAgree`
holds. -/
theorem mirrorRosAgree_of_pinnedWith {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)}
    (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    MirrorRosAgree a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  apply mirrorRosAgree_of_items hacc hpin hlb hlf hnq hn hsd hlay
  intro boS1 boS2 boQ io3 p hio hprep t _ hqb cw
  rw [hpin] at hqb
  obtain ⟨s1, s2, s3, sP⟩ := queryBuckets_shape hqb
  obtain ⟨-, -, -, -, hgm33, -, -⟩ := PcsArgs.accepts_spec hacc
  have hmaxeq := logMaxHeight_eq hsd params.logBlowup
  rw [natListToList_heightsAll] at hmaxeq
  have hld33 : ∀ ld ∈ natListToList a.logDegrees, ld < 33 := by
    intro ld hld
    have := le_foldr_max_of_mem (List.mem_map_of_mem (f := (· + params.logBlowup)) hld)
    rw [← hmaxeq, hn] at this
    omega
  have hsh' := hsh
  unfold Stark.shapeOkWith at hsh'
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at hsh'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, -⟩, -⟩, hlen⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hsh'
  have hLDlen : (natListToList a.logDegrees).length = P.logDegrees.size := by
    rw [hLD, Array.length_toList]
  have hfl : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      natListToList a.logDegrees =
        ((activeIndices P.active).zipIdx.map fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)).map
          (·.1) := by
    intro R
    rw [List.map_map, hLD]
    exact (zipIdx_map_getD _ _ _ hlen.symm).symm
  have hmem : ∀ (R : Nat → Nat → Array (Array GoldilocksExt3)),
      ∀ q ∈ (activeIndices P.active).zipIdx.map (fun x => (P.logDegrees.getD x.2 0, R x.1 x.2)),
        q.1 < 33 := by
    intro R q hq
    apply hld33
    rw [hfl R]
    exact List.mem_map_of_mem hq
  -- the rows of the four input batches
  have hio' := hF.2.2.1
  rw [hio] at hio'
  simp only [batchOpeningListToList] at hio'
  cases hIO : P.openingProof.inputOpenings.toList with
  | nil => rw [hIO] at hio'; exact absurd hio' id
  | cons O1 r1 =>
  cases r1 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2 id
  | cons O2 r2 =>
  cases r2 with
  | nil => rw [hIO] at hio'; exact absurd hio'.2.2 id
  | cons O3 rest =>
  rw [hIO] at hio'
  obtain ⟨hO1, hO2, hO3, hrest⟩ := hio'
  have hg : ∀ (b : Nat) (O : BatchOpening Goldilocks (PrunedPaths Digest)),
      P.openingProof.inputOpenings.toList[b]? = some O →
      (queryRows P.openingProof t).getD b #[] = O.openedValues.getD t #[] :=
    fun b O h => queryRows_getD P.openingProof t b h
  have r1 := rowsAgree_of_words (queryRows P.openingProof t) 0 _ (hg 0 O1 (by rw [hIO]; rfl)) 3 0
    a.logDegrees _ a.stage1 s1 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO1.1 t)
  have r2 := rowsAgree_of_words (queryRows P.openingProof t) 1 _ (hg 1 O2 (by rw [hIO]; rfl)) 2 0
    a.logDegrees _ a.stage2 s2 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO2.1 t)
  have r3 := rowsAgree_of_words (queryRows P.openingProof t) 2 _ (hg 2 O3 (by rw [hIO]; rfl)) 1 0
    a.logDegrees _ a.qOpened s3 (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO3.1 t)
  -- the claims of the first three batches
  have hcl := toList_openingClaimsPinned sys P ζ z0 pins
  have hsz2 : (activeIndices P.active).length = P.stage2Opened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s2, hS2.length_eq, Array.length_toList]
  have hsz3 : (activeIndices P.active).length = P.quotientOpened.size := by
    rw [← hlen, ← hLDlen, roundShape_length s3, hQ.length_eq, Array.length_toList]
  have h1 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, stage1Rows sys P pins x.1 x.2)) a.logDegrees _ a.stage1
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun ci pos => stage1Rows sys P pins ci pos) q hq)).1⟩)
    (hfl (fun ci pos => stage1Rows sys P pins ci pos))
    (by rw [List.map_map]; exact hS1) s1
  have e2 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])).map (·.2) =
      P.stage2Opened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz2
  have e3 : ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])).map (·.2) =
      P.quotientOpened.toList := by
    rw [List.map_map]; exact zipIdx_map_getD _ _ _ hsz3
  have h2 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 2
    (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.stage2Opened.getD x.2 #[])) a.logDegrees _ a.stage2
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.stage2Opened.getD pos #[]) q hq)).2.1⟩)
    (hfl (fun _ pos => P.stage2Opened.getD pos #[]))
    (by rw [e2]; exact hS2) s2
  have h3 := claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 1
    (fun _ => [ζ])
    ((activeIndices P.active).zipIdx.map fun x =>
      (P.logDegrees.getD x.2 0, P.quotientOpened.getD x.2 #[])) a.logDegrees _ a.qOpened
    (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup
      (hmem (fun _ pos => P.quotientOpened.getD pos #[]) q hq)).2.2⟩)
    (hfl (fun _ pos => P.quotientOpened.getD pos #[]))
    (by rw [e3]; exact hQ) s3
  rw [hlb]
  refine itemsAgree_of_rounds cw a.zeta a.z0 a.logBlowup
    (widthsUniform_openingClaimsPinnedWith sys P hsh hfixed ζ z0 pins hpins) hcl h1 r1 h2 r2 h3 r3
    ?_
  -- the fixed batch
  cases hpo : a.prepOpt with
  | noPreprocessed =>
    rw [hpo] at hFix
    exact hFix
  | somePreprocessed round =>
    rw [hpo] at hFix sP hprep
    obtain ⟨c4, fl, hc4, hm4, hld4, hr4⟩ := hFix
    obtain ⟨boP, rfl, rfl⟩ := hprep
    cases rest with
    | nil => exact absurd hrest id
    | cons O4 rest4 =>
    obtain ⟨hO4, -⟩ := hrest
    refine ⟨c4, hc4, ?_, ?_⟩
    · rw [hm4]
      refine claimRoundAgree_of_list a.zeta a.z0 a.logBlowup 3
        (fun ld => [ζ, nextPoint (F := Goldilocks) ld ζ, z0]) fl _ _ round
        (fun q hq => ⟨by simp, (pts_slots hz hz0 a.logBlowup ?_).1⟩) hld4 hr4 sP
      apply hld33
      apply mem_prepLds
      rw [hld4]
      exact List.mem_map_of_mem hq
    · exact rowsAgree_of_words (queryRows P.openingProof t) 3 _ (hg 3 O4 (by rw [hIO]; rfl)) 3 0
        _ _ round sP (by rw [List.drop_zero]; exact words2_rowsAt _ _ hO4.1 t)

/-- `mirrorRosAgree_of_pinnedWith` with the shipped shape check. -/
theorem mirrorRosAgree_of_pinned {a : PcsArgs} {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)}
    (hacc : a.Accepts) (hpin : a.pinning = 1)
    (hlb : params.logBlowup = a.logBlowup) (hlf : params.logFinalPolyLen = 0)
    (hnq : params.numQueries = a.numQueries)
    (hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    (hsh : Stark.shapeOk sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hF : FriRel a.opening P.openingProof)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    MirrorRosAgree a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof :=
  mirrorRosAgree_of_pinnedWith (qlog := Stark.quotientLog) hacc hpin hlb hlf hnq hn hsd hlay hz
    hz0 hsh hfixed hpins hLD hS2 hQ hF hS1 hFix

/-- **Every query of CertiFRI's tensor check at the pinned claims, from the mirror.** As
`pcsQueriesAgreeW_of_rosAgree` at the claims `openingClaimsPinned sys P ζ z0 pins`, with
`MirrorRosAgree` from `mirrorRosAgree_of_pinned`: beyond the input commitments
(`PcsInputAgree`), the conditions are those of `mirrorRosAgree_of_pinned` other than the
constant final polynomial and the first domain's size, which the shape checks give. -/
theorem pcsQueriesAgreeW_of_pinned {a : PcsArgs} (hacc : a.Accepts) {params : FriParams}
    {sys : System Goldilocks Digest} {P : Wire.ShardProof} {ζ z0 : GoldilocksExt3}
    {pins : Array (Array GoldilocksExt3)} (hF : FriRel a.opening P.openingProof)
    {wS1 wS2 wQ wP : NatList}
    (hshape : mirrorShapeOk wS1 wS2 wQ wP a.logDegrees a.logBlowup a.logFinalPolyLen
      a.maxLogArity a.opening = true)
    (hlb : params.logBlowup = a.logBlowup) (hfp : params.logFinalPolyLen = a.logFinalPolyLen)
    (hnq : params.numQueries = a.numQueries)
    (hsd : ShapeDegrees a.logDegrees (claimShape (openingClaimsPinned sys P ζ z0 pins)))
    (hin : PcsInputAgree a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof)
    (hpin : a.pinning = 1)
    (hlay : pcsLayoutOk a params (openingClaimsPinned sys P ζ z0 pins) = true)
    (hz : ExtRel a.zeta ζ) (hz0 : ExtRel a.z0 z0)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfixed : sys.FixedOk)
    (hpins : shardPinsOk sys P.active pins = true)
    (hLD : natListToList a.logDegrees = P.logDegrees.toList)
    (hS2 : RoundRel a.stage2 P.stage2Opened) (hQ : RoundRel a.qOpened P.quotientOpened)
    (hS1 : Stage1ClaimsRel a.stage1 sys P pins)
    (hFix : FixedClaimsRel a.logDegrees a.prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3) a.prepOpt) :
    PcsQueriesAgreeW a params (openingClaimsPinned sys P ζ z0 pins) P.openingProof := by
  obtain ⟨-, hd, hf, hsch⟩ := (mirrorShapeOk_spec _ _ _ _ _ _ _ _ _).mp hshape
  have hlfa : a.logFinalPolyLen = 0 := ((finalPolyConstOk_spec _ _).mp hf).1
  have hn : logMaxHeight params.logBlowup (claimShape (openingClaimsPinned sys P ζ z0 pins)) =
      a.logGmax := by
    rw [hlb, logMaxHeight_of_treeDepthOk hsd hd]
    exact (logGmax_of_shape hsch hf).symm
  exact pcsQueriesAgreeW_of_rosAgree hacc hF hshape hlb hfp hnq hsd hin
    (mirrorRosAgree_of_pinnedWith hacc hpin hlb (hfp.trans hlfa) hnq hn hsd hlay hz hz0 hsh hfixed
      hpins hLD hS2 hQ hF hS1 hFix)

end WireBridge
