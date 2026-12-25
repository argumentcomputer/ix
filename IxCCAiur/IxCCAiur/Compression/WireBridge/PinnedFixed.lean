import IxCCAiur.Compression.WireBridge.PinnedSplit

/-! # The fixed batch under pinning (`WireBridge.PinnedFixed`)

With a fixed commitment, CertiFRI's pinned claims end with one batch: for every circuit with a
preprocessed index, in circuit order, its fixed matrix opened at `ζ`, `ζ·g` and `z₀`, with the
fixed part of its claimed values at `z₀` as the third row. The mirror builds its fixed round by
`appendPinRows` from the proof's fixed round and the fixed parts of its split (`splitPins`), in
active order. The two agree because

* every circuit with a preprocessed index is active (`FixedActive`), so circuit order on the
  circuits with an index is active order (`range_filterMap_act`, `filterMap_idxOf`);
* the key's indices are ranked (`OptIdxRanked`): the `r`-th circuit with an index reads the
  `r`-th matrix of the proof's fixed round, so the rows CertiFRI reads are that round in order
  (`fixedRows_eq`);
* the log-degrees of the fixed matrices are those of the active positions with an index
  (`prepLds_zip`, `flags_select`).

`fixedClaimsRel_of_pinned` concludes `FixedClaimsRel` for an accepted `pinnedOpenings`.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Lists -/

/-- Over a list without duplicates, the position `idxOf?` finds is the one `zipIdx` pairs. -/
theorem filterMap_idxOf_shift {β : Type} (K : Nat → Option Nat → Option β) :
    ∀ (l : List Nat) (k : Nat), l.Nodup →
      l.filterMap (fun ci => K ci ((l.idxOf? ci).map (· + k))) =
        (l.zipIdx k).filterMap (fun x => K x.1 (some x.2))
  | [], _, _ => rfl
  | a :: l, k, hnd => by
    rw [List.nodup_cons] at hnd
    rw [List.filterMap_cons, List.zipIdx_cons, List.filterMap_cons]
    have hhead : ((a :: l).idxOf? a).map (· + k) = some k := by simp [List.idxOf?_cons]
    have htail : l.filterMap (fun ci => K ci (((a :: l).idxOf? ci).map (· + k))) =
        l.filterMap (fun ci => K ci ((l.idxOf? ci).map (· + (k + 1)))) := by
      apply filterMap_congr_mem
      intro ci hci
      have hne : a ≠ ci := fun h => hnd.1 (h ▸ hci)
      have hb : (a == ci) = false := by simpa using hne
      simp only [List.idxOf?_cons, hb, Bool.false_eq_true, ↓reduceIte, Option.map_map]
      congr 2
      funext j
      simp only [Function.comp_apply]
      omega
    rw [hhead, htail, filterMap_idxOf_shift K l (k + 1) hnd.2]

theorem filterMap_idxOf {β : Type} (K : Nat → Option Nat → Option β) (l : List Nat)
    (hnd : l.Nodup) :
    l.filterMap (fun ci => K ci (l.idxOf? ci)) = l.zipIdx.filterMap (fun x => K x.1 (some x.2)) := by
  have h := filterMap_idxOf_shift K l 0 hnd
  simpa using h

theorem activeIndices_nodup (active : Array Bool) : (activeIndices active).Nodup :=
  List.nodup_range.filter _

/-- Over the positions of a bitmap, a function that vanishes at the unset ones reads only the
set ones. -/
theorem range_filterMap_act {β : Type} (active : Array Bool) (G : Nat → Option β)
    (hG : ∀ ci, ci < active.size → active.getD ci false = false → G ci = none) :
    (List.range active.size).filterMap G = (activeIndices active).filterMap G := by
  unfold activeIndices
  rw [List.filterMap_filter]
  apply filterMap_congr_mem
  intro ci hci
  cases h : active.getD ci false
  · simp [hG ci (List.mem_range.mp hci) h]
  · simp

theorem filterMap_ite_zipWith {α β γ δ : Type} (c : α → Bool) (f : α → β) (g : α → γ)
    (h : β → γ → δ) : ∀ l : List α,
    l.filterMap (fun x => if c x then none else some (h (f x) (g x))) =
      List.zipWith h (l.filterMap fun x => if c x then none else some (f x))
        (l.filterMap fun x => if c x then none else some (g x))
  | [] => rfl
  | x :: l => by
    cases hc : c x <;> simp [hc, filterMap_ite_zipWith c f g h l]

theorem range_getD_filterMap {α : Type} (A : Array (Option α)) :
    (List.range A.size).filterMap (fun i => A.getD i none) = A.toList.filterMap id := by
  have h : A.toList = (List.range A.size).map (fun i => A.getD i none) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      have hi : i < A.size := by simpa using h1
      simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
  conv_rhs => rw [h]
  rw [List.filterMap_map]
  rfl

theorem range'_map_getD {α : Type} (A : Array α) (d : α) :
    (List.range' 0 A.size).map (fun s => A.getD s d) = A.toList := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    have hi : i < A.size := by simpa using h2
    simp [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

/-! ## Ranked indices -/

/-- **Ranked indices are consecutive**: the indices of an index list ranked from `cnt` are
`cnt, cnt + 1, …`, one per circuit with an index. -/
theorem rankedVals : ∀ (pis : OptIdxList) (kis : List (Option Nat)) (cnt : Nat),
    OptIdxRanked cnt pis → LRel IdxRel (optIdxListToList pis) kis →
    kis.filterMap id = List.range' cnt (kis.filter Option.isSome).length
  | .nil, [], _, _, _ => rfl
  | .nil, _ :: _, _, _, hi => absurd hi id
  | .cons _ _, [], _, _, hi => absurd hi id
  | .cons .noIdx ps, o :: kis, cnt, hr, hi => by
    cases o with
    | some _ => exact absurd hi.1 id
    | none =>
      have hr' : OptIdxRanked cnt ps := by simpa [OptIdxRanked] using hr
      simpa using rankedVals ps kis cnt hr' hi.2
  | .cons (.someIdx v) ps, o :: kis, cnt, hr, hi => by
    cases o with
    | none => exact absurd hi.1 id
    | some s =>
      obtain ⟨hv, hr'⟩ := hr
      have hs : v = s := hi.1
      subst hv hs
      simp only [List.filterMap_cons, id, List.filter_cons, Option.isSome_some, ↓reduceIte,
        List.length_cons, List.range'_succ]
      rw [← rankedVals ps kis (v + 1) hr' hi.2]
      rfl

/-! ## The flags of the selected indices -/

/-- Whether an index entry is present. -/
def idxSome : OptIdx → Bool
  | .noIdx => false
  | .someIdx _ => true

/-- **The flags of the selected indices are the key's at the active positions.** -/
theorem flags_select :
    ∀ (mi : OptIdxList) (ma : NatList) (bs : List Bool),
      LRel BitRel (natListToList ma) bs → (selectActivePrep mi ma).ok = 1 →
      (optIdxListToList (selectActivePrep mi ma).prepIndices).map idxSome =
        (activeList bs).map fun ci => ((optIdxListToList mi).map idxSome).getD ci false
  | .nil, ma, bs, hb, hsp => by
    cases ma with
    | cons _ _ => simp [selectActivePrep] at hsp
    | nil =>
      cases bs with
      | cons _ _ => exact absurd hb id
      | nil => simp [selectActivePrep, optIdxListToList, activeList]
  | .cons pi ps, ma, bs, hb, hsp => by
    cases ma with
    | nil => simp [selectActivePrep] at hsp
    | cons b arest =>
    cases bs with
    | nil => exact absurd hb id
    | cons bb bs =>
    obtain ⟨hbb, hbs⟩ := hb
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      cases pi with
      | someIdx _ => simp [selectActivePrep] at hsp
      | noIdx =>
        simp only [selectActivePrep, beq_self_eq_true, ↓reduceIte] at hsp ⊢
        rw [flags_select ps arest bs hbs hsp]
        simp only [activeList, Bool.false_eq_true, ↓reduceIte, List.map_map, optIdxListToList,
          List.map_cons]
        rfl
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      simp only [selectActivePrep, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsp ⊢
      simp only [optIdxListToList, List.map_cons, flags_select ps arest bs hbs hsp, activeList,
        ↓reduceIte, List.map_map, List.getD_cons_zero]
      rfl

theorem flags_getD : ∀ (mi : List OptIdx) (kis : List (Option Nat)), LRel IdxRel mi kis →
    ∀ ci, (mi.map idxSome).getD ci false = (kis.getD ci none).isSome
  | [], [], _, _ => by simp
  | [], _ :: _, h, _ => absurd h id
  | _ :: _, [], h, _ => absurd h id
  | pi :: mi, ki :: kis, h, ci => by
    cases ci with
    | zero => cases pi <;> cases ki <;> first | rfl | exact absurd h.1 id
    | succ ci => simpa using flags_getD mi kis h.2 ci

/-- The log-degrees of the positions with an index, as a filter of the pairs. -/
theorem prepLds_zip : ∀ (lds : NatList) (pis : OptIdxList),
    natListToList (prepLds lds pis) =
      ((natListToList lds).zip ((optIdxListToList pis).map idxSome)).filterMap
        fun x => if x.2 then some x.1 else none
  | .nil, _ => by simp [prepLds, natListToList]
  | .cons _ _, .nil => by simp [prepLds, natListToList, optIdxListToList]
  | .cons _ lds, .cons .noIdx pis => by
    simp [prepLds, natListToList, optIdxListToList, idxSome, prepLds_zip lds pis]
  | .cons _ lds, .cons (.someIdx _) pis => by
    simp [prepLds, natListToList, optIdxListToList, idxSome, prepLds_zip lds pis]

/-! ## The fixed batch -/

/-- CertiFRI's fixed matrix of circuit `ci` at the active position `o` (`openingClaimsPinned`). -/
def fixedK (sys : System Goldilocks Digest) (P : Wire.ShardProof) (ζ z0 : GoldilocksExt3)
    (pins : Array (Array GoldilocksExt3)) (ci : Nat) (o : Option Nat) :
    Option (MatrixOpening GoldilocksExt3) :=
  if (sys.preprocessedIndices.getD ci none).isNone then none
  else
    match o with
    | some pos => some (matrixOpening (P.logDegrees.getD pos 0)
        [ζ, nextPoint (F := Goldilocks) (P.logDegrees.getD pos 0) ζ, z0]
        ((preprocessedRows sys P ci).push ((pins.getD pos #[]).extract 0 (pinnedFixedWidth sys ci))))
    | none => some (matrixOpening (Nat.log2 (sys.circuits.getD ci default).preprocessedHeight)
        [ζ] (preprocessedRows sys P ci))

/-- **The pinned claims after the first three batches**, with a fixed commitment. -/
theorem drop3_openingClaimsPinned {sys : System Goldilocks Digest} (P : Wire.ShardProof)
    (ζ z0 : GoldilocksExt3) (pins : Array (Array GoldilocksExt3)) {d : Digest}
    (h : sys.preprocessedCommit = some d) :
    (openingClaimsPinned sys P ζ z0 pins).toList.drop 3 =
      [{ commitment := d
         matrices := ((List.range sys.circuits.size).filterMap fun ci =>
           fixedK sys P ζ z0 pins ci ((activeIndices P.active).idxOf? ci)).toArray }] := by
  unfold openingClaimsPinned
  rw [h]
  rfl

/-- **CertiFRI's fixed rows are the proof's fixed round**: under a ranked key related to
CertiFRI's, for a proof passing `shapeOk` that activates every circuit with an index, the rows
CertiFRI reads for the active circuits with an index, in active order, are the proof's fixed
openings. -/
theorem fixedRows_eq {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices) {P : Wire.ShardProof}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfa : FixedActive sys P.active) :
    (activeIndices P.active).zipIdx.filterMap (fun x =>
        if (sys.preprocessedIndices.getD x.1 none).isNone then none
        else some (preprocessedRows sys P x.1)) = P.preprocessedOpened.toList := by
  obtain ⟨hact, -, hprep, -⟩ := shapeOk_facts hsh
  obtain ⟨hsc, hsi⟩ := toPinnedSystem_fields hs
  have hidx : LRel IdxRel (optIdxListToList m.prepIndices) sys.preprocessedIndices.toList := by
    rw [hsi]; exact hrel.2.2.2
  have hisz : sys.preprocessedIndices.size = P.active.size := by
    rw [hact, hsc, hsi, Array.size_map, indices_size_of_check hchk]
  let G : Nat → Option (Array (Array GoldilocksExt3)) := fun ci =>
    if (sys.preprocessedIndices.getD ci none).isNone then none else some (preprocessedRows sys P ci)
  have h1 : (activeIndices P.active).zipIdx.filterMap (fun x => G x.1) =
      (activeIndices P.active).filterMap G := by
    conv_rhs => rw [← List.zipIdx_map_fst 0 (activeIndices P.active)]
    rw [List.filterMap_map]
    rfl
  have h2 : (List.range P.active.size).filterMap G = (activeIndices P.active).filterMap G := by
    apply range_filterMap_act
    intro ci hci hoff
    simp only [G]
    cases h : sys.preprocessedIndices.getD ci none with
    | none => rfl
    | some _ =>
      have := hfa ci (by omega) (by simp [h])
      rw [hoff] at this
      cases this
  have h3 : (List.range P.active.size).filterMap G =
      ((List.range P.active.size).filterMap fun ci => sys.preprocessedIndices.getD ci none).map
        (fun s => P.preprocessedOpened.getD s #[]) := by
    rw [List.map_filterMap]
    apply filterMap_congr_mem
    intro ci _
    simp only [G, preprocessedRows]
    cases sys.preprocessedIndices.getD ci none <;> rfl
  show (activeIndices P.active).zipIdx.filterMap (fun x => G x.1) = _
  rw [h1, ← h2, h3, ← hisz, range_getD_filterMap, rankedVals _ _ 0 hrank hidx, ← hprep,
    range'_map_getD]

/-- **`FixedClaimsRel` from the mirror.** For an accepted `pinnedOpenings` under pinning on the
circuits and indices the mirror selects for a shard related to CertiFRI's (`ShardRel`), under a
ranked key related to CertiFRI's, CertiFRI's `shapeOk`, every circuit with an index active, the
mirror's fixed round present exactly with a fixed commitment, and claimed values at `z₀` related
to CertiFRI's and passing `shardPinsOk`, the fixed batch of CertiFRI's pinned claims is the
mirror's fixed round. -/
theorem fixedClaimsRel_of_pinnedWith {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices)
    {p : StarkWire.ShardProof} {P : Wire.ShardProof} (hP : ShardRel p P)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat}
    (hsh : Stark.shapeOkWith qlog sys P = true) (hfa : FixedActive sys P.active)
    (hsc : (selectActiveCircuits m.circuits p.active).ok = 1)
    (hsp : (selectActivePrep m.prepIndices p.active).ok = 1)
    (hpm : (m.prepCommit = .noCommit ∧ p.preprocessedOpened = .noPreprocessed) ∨
      (∃ c r, m.prepCommit = .someCommit c ∧ p.preprocessedOpened = .somePreprocessed r))
    {pinsM : ExtGlListList} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    (hpins : Stark.shardPinsOk sys P.active pins = true) {z0m : ExtGl} {lb : Nat}
    (hpo : (pinnedOpenings 1 z0m p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1)
    (ζ z0 : GoldilocksExt3) :
    FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3)
      (pinnedOpenings 1 z0m p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt := by
  obtain ⟨hsplit, hnone, hsome⟩ := pinnedOpenings_parts hpo
  have hcr := hrel.2.2.1
  rcases hpm with ⟨hmc, hpp⟩ | ⟨c, r, hmc, hpp⟩
  · rw [hnone hpp]
    refine fixedClaimsRel_none P ζ z0 pins _ _ ?_
    rw [hmc] at hcr
    rcases (pinnedSystem_spec hs).2 with ⟨-, h⟩ | ⟨cap, d, hk, -, -⟩
    · exact h
    · rw [hk] at hcr
      exact absurd hcr id
  obtain ⟨hap, hpoe⟩ := hsome r hpp
  rw [hpoe]
  obtain ⟨d, hd⟩ : ∃ d, sys.preprocessedCommit = some d := by
    rw [hmc] at hcr
    rcases (pinnedSystem_spec hs).2 with ⟨hk, -⟩ | ⟨cap, d, -, -, h⟩
    · rw [hk] at hcr
      exact absurd hcr id
    · exact ⟨d, h⟩
  rw [drop3_openingClaimsPinned P ζ z0 pins hd]
  obtain ⟨hact, hlds, -, -⟩ := shapeOk_facts hsh
  have hlen := shardPinsOk_size hpins
  obtain ⟨-, hfx⟩ := splitPins_spec _ _ pinsM pins.toList hsplit hpr
  rw [activeSel_eq hrel hchk hs hP.1 hsc hsp, zip_map_toList _ _ pins #[] hlen,
    List.filterMap_map] at hfx
  refine ⟨_, (activeIndices P.active).zipIdx.filterMap fun x =>
      if (sys.preprocessedIndices.getD x.1 none).isNone then none
      else some (P.logDegrees.getD x.2 0, (preprocessedRows sys P x.1).push
        ((pins.getD x.2 #[]).extract 0 (pinnedFixedWidth sys x.1))), rfl, ?_, ?_, ?_⟩
  · -- the matrices
    have hG : ∀ ci, ci < P.active.size → P.active.getD ci false = false →
        fixedK sys P ζ z0 pins ci ((activeIndices P.active).idxOf? ci) = none := by
      intro ci hci hoff
      unfold fixedK
      cases h : sys.preprocessedIndices.getD ci none with
      | none => rfl
      | some _ =>
        have := hfa ci (by omega) (by simp [h])
        rw [hoff] at this
        cases this
    show (List.range sys.circuits.size).filterMap _ = _
    rw [← hact, range_filterMap_act P.active
      (fun ci => fixedK sys P ζ z0 pins ci ((activeIndices P.active).idxOf? ci)) hG,
      filterMap_idxOf (fixedK sys P ζ z0 pins) _ (activeIndices_nodup _), List.map_filterMap]
    apply filterMap_congr_mem
    intro x _
    unfold fixedK
    cases (sys.preprocessedIndices.getD x.1 none).isNone <;> rfl
  · -- the log-degrees
    have hLD : natListToList p.logDegrees = P.logDegrees.toList := lrel_eq hP.2.2.2.2.2.1
    have hidx : LRel IdxRel (optIdxListToList m.prepIndices) sys.preprocessedIndices.toList := by
      rw [(toPinnedSystem_fields hs).2]; exact hrel.2.2.2
    have hfl : (optIdxListToList (selectActivePrep m.prepIndices p.active).prepIndices).map
        idxSome = (activeIndices P.active).map fun ci =>
          (sys.preprocessedIndices.getD ci none).isSome := by
      rw [flags_select _ _ _ hP.1 hsp, activeIndices_eq_activeList]
      refine List.map_congr_left fun ci _ => ?_
      rw [flags_getD _ _ hidx ci, array_getD_toList]
    rw [prepLds_zip, hLD, hfl, zip_toList_map _ _ P.logDegrees 0 hlds.symm, List.filterMap_map,
      List.map_filterMap]
    apply filterMap_congr_mem
    intro x _
    simp only [Function.comp_apply]
    generalize sys.preprocessedIndices.getD x.1 none = o
    cases o <;> rfl
  · -- the rows
    have e : ((activeIndices P.active).zipIdx.filterMap fun x =>
        if (sys.preprocessedIndices.getD x.1 none).isNone then none
        else some (P.logDegrees.getD x.2 0, (preprocessedRows sys P x.1).push
          ((pins.getD x.2 #[]).extract 0 (pinnedFixedWidth sys x.1)))).map (·.2) =
        List.zipWith (fun a b => a.push b)
          ((activeIndices P.active).zipIdx.filterMap fun x =>
            if (sys.preprocessedIndices.getD x.1 none).isNone then none
            else some (preprocessedRows sys P x.1))
          ((activeIndices P.active).zipIdx.filterMap fun x =>
            if (sys.preprocessedIndices.getD x.1 none).isNone then none
            else some ((pins.getD x.2 #[]).extract 0 (pinnedFixedWidth sys x.1))) := by
      rw [List.map_filterMap]
      refine (filterMap_congr_mem fun x _ => ?_).trans (filterMap_ite_zipWith
        (fun (x : Nat × Nat) => (sys.preprocessedIndices.getD x.1 none).isNone)
        (fun (x : Nat × Nat) => preprocessedRows sys P x.1)
        (fun (x : Nat × Nat) => (pins.getD x.2 #[]).extract 0 (pinnedFixedWidth sys x.1))
        (fun a b => a.push b) _)
      cases (sys.preprocessedIndices.getD x.1 none).isNone <;> rfl
    rw [e]
    refine appendPinRows_rel r _ _ _ hap ?_ ?_
    · rw [fixedRows_eq hrel hchk hs hrank hsh hfa]
      have hpr' := hP.2.2.2.2.2.2.2.2.1
      rw [hpp] at hpr'
      exact hpr'
    · have hPn : ((activeIndices P.active).zipIdx.filterMap
          ((fun x => x.1.map fun w => x.2.extract 0 w) ∘
            fun x => (certSel sys x.1, pins.getD x.2 #[]))) =
          ((activeIndices P.active).zipIdx.filterMap fun x =>
            if (sys.preprocessedIndices.getD x.1 none).isNone then none
            else some ((pins.getD x.2 #[]).extract 0 (pinnedFixedWidth sys x.1))) := by
        apply filterMap_congr_mem
        intro x _
        simp only [Function.comp_apply, certSel, pinnedFixedWidth]
        generalize sys.preprocessedIndices.getD x.1 none = o
        cases o <;> rfl
      rw [← hPn]
      exact hfx

/-- `fixedClaimsRel_of_pinnedWith` with the shipped shape check. -/
theorem fixedClaimsRel_of_pinned {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    (hrank : OptIdxRanked 0 m.prepIndices)
    {p : StarkWire.ShardProof} {P : Wire.ShardProof} (hP : ShardRel p P)
    (hsh : Stark.shapeOk sys P = true) (hfa : FixedActive sys P.active)
    (hsc : (selectActiveCircuits m.circuits p.active).ok = 1)
    (hsp : (selectActivePrep m.prepIndices p.active).ok = 1)
    (hpm : (m.prepCommit = .noCommit ∧ p.preprocessedOpened = .noPreprocessed) ∨
      (∃ c r, m.prepCommit = .someCommit c ∧ p.preprocessedOpened = .somePreprocessed r))
    {pinsM : ExtGlListList} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    (hpins : Stark.shardPinsOk sys P.active pins = true) {z0m : ExtGl} {lb : Nat}
    (hpo : (pinnedOpenings 1 z0m p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1)
    (ζ z0 : GoldilocksExt3) :
    FixedClaimsRel p.logDegrees (selectActivePrep m.prepIndices p.active).prepIndices ζ z0
      ((openingClaimsPinned sys P ζ z0 pins).toList.drop 3)
      (pinnedOpenings 1 z0m p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
        (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
        p.preprocessedOpened).prepOpt :=
  fixedClaimsRel_of_pinnedWith (qlog := Stark.quotientLog) hrel hchk hs hrank hP hsh hfa hsc hsp
    hpm hpr hpins hpo ζ z0

end WireBridge
