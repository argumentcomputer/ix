import IxCCAiur.Compression.WireBridge.PinnedStage1
import IxCCAiur.Compression.WireBridge.PrepAlign

/-! # The split of the claimed values at `z₀` (`WireBridge.PinnedSplit`)

The mirror splits the row of claimed values of every active circuit into its fixed part (the first
`prepWidth` values, for a circuit with a preprocessed index) and its main part (`splitPins`), and
appends the parts to the stage-1 and fixed rounds (`pinnedOpenings`). CertiFRI's
`openingClaimsPinned` takes the same parts by `pinnedFixedWidth`.

* `splitPins_spec`: the main and fixed parts of the mirror's split, against related rows, are the
  rows cut at the widths `fixedSel` of the circuits handed to it.
* `fixedSel_select`: on the circuits and indices `selectActiveCircuits` and `selectActivePrep`
  keep, `fixedSel` reads the full key at the active positions; `fixedSel_getD` relates the full
  key's to CertiFRI's (`certSel`).
* `stage1ClaimsRel_of_pinned`: `Stage1ClaimsRel` for an accepted `pinnedOpenings`, from the shard
  relation, the key relation and the claimed values related to CertiFRI's.
-/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure CompressWrapSpec
open Cryptix.CertiFRI Cryptix.CertiFRI.Fri Cryptix.CertiFRI.Stark Cryptix.CertiFRI.P3 Cryptix.CertiFRI.P3.Wire Cryptix.CertiFRI.P3.Encoding

/-! ## Lists -/

theorem LRel.drop_n {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, LRel R xs ys → LRel R (xs.drop n) (ys.drop n)
  | 0, _, _, h => h
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => LRel.drop_n n h.2
  | _ + 1, [], _ :: _, h => absurd h id
  | _ + 1, _ :: _, [], h => absurd h id

theorem LRel.take_n {α β : Type} {R : α → β → Prop} :
    ∀ (n : Nat) {xs : List α} {ys : List β}, LRel R xs ys → LRel R (xs.take n) (ys.take n)
  | 0, _, _, _ => trivial
  | _ + 1, [], [], _ => trivial
  | n + 1, _ :: _, _ :: _, h => ⟨h.1, LRel.take_n n h.2⟩
  | _ + 1, [], _ :: _, h => absurd h id
  | _ + 1, _ :: _, [], h => absurd h id

theorem extGlListToList_drop : ∀ (n : Nat) (x : ExtGlList),
    extGlListToList (extGlListDrop n x) = (extGlListToList x).drop n
  | 0, x => by simp [extGlListDrop]
  | _ + 1, .nil => by simp [extGlListDrop, extGlListToList]
  | n + 1, .cons _ rest => by
    simp [extGlListDrop, extGlListToList, extGlListToList_drop n rest]

theorem toList_extract_tail {α : Type} (r : Array α) (n : Nat) :
    (r.extract n r.size).toList = r.toList.drop n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem toList_extract_head {α : Type} (r : Array α) (n : Nat) :
    (r.extract 0 n).toList = r.toList.take n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp

theorem extListRel_drop {x : ExtGlList} {r : Array GoldilocksExt3} (h : ExtListRel x r) (n : Nat) :
    ExtListRel (extGlListDrop n x) (r.extract n r.size) := by
  unfold ExtListRel at h ⊢
  rw [extGlListToList_drop, toList_extract_tail]
  exact LRel.drop_n n h

theorem extListRel_take {x : ExtGlList} {r : Array GoldilocksExt3} (h : ExtListRel x r) (n : Nat) :
    ExtListRel (takeExtList x n) (r.extract 0 n) := by
  unfold ExtListRel at h ⊢
  rw [extGlListToList_take, toList_extract_head]
  exact LRel.take_n n h

theorem filterMap_congr_mem {α β : Type} {f g : α → Option β} :
    ∀ {l : List α}, (∀ x ∈ l, f x = g x) → l.filterMap f = l.filterMap g
  | [], _ => rfl
  | x :: l, h => by
    rw [List.filterMap_cons, List.filterMap_cons, h x List.mem_cons_self,
      filterMap_congr_mem (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- A list against an array of its length, pairs taken by position. -/
theorem zipWith_map_toList {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (l : List α)
    (A : Array γ) (d : γ) (h : l.length = A.size) :
    List.zipWith f (l.map g) A.toList = l.zipIdx.map fun x => f (g x.1) (A.getD x.2 d) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < A.size := by simp at h2; omega
    simp [Array.getD_eq_getD_getElem?, hi]

theorem zip_map_toList {α β γ : Type} (g : α → β) (l : List α) (A : Array γ) (d : γ)
    (h : l.length = A.size) :
    List.zip (l.map g) A.toList = l.zipIdx.map fun x => (g x.1, A.getD x.2 d) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < A.size := by simp at h2; omega
    simp [Array.getD_eq_getD_getElem?, hi]

theorem zip_toList_map {α β γ : Type} (g : α → β) (l : List α) (A : Array γ) (d : γ)
    (h : l.length = A.size) :
    List.zip A.toList (l.map g) = l.zipIdx.map fun x => (A.getD x.2 d, g x.1) := by
  apply List.ext_getElem
  · simp [h]
  · intro i h1 h2
    have hi : i < A.size := by simp at h2; omega
    simp [Array.getD_eq_getD_getElem?, hi]

/-! ## The mirror's split -/

/-- The fixed width of every circuit handed to `splitPins`: its `prepWidth` with a preprocessed
index, none without. -/
def fixedSel : SysCircuitList → OptIdxList → List (Option Nat)
  | .cons _ cs, .cons .noIdx ps => none :: fixedSel cs ps
  | .cons c cs, .cons (.someIdx _) ps => some c.prepWidth :: fixedSel cs ps
  | _, _ => []

/-- **The mirror's split**: against rows related to `R`, the main parts are the rows of `R` from
their fixed width on, the fixed parts the first fixed-width values of the rows with a fixed
width. -/
theorem splitPins_spec : ∀ (acirc : SysCircuitList) (aprep : OptIdxList) (rows : ExtGlListList)
    (R : List (Array GoldilocksExt3)),
    (splitPins acirc aprep rows).ok ≠ 0 → LRel ExtListRel (extGlListListToList rows) R →
    LRel ExtListRel (extGlListListToList (splitPins acirc aprep rows).mains)
        (List.zipWith (fun o r => r.extract (o.getD 0) r.size) (fixedSel acirc aprep) R) ∧
      LRel ExtListRel (extGlListListToList (splitPins acirc aprep rows).fixeds)
        (((fixedSel acirc aprep).zip R).filterMap fun x => x.1.map fun w => x.2.extract 0 w)
  | .nil, aprep, rows, R, _, _ => by
    have : fixedSel .nil aprep = [] := by cases aprep <;> rfl
    simp only [splitPins, this, List.zipWith_nil_left, List.zip_nil_left, List.filterMap_nil]
    exact ⟨trivial, trivial⟩
  | .cons _ _, .nil, _, _, h, _ => by simp [splitPins] at h
  | .cons _ _, .cons _ _, .nil, _, h, _ => by simp [splitPins] at h
  | .cons c cs, .cons pi ps, .cons row rows, R, h, hR => by
    cases R with
    | nil => exact absurd hR id
    | cons r R =>
      obtain ⟨hr, hR⟩ := hR
      cases pi with
      | noIdx =>
        simp only [splitPins] at h ⊢
        obtain ⟨ih1, ih2⟩ := splitPins_spec cs ps rows R h hR
        simp only [fixedSel, List.zipWith_cons_cons, List.zip_cons_cons, List.filterMap_cons,
          Option.map_none, extGlListListToList, Option.getD_none, Array.extract_size]
        exact ⟨⟨hr, ih1⟩, ih2⟩
      | someIdx _ =>
        simp only [splitPins] at h ⊢
        obtain ⟨ih1, ih2⟩ := splitPins_spec cs ps rows R h hR
        simp only [fixedSel, List.zipWith_cons_cons, List.zip_cons_cons, List.filterMap_cons,
          Option.map_some, extGlListListToList, Option.getD_some]
        exact ⟨⟨extListRel_drop hr _, ih1⟩, ⟨extListRel_take hr _, ih2⟩⟩

/-! ## The selection of the active circuits -/

/-- **The widths of the selected circuits are the key's at the active positions.** -/
theorem fixedSel_select :
    ∀ (ms : SysCircuitList) (mi : OptIdxList) (ma : NatList) (bs : List Bool),
      LRel BitRel (natListToList ma) bs →
      (selectActiveCircuits ms ma).ok = 1 → (selectActivePrep mi ma).ok = 1 →
      fixedSel (selectActiveCircuits ms ma).circuits (selectActivePrep mi ma).prepIndices =
        (activeList bs).map fun ci => (fixedSel ms mi).getD ci none
  | .nil, mi, ma, bs, hb, hsc, _ => by
    cases ma with
    | cons _ _ => simp [selectActiveCircuits] at hsc
    | nil =>
      cases bs with
      | cons _ _ => exact absurd hb id
      | nil => simp [selectActiveCircuits, fixedSel, activeList]
  | .cons c cs, mi, ma, bs, hb, hsc, hsp => by
    cases ma with
    | nil => simp [selectActiveCircuits] at hsc
    | cons b arest =>
    cases mi with
    | nil => simp [selectActivePrep] at hsp
    | cons pi ps =>
    cases bs with
    | nil => exact absurd hb id
    | cons bb bs =>
    obtain ⟨hbb, hbs⟩ := hb
    cases bb with
    | false =>
      have hb0 : b = 0 := by simpa [BitRel] using hbb
      subst hb0
      simp only [selectActiveCircuits, beq_self_eq_true, ↓reduceIte] at hsc ⊢
      split at hsc
      · cases hsc
      rename_i hph
      rw [ite_eq_right hph]
      cases pi with
      | someIdx _ => simp [selectActivePrep] at hsp
      | noIdx =>
        simp only [selectActivePrep, beq_self_eq_true, ↓reduceIte] at hsp ⊢
        rw [fixedSel_select cs ps arest bs hbs hsc hsp]
        simp only [activeList, Bool.false_eq_true, ↓reduceIte, List.map_map, fixedSel]
        rfl
    | true =>
      have hb1 : b = 1 := by simpa [BitRel] using hbb
      subst hb1
      simp only [selectActiveCircuits, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsc ⊢
      simp only [selectActivePrep, Nat.one_ne_zero, beq_iff_eq, ↓reduceIte] at hsp ⊢
      have ih := fixedSel_select cs ps arest bs hbs hsc hsp
      cases pi with
      | noIdx =>
        simp only [fixedSel, ih, activeList, ↓reduceIte, List.map_cons, List.map_map,
          List.getD_cons_zero]
        rfl
      | someIdx _ =>
        simp only [fixedSel, ih, activeList, ↓reduceIte, List.map_cons, List.map_map,
          List.getD_cons_zero]
        rfl

/-- CertiFRI's fixed width of circuit `ci`: its fixed trace's width if it has a preprocessed index,
none otherwise. -/
def certSel (sys : System Goldilocks Digest) (ci : Nat) : Option Nat :=
  (sys.preprocessedIndices.getD ci none).map fun _ => (sys.circuits.getD ci default).preprocessedWidth

theorem pinnedFixedWidth_certSel (sys : System Goldilocks Digest) (ci : Nat) :
    pinnedFixedWidth sys ci = (certSel sys ci).getD 0 := by
  unfold pinnedFixedWidth certSel
  cases sys.preprocessedIndices.getD ci none <;> rfl

theorem fixedSel_getD : ∀ (ms : SysCircuitList) (mi : OptIdxList) (kcs : List KeyCircuit)
    (kis : List (Option Nat)),
    LRel CircuitRel (sysCircuitListToList ms) kcs → LRel IdxRel (optIdxListToList mi) kis →
    kis.length = kcs.length →
    ∀ ci, (fixedSel ms mi).getD ci none =
      (kis.getD ci none).map fun _ => (kcs.getD ci default).preprocessedWidth
  | .nil, mi, [], kis, _, _, hlen, _ => by
    cases kis with
    | nil => cases mi <;> simp [fixedSel]
    | cons _ _ => simp at hlen
  | .cons _ _, _, [], _, hc, _, _, _ => absurd hc id
  | .nil, _, _ :: _, _, hc, _, _, _ => absurd hc id
  | .cons c cs, .nil, kc :: kcs, kis, _, hi, hlen, _ => by
    cases kis with
    | cons _ _ => exact absurd hi id
    | nil => simp at hlen
  | .cons c cs, .cons pi ps, kc :: kcs, kis, hc, hi, hlen, ci => by
    cases kis with
    | nil => exact absurd hi id
    | cons ki kis =>
      obtain ⟨hcr, hcs⟩ := hc
      obtain ⟨hir, his⟩ := hi
      cases ci with
      | zero =>
        cases pi <;> cases ki <;> simp_all [IdxRel, CircuitRel, fixedSel]
      | succ ci =>
        have ih := fixedSel_getD cs ps kcs kis hcs his (by simpa using hlen) ci
        cases pi <;> simpa [fixedSel] using ih

/-- The mirror's fixed width of a circuit of the key is CertiFRI's. -/
theorem fixedSel_certSel {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys) (ci : Nat) :
    (fixedSel m.circuits m.prepIndices).getD ci none = certSel sys ci := by
  rw [fixedSel_getD m.circuits m.prepIndices k.circuits.toList k.preprocessedIndices.toList
    hrel.2.1 hrel.2.2.2 (by simp [indices_size_of_check hchk]) ci]
  obtain ⟨hsc, hsi⟩ := toPinnedSystem_fields hs
  unfold certSel
  rw [hsc, hsi, ← array_getD_toList, ← array_getD_toList]
  cases h : k.preprocessedIndices.getD ci none with
  | none => rfl
  | some _ =>
    have hci : ci < k.circuits.size := by
      rw [← indices_size_of_check hchk]
      by_contra hc
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none (by omega)] at h
      cases h
    simp only [Option.map_some, circuits_getD_map hci]
    rfl

/-- **The widths of the active circuits**: the mirror's selection hands `splitPins` CertiFRI's
fixed widths of the active circuits. -/
theorem activeSel_eq {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {ma : NatList} {active : Array Bool} (hb : LRel BitRel (natListToList ma) active.toList)
    (hsc : (selectActiveCircuits m.circuits ma).ok = 1)
    (hsp : (selectActivePrep m.prepIndices ma).ok = 1) :
    fixedSel (selectActiveCircuits m.circuits ma).circuits
        (selectActivePrep m.prepIndices ma).prepIndices =
      (activeIndices active).map (certSel sys) := by
  rw [fixedSel_select _ _ _ _ hb hsc hsp, activeIndices_eq_activeList]
  exact List.map_congr_left fun ci _ => fixedSel_certSel hrel hchk hs ci

/-! ## The pinned openings -/

/-- **An accepted `pinnedOpenings` under pinning**: the split accepts; without a fixed round there
is none after; with one, the fixed round is the fixed parts appended to it, and that append
accepts. -/
theorem pinnedOpenings_parts {z0 : ExtGl} {lds : NatList} {lb : Nat} {acirc : SysCircuitList}
    {aprep : OptIdxList} {pins : ExtGlListList} {stage1 : OpenedRound} {prepOpt : PreprocessedOpt}
    (h : (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).ok = 1) :
    (splitPins acirc aprep pins).ok ≠ 0 ∧
      (prepOpt = .noPreprocessed →
        (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).prepOpt = .noPreprocessed) ∧
      (∀ r, prepOpt = .somePreprocessed r →
        (appendPinRows r (splitPins acirc aprep pins).fixeds).ok = 1 ∧
          (pinnedOpenings 1 z0 lds lb acirc aprep pins stage1 prepOpt).prepOpt =
            .somePreprocessed (appendPinRows r (splitPins acirc aprep pins).fixeds).round) := by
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
  refine ⟨by simpa using hsp, fun hp => ?_, fun r hr => ?_⟩
  · subst hp
    simp only
    split <;> rfl
  · subst hr
    simp only at h ⊢
    split at h
    · cases h
    rename_i hp
    rw [ite_eq_right hp]
    refine ⟨?_, rfl⟩
    rcases appendPinRows_ok01 r (splitPins acirc aprep pins).fixeds with h0 | h1
    · exact absurd h0 (by simpa using hp)
    · exact h1

/-- The sizes `shapeOk` fixes. -/
theorem shapeOk_facts {sys : System Goldilocks Digest} {P : Wire.ShardProof}
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (h : Stark.shapeOkWith qlog sys P = true) :
    P.active.size = sys.circuits.size ∧ P.logDegrees.size = (activeIndices P.active).length ∧
      P.preprocessedOpened.size = (sys.preprocessedIndices.toList.filter Option.isSome).length ∧
      P.stage1Opened.size = (activeIndices P.active).length := by
  unfold Stark.shapeOkWith at h
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨-, h2⟩, -⟩, h4⟩, -⟩, h6⟩, h7⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := h
  exact ⟨h2, h4, h6, h7⟩

theorem shardPinsOk_size {sys : System Goldilocks Digest} {active : Array Bool}
    {pins : Array (Array GoldilocksExt3)} (h : Stark.shardPinsOk sys active pins = true) :
    (activeIndices active).length = pins.size := by
  unfold Stark.shardPinsOk at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.symm

/-! ## The main batch -/

/-- **`Stage1ClaimsRel` from the mirror.** For an accepted `pinnedOpenings` under pinning on the
circuits and indices the mirror selects for a shard related to CertiFRI's (`ShardRel`), under the
key relation, CertiFRI's `shapeOk`, and claimed values at `z₀` related to CertiFRI's and passing
`shardPinsOk`, the mirror's stage-1 round is related to CertiFRI's pinned rows. -/
theorem stage1ClaimsRel_of_pinnedWith {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {p : StarkWire.ShardProof} {P : Wire.ShardProof} (hP : ShardRel p P)
    {qlog : Cryptix.CertiFRI.Stark.Circuit Goldilocks → Nat} (hsh : Stark.shapeOkWith qlog sys P = true)
    (hsc : (selectActiveCircuits m.circuits p.active).ok = 1)
    (hsp : (selectActivePrep m.prepIndices p.active).ok = 1)
    {pinsM : ExtGlListList} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    (hpins : Stark.shardPinsOk sys P.active pins = true) {z0 : ExtGl} {lb : Nat}
    (hpo : (pinnedOpenings 1 z0 p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1) :
    Stage1ClaimsRel (pinnedOpenings 1 z0 p.logDegrees lb
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins := by
  obtain ⟨hst, hok⟩ := pinnedOpenings_stage1 hpo
  rw [hst]
  obtain ⟨hsplit, -⟩ := pinnedOpenings_parts hpo
  obtain ⟨hm, -⟩ := splitPins_spec _ _ pinsM pins.toList hsplit hpr
  rw [activeSel_eq hrel hchk hs hP.1 hsc hsp,
    zipWith_map_toList _ _ _ pins #[] (shardPinsOk_size hpins)] at hm
  obtain ⟨-, -, -, hs1⟩ := shapeOk_facts hsh
  refine stage1ClaimsRel_of_mains hok hP.2.2.2.2.2.2.2.2.2.1 hs1.symm ?_
  simp only [mainPinsList, pinnedFixedWidth_certSel]
  exact hm

/-- `stage1ClaimsRel_of_pinnedWith` with the shipped shape check. -/
theorem stage1ClaimsRel_of_pinned {m : SysKey} {k : Key} {sys : System Goldilocks Digest}
    (hrel : SysKeyRel m k) (hchk : k.check = true) (hs : k.toPinnedSystem = some sys)
    {p : StarkWire.ShardProof} {P : Wire.ShardProof} (hP : ShardRel p P)
    (hsh : Stark.shapeOk sys P = true)
    (hsc : (selectActiveCircuits m.circuits p.active).ok = 1)
    (hsp : (selectActivePrep m.prepIndices p.active).ok = 1)
    {pinsM : ExtGlListList} {pins : Array (Array GoldilocksExt3)} (hpr : ExtListListRel pinsM pins)
    (hpins : Stark.shardPinsOk sys P.active pins = true) {z0 : ExtGl} {lb : Nat}
    (hpo : (pinnedOpenings 1 z0 p.logDegrees lb (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).ok = 1) :
    Stage1ClaimsRel (pinnedOpenings 1 z0 p.logDegrees lb
      (selectActiveCircuits m.circuits p.active).circuits
      (selectActivePrep m.prepIndices p.active).prepIndices pinsM p.stage1Opened
      p.preprocessedOpened).stage1 sys P pins :=
  stage1ClaimsRel_of_pinnedWith (qlog := Stark.quotientLog) hrel hchk hs hP hsh hsc hsp hpr hpins
    hpo

end WireBridge
