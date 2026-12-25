import IxCCAiur.Compression.CompressWrapPure

/-! # Pure Canonical FRI Fold Schedule (`WireBridge.CanonicalSchedule`)

Mathlib-free, CertiFRI-free mirror of Plonky3 / `Cryptix.CertiFRI.foldSchedule` shared by both the
in-circuit refinement mirror (`Refine.Lenient`, `Refine.Outer.StarkShrinkNarrowRefines`) and the
CertiFRI wire bridge (`WireBridge.ShapeChecks.schedule_eq_scheduleOfShape_multi`).

1. `logArityForRoundNat`, `foldScheduleFromNat`, `foldScheduleNat`: verbatim natural-number mirror
   of `Cryptix.CertiFRI.{logArityForRound, foldScheduleFrom, foldSchedule}`.
2. `canonicalScheduleOk`: checks that a proof's per-round `arities` equal `foldScheduleNat` on the
   strictly descending distinct heights `collectHeightsDesc logDegrees logBlowup .nil` down to
   `logBlowup + logFinalPolyLen` under cap `maxLogArity`.
3. Structural invariants of `insertHeightDesc` and `collectHeightsDesc`: strict descent
   (`List.Pairwise (· > ·)`), exact membership characterization, and uniqueness of strictly
   decreasing lists with identical elements. -/

set_option autoImplicit false

namespace WireBridge

open StarkWire CompressWrapPure

/-- Log-arity of one FRI commit round (`Cryptix.CertiFRI.logArityForRound`). -/
def logArityForRoundNat (logHeight : Nat) (nextInput : Option Nat)
    (logFinalHeight maxLogArity : Nat) : Nat :=
  let toTarget := logHeight - logFinalHeight
  let maxFold :=
    match nextInput with
    | none => toTarget
    | some next => min (logHeight - next) toTarget
  min maxFold maxLogArity

/-- Fuelled canonical FRI fold schedule from `logHeight` down to `logFinalHeight`
(`Cryptix.CertiFRI.foldScheduleFrom`). -/
def foldScheduleFromNat (logFinalHeight maxLogArity : Nat) :
    (fuel logHeight : Nat) → (pending : List Nat) → List Nat
  | 0, _, _ => []
  | fuel + 1, logHeight, pending =>
    if logHeight ≤ logFinalHeight then []
    else
      let logArity := logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity
      let folded := logHeight - logArity
      let pending' := if pending.head? = some folded then pending.tail else pending
      logArity :: foldScheduleFromNat logFinalHeight maxLogArity fuel folded pending'

/-- Canonical FRI fold schedule for strictly descending `inputLogHeights`
(`Cryptix.CertiFRI.foldSchedule`). -/
def foldScheduleNat (inputLogHeights : List Nat) (logFinalHeight maxLogArity : Nat) : List Nat :=
  match inputLogHeights with
  | [] => []
  | tallest :: rest =>
    foldScheduleFromNat logFinalHeight maxLogArity (tallest - logFinalHeight) tallest rest

/-- Convert a `NatList` to a `List Nat` (identical to `WireBridge.natListToList`, without
pulling `CertiFri` into `Refine.Lenient`). -/
def natListToL : NatList → List Nat
  | .nil => []
  | .cons x xs => x :: natListToL xs

/-- Canonical FRI fold-schedule predicate (`D3` §2 / M1):
the proof's per-round `arities` equal `foldScheduleNat` on the strictly descending distinct
heights `collectHeightsDesc logDegrees logBlowup .nil`, with final height
`logBlowup + logFinalPolyLen` and cap `maxLogArity`. -/
def canonicalScheduleOk (logDegrees : NatList) (logBlowup logFinalPolyLen maxLogArity : Nat)
    (arities : NatList) : Bool :=
  natListToL arities ==
    foldScheduleNat (natListToL (collectHeightsDesc logDegrees logBlowup .nil))
      (logBlowup + logFinalPolyLen) maxLogArity

/-! ## Strict-descent and membership invariants of `insertHeightDesc` / `collectHeightsDesc` -/

theorem mem_natListToL_insertHeightDesc (hs : NatList) (lh y : Nat) :
    y ∈ natListToL (insertHeightDesc hs lh) ↔ y = lh ∨ y ∈ natListToL hs := by
  induction hs with
  | nil => simp [insertHeightDesc, natListToL]
  | cons h rest ih =>
    unfold insertHeightDesc
    split
    · rename_i heq
      have hhl : h = lh := beq_iff_eq.mp heq
      subst hhl
      simp only [natListToL, List.mem_cons]
      constructor
      · exact fun hm => Or.inr hm
      · rintro (rfl | hm)
        · exact Or.inl rfl
        · exact hm
    · split
      · simp [natListToL]
      · simp only [natListToL, List.mem_cons, ih]
        constructor
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)
        · rintro (rfl | rfl | hm)
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr hm)

theorem pairwise_gt_insertHeightDesc {hs : NatList} (lh : Nat)
    (hp : (natListToL hs).Pairwise (· > ·)) :
    (natListToL (insertHeightDesc hs lh)).Pairwise (· > ·) := by
  induction hs with
  | nil => simp [insertHeightDesc, natListToL]
  | cons h rest ih =>
    simp only [natListToL, List.pairwise_cons] at hp
    unfold insertHeightDesc
    split
    · exact List.pairwise_cons.mpr hp
    · split
      · rename_i hne hlt
        simp only [natListToL, List.pairwise_cons]
        refine ⟨?_, hp⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · omega
        · have := hp.1 x hx
          omega
      · rename_i hne hlt
        have hgt : lh < h := by
          have : h ≠ lh := by intro he; exact hne (beq_iff_eq.mpr he)
          omega
        simp only [natListToL, List.pairwise_cons]
        refine ⟨?_, ih hp.2⟩
        intro x hx
        rw [mem_natListToL_insertHeightDesc] at hx
        rcases hx with rfl | hx
        · exact hgt
        · exact hp.1 x hx

theorem mem_natListToL_collectHeightsDesc (lds : NatList) (logBlowup : Nat) (acc : NatList)
    (y : Nat) :
    y ∈ natListToL (collectHeightsDesc lds logBlowup acc) ↔
      (∃ d ∈ natListToL lds, y = d + logBlowup) ∨ y ∈ natListToL acc := by
  induction lds generalizing acc with
  | nil => simp [collectHeightsDesc, natListToL]
  | cons ld rest ih =>
    simp only [collectHeightsDesc, ih, mem_natListToL_insertHeightDesc, natListToL, List.mem_cons]
    constructor
    · rintro (⟨d, hd, rfl⟩ | rfl | ha)
      · exact Or.inl ⟨d, Or.inr hd, rfl⟩
      · exact Or.inl ⟨ld, Or.inl rfl, rfl⟩
      · exact Or.inr ha
    · rintro (⟨d, rfl | hd, rfl⟩ | ha)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl ⟨d, hd, rfl⟩
      · exact Or.inr (Or.inr ha)

theorem pairwise_gt_collectHeightsDesc (lds : NatList) (logBlowup : Nat) (acc : NatList)
    (hp : (natListToL acc).Pairwise (· > ·)) :
    (natListToL (collectHeightsDesc lds logBlowup acc)).Pairwise (· > ·) := by
  induction lds generalizing acc with
  | nil => exact hp
  | cons ld rest ih =>
    exact ih (insertHeightDesc acc (ld + logBlowup)) (pairwise_gt_insertHeightDesc _ hp)

theorem pairwise_gt_collectHeightsDesc_nil (lds : NatList) (logBlowup : Nat) :
    (natListToL (collectHeightsDesc lds logBlowup .nil)).Pairwise (· > ·) :=
  pairwise_gt_collectHeightsDesc lds logBlowup .nil (by simp [natListToL])

theorem mem_collectHeightsDesc_nil (lds : NatList) (logBlowup y : Nat) :
    y ∈ natListToL (collectHeightsDesc lds logBlowup .nil) ↔
      ∃ d ∈ natListToL lds, y = d + logBlowup := by
  simpa [natListToL] using mem_natListToL_collectHeightsDesc lds logBlowup .nil y

/-- Two strictly decreasing lists of natural numbers with the same elements are identical. -/
theorem eq_of_pairwise_gt_mem_iff : ∀ {l₁ l₂ : List Nat},
    l₁.Pairwise (· > ·) → l₂.Pairwise (· > ·) → (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => absurd ((h y).mpr List.mem_cons_self) (List.not_mem_nil)
  | x :: _, [], _, _, h => absurd ((h x).mp List.mem_cons_self) (List.not_mem_nil)
  | x :: xs, y :: ys, hp₁, hp₂, h => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hxy : x = y := by
      have hx : x ∈ y :: ys := (h x).mp List.mem_cons_self
      have hy : y ∈ x :: xs := (h y).mpr List.mem_cons_self
      rcases List.mem_cons.mp hx with rfl | hx'
      · rfl
      · rcases List.mem_cons.mp hy with rfl | hy'
        · rfl
        · have h1 := hp₂.1 x hx'
          have h2 := hp₁.1 y hy'
          omega
    subst hxy
    congr 1
    refine eq_of_pairwise_gt_mem_iff hp₁.2 hp₂.2 fun z => ?_
    constructor
    · intro hz
      have hne : z ≠ x := by have := hp₁.1 z hz; omega
      rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · exact absurd rfl hne
      · exact hz'
    · intro hz
      have hne : z ≠ x := by have := hp₂.1 z hz; omega
      rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem _ hz)) with rfl | hz'
      · exact absurd rfl hne
      · exact hz'

/-- `foldScheduleFromNat` is independent of excess fuel once `logHeight - logFinalHeight ≤ fuel`. -/
theorem foldScheduleFromNat_fuel_irrel {logFinalHeight maxLogArity : Nat} (hcap : 0 < maxLogArity) :
    ∀ (f₁ f₂ logHeight : Nat) (pending : List Nat),
      logHeight - logFinalHeight ≤ f₁ →
      logHeight - logFinalHeight ≤ f₂ →
      pending.Pairwise (· > ·) →
      (∀ x ∈ pending, x < logHeight) →
      foldScheduleFromNat logFinalHeight maxLogArity f₁ logHeight pending =
        foldScheduleFromNat logFinalHeight maxLogArity f₂ logHeight pending
  | 0, 0, _, _, _, _, _, _ => rfl
  | 0, _ + 1, logHeight, pending, hf₁, _, _, _ => by
    have hle : logHeight ≤ logFinalHeight := by omega
    simp [foldScheduleFromNat, hle]
  | _ + 1, 0, logHeight, pending, _, hf₂, _, _ => by
    have hle : logHeight ≤ logFinalHeight := by omega
    simp [foldScheduleFromNat, hle]
  | f₁ + 1, f₂ + 1, logHeight, pending, hf₁, hf₂, hsorted, hbelow => by
    unfold foldScheduleFromNat
    by_cases hdone : logHeight ≤ logFinalHeight
    · simp [hdone]
    · simp only [hdone, ↓reduceIte]
      have hpos : 0 < logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity := by
        unfold logArityForRoundNat
        cases hp : pending with
        | nil =>
          simp only [List.head?_nil]
          exact Nat.lt_min.mpr ⟨by omega, hcap⟩
        | cons next rest =>
          have hlt := hbelow next (by rw [hp]; exact List.mem_cons_self)
          simp only [List.head?_cons]
          exact Nat.lt_min.mpr ⟨Nat.lt_min.mpr ⟨by omega, by omega⟩, hcap⟩
      have hle_target : logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity ≤
          logHeight - logFinalHeight := by
        unfold logArityForRoundNat
        cases pending.head? with
        | none => exact Nat.min_le_left _ _
        | some next => exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_right _ _)
      have hpend :
          (if pending.head? = some
                (logHeight - logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity)
              then pending.tail else pending).Pairwise (· > ·) ∧
            ∀ x ∈ (if pending.head? = some
                (logHeight - logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity)
              then pending.tail else pending),
              x < logHeight - logArityForRoundNat logHeight pending.head? logFinalHeight maxLogArity := by
        cases pending with
        | nil => simp
        | cons next rest =>
          have hnext : logArityForRoundNat logHeight (some next) logFinalHeight maxLogArity ≤
              logHeight - next := by
            unfold logArityForRoundNat
            exact Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          have hlt : next < logHeight := hbelow next List.mem_cons_self
          rw [List.pairwise_cons] at hsorted
          simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
          split
          · refine ⟨hsorted.2, fun x hx => ?_⟩
            have := hsorted.1 x hx; omega
          · rename_i hne
            refine ⟨List.pairwise_cons.mpr hsorted, fun x hx => ?_⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · have := hsorted.1 x hx; omega
      congr 1
      exact foldScheduleFromNat_fuel_irrel hcap f₁ f₂ _ _ (by omega) (by omega) hpend.1 hpend.2

/-- info: 'WireBridge.eq_of_pairwise_gt_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eq_of_pairwise_gt_mem_iff

/-- info: 'WireBridge.foldScheduleFromNat_fuel_irrel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foldScheduleFromNat_fuel_irrel

end WireBridge
