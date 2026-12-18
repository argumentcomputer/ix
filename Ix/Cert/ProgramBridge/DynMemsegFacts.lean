import Ix.Cert.ProgramBridge.DynMemsegBuild

set_option autoImplicit false

/-! # Base-Scan Facts of `BoolAnalysis.build`

The initial loop over `zeros` (`BI.loop1`, with `assumedOne = none`) records every two-factor
zero row `fs[0] * fs[1] = 0` (both factors current-row affines) through `recordPairSt`. This file
proves that the loop preserves `BSInv`, is `BSMono`, and leaves, for each such row, both product
pairs and the booleans of `recordPairMarkedBools` in the state; `sortPairs` keeps all of it.
Those are exactly the base facts at the input of `buildInnerFixpoint`. -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis

/-- What the base scan records for the zero row `z`. -/
def ZeroFact (nodes : Array NodeView) (affs : Array (Option Affine)) (z : Nat) (st : BuildState) :
    Prop :=
  ∀ (tc : Nat) (fs : Array Affine), collectMulFactorsExt nodes z affs = some (tc, fs) → tc = 0 →
    fs.all Affine.isCurOnly = true → fs.size = 2 →
    StHasPair st fs[0]! fs[1]! ∧ StHasPair st fs[1]! fs[0]! ∧
      ∀ x ∈ recordPairMarkedBools fs[0]! fs[1]!, StHasBool st x

theorem ZeroFact.mono {nodes : Array NodeView} {affs : Array (Option Affine)} {z : Nat}
    {s1 s2 : BuildState} (h : ZeroFact nodes affs z s1) (hm : BSMono s1 s2) :
    ZeroFact nodes affs z s2 := by
  intro tc fs hc htc hall hsz
  obtain ⟨h1, h2, h3⟩ := h tc fs hc htc hall hsz
  exact ⟨h1.mono hm, h2.mono hm, fun x hx => (h3 x hx).mono hm⟩

/-- `ZeroFact` holds vacuously when the row is not a two-factor current-row zero. -/
private theorem zeroFact_of_not {nodes : Array NodeView} {affs : Array (Option Affine)} {z : Nat}
    {st : BuildState} {tc : Nat} {fs : Array Affine} (hc : collectMulFactorsExt nodes z affs = some (tc, fs))
    (hnot : ¬ (tc = 0 ∧ fs.all Affine.isCurOnly = true ∧ fs.size = 2)) : ZeroFact nodes affs z st := by
  intro tc' fs' hc' htc hall hsz
  rw [hc] at hc'
  cases hc'
  exact absurd ⟨htc, hall, hsz⟩ hnot

/-- One step of the base scan. -/
theorem loop1_step (nodes : Array NodeView) (affs : Array (Option Affine)) (z : Nat)
    (s : BuildState × Array (Nat × Nat × Nat) × Array Affine) (hs : BSInv s.1) :
    ∃ s', (BI.loop1 nodes affs none z s).run = .yield s' ∧ BSInv s'.1 ∧ BSMono s.1 s'.1 ∧
      ZeroFact nodes affs z s'.1 := by
  obtain ⟨st, tz, lz⟩ := s
  dsimp only at hs ⊢
  unfold BI.loop1
  dsimp only
  cases hc : collectMulFactorsExt nodes z affs with
  | none =>
    refine ⟨_, rfl, hs, BSMono.refl _, ?_⟩
    intro tc fs hc'
    rw [hc] at hc'
    cases hc'
  | some p =>
    obtain ⟨tc, fs⟩ := p
    dsimp only
    by_cases h1 : (tc == 0 && fs.all Affine.isCurOnly) = true
    · simp only [Bool.and_eq_true, beq_iff_eq] at h1
      obtain ⟨htc, hall⟩ := h1
      have h1' : (tc == 0 && fs.all Affine.isCurOnly) = true := by simp [htc, hall]
      simp only [h1', ↓reduceIte]
      by_cases h2 : (fs.size == 1) = true
      · have hne : ¬ (tc = 0 ∧ fs.all Affine.isCurOnly = true ∧ fs.size = 2) := by
          simp only [beq_iff_eq] at h2; omega
        simp only [h2, ↓reduceIte]
        split
        · obtain ⟨hz, hmz⟩ := setZero_spec st (st.zeroVars.insert _) hs
          exact ⟨_, rfl, hz, hmz, zeroFact_of_not hc hne⟩
        · split
          · exact ⟨_, rfl, hs, BSMono.refl _, zeroFact_of_not hc hne⟩
          · exact ⟨_, rfl, hs, BSMono.refl _, zeroFact_of_not hc hne⟩
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : (fs.size == 2) = true
        · simp only [h3, ↓reduceIte]
          have hsz : fs.size = 2 := by simpa using h3
          obtain ⟨hi, hm, hp1, hp2, hb⟩ := recordPairSt_props st fs[0]! fs[1]! hs
          generalize recordPairSt st fs[0]! fs[1]! = r at hi hm hp1 hp2 hb ⊢
          obtain ⟨_, st'⟩ := r
          refine ⟨_, rfl, hi, hm, ?_⟩
          intro tc' fs' hc' _ _ _
          rw [hc] at hc'
          cases hc'
          exact ⟨hp1, hp2, hb⟩
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          have hne : ¬ (tc = 0 ∧ fs.all Affine.isCurOnly = true ∧ fs.size = 2) := by
            simp only [beq_iff_eq] at h3; omega
          by_cases h4 : (fs.size == 3) = true
          · simp only [h4, ↓reduceIte, Bool.not_false]
            obtain ⟨hi0, hm0, -, -⟩ := internSt_spec st fs[0]! hs
            generalize internSt st fs[0]! = r0 at hi0 hm0 ⊢
            obtain ⟨i0, t0⟩ := r0
            obtain ⟨hi1, hm1, -, -⟩ := internSt_spec t0 fs[1]! hi0
            generalize internSt t0 fs[1]! = r1 at hi1 hm1 ⊢
            obtain ⟨i1, t1⟩ := r1
            obtain ⟨hi2, hm2, -, -⟩ := internSt_spec t1 fs[2]! hi1
            generalize internSt t1 fs[2]! = r2 at hi2 hm2 ⊢
            obtain ⟨i2, t2⟩ := r2
            exact ⟨_, rfl, hi2, (hm0.trans hm1).trans hm2, zeroFact_of_not hc hne⟩
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, hs, BSMono.refl _, zeroFact_of_not hc hne⟩
    · have hne : ¬ (tc = 0 ∧ fs.all Affine.isCurOnly = true ∧ fs.size = 2) := by
        intro ⟨htc, hall, _⟩
        exact h1 (by simp [htc, hall])
      simp only [h1, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, hs, BSMono.refl _, zeroFact_of_not hc hne⟩

/-- The whole base scan. -/
theorem loop1_run (nodes : Array NodeView) (affs : Array (Option Affine)) (zeros : Array Nat)
    (init : BuildState × Array (Nat × Nat × Nat) × Array Affine) (hi : BSInv init.1) :
    BSInv (forIn zeros init (BI.loop1 nodes affs none)).run.1 ∧
      BSMono init.1 (forIn zeros init (BI.loop1 nodes affs none)).run.1 ∧
      ∀ z ∈ zeros.toList, ZeroFact nodes affs z (forIn zeros init (BI.loop1 nodes affs none)).run.1 := by
  rw [← Array.forIn_toList]
  have hP := forIn_list_inv
    (fun s : BuildState × Array (Nat × Nat × Nat) × Array Affine => BSInv s.1 ∧ BSMono init.1 s.1)
    zeros.toList init (BI.loop1 nodes affs none) ⟨hi, BSMono.refl _⟩ (fun z _ s hs => by
      obtain ⟨s', hst, hi', hm', -⟩ := loop1_step nodes affs z s hs.1
      rw [hst]
      exact ⟨hi', hs.2.trans hm'⟩)
  refine ⟨hP.1, hP.2, fun z0 hz0 => ?_⟩
  exact forIn_list_witness
    (fun s : BuildState × Array (Nat × Nat × Nat) × Array Affine => BSInv s.1)
    (fun s => ZeroFact nodes affs z0 s.1) zeros.toList init (BI.loop1 nodes affs none) hi
    (fun z _ s hs => by
      obtain ⟨s', hst, hi', -, -⟩ := loop1_step nodes affs z s hs
      exact ⟨s', hst, hi'⟩)
    (fun z _ s s' hs hq hst => by
      obtain ⟨s'', hst', -, hm', -⟩ := loop1_step nodes affs z s hs
      rw [hst] at hst'
      cases hst'
      exact hq.mono hm')
    z0 hz0
    (fun s s' hs hst => by
      obtain ⟨s'', hst', -, -, hz⟩ := loop1_step nodes affs z0 s hs
      rw [hst] at hst'
      cases hst'
      exact hz)

/-- `BSInv` of the initial state `markBoolSt (markBoolSt {} 0) 1`. -/
theorem bsInv_s1 : BSInv (markBoolSt (markBoolSt {} (Affine.constant 0)).2 (Affine.constant 1)).2 :=
  (markBoolSt_spec _ _ (markBoolSt_spec _ _ bsInv_empty).1).1

/-- Base facts at the input of `buildInnerFixpoint`: `BSInv` and every two-factor zero row. -/
theorem base_facts (nodes : Array NodeView) (affs : Array (Option Affine)) (zeros : Array Nat)
    (s1 : BuildState) (hs1 : BSInv s1) :
    BSInv (sortPairs (forIn zeros (s1, #[], #[]) (BI.loop1 nodes affs none)).run.1) ∧
      ∀ z ∈ zeros.toList,
        ZeroFact nodes affs z (sortPairs (forIn zeros (s1, #[], #[]) (BI.loop1 nodes affs none)).run.1) := by
  obtain ⟨hi, -, hz⟩ := loop1_run nodes affs zeros (s1, #[], #[]) hs1
  obtain ⟨hi', hm'⟩ := sortPairs_spec _ hi
  exact ⟨hi', fun z hzm => (hz z hzm).mono hm'⟩

end Ix.Cert.ProgramBridge.DynamicMemsegCert
