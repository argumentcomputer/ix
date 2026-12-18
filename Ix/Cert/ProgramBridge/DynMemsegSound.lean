import Ix.Cert.ProgramBridge.DynMemsegSoundStep

set_option autoImplicit false

/-! # Tier C Headline: `zeroVars` Upper Bound from a Satisfying Row

`zeroVars_contains_false_of_row`: if a row `ρ` satisfies every `zeros` constraint consumed by
`BoolAnalysis` (`RowSatZeros`) and `ρ p ≢ 0 (mod p)`, then column `p` is NOT in
`(BoolAnalysis.build nodes zeros affs).zeroVars`. So any dominating positive column with a
nonzero witness value survives `ba.dropZeroVars`.

The proof runs the per-row invariant (`RowSound`, `TriSound`, `LinSound`, `ZwoSound`) through
the initial zero scan of `buildInner` (`assumedOne = none`), `sortPairs`, and
`buildInnerFixpoint` (`DynMemsegSoundStep`). It works on `Copy.innerCopy`
(`= buildInner` by `Copy.buildInner_eq_copy`). -/

namespace Ix.Cert.ProgramBridge.DynamicMemsegCert

open Ix.Cert.MultiStark
open Ix.Cert.MultiStark.AdmissionSpec
open BoolAnalysis
open Copy

variable {ρ : Nat → Nat}

/-! ## Section 1: Initial Zero Scan -/

/-- Invariant of the initial zero scan `(st, tripleZeros, linearZeros)`. -/
def ScanInv (ρ : Nat → Nat) (s : BuildState × Array (Nat × Nat × Nat) × Array Affine) : Prop :=
  RowSound ρ s.1 ∧ TriSound ρ s.1 s.2.1 ∧ LinSound ρ s.2.2

theorem factor_zero {fs : Array Affine} (h : ∃ f ∈ fs.toList, ev ρ f = 0) :
    ∃ i, i < fs.size ∧ ev ρ fs[i]! = 0 := by
  obtain ⟨f, hf, h0⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  have hi' : i < fs.size := by simpa using hi
  refine ⟨i, hi', ?_⟩
  rw [getElem!_pos fs i hi']
  simpa using h0

theorem scanTriJp_sound {fs : Array Affine}
    (h0 : ev ρ fs[0]! = 0 ∨ ev ρ fs[1]! = 0 ∨ ev ρ fs[2]! = 0) (tz : Array (Nat × Nat × Nat))
    (lz : Array Affine) (st : BuildState) (hs : ScanInv ρ (st, tz, lz)) :
    ScanInv ρ (scanTriJp fs tz lz () st false).run.value := by
  obtain ⟨h, htz, hlz⟩ := hs
  dsimp only at h htz hlz
  unfold scanTriJp
  simp only [Bool.not_false, ↓reduceIte]
  obtain ⟨h0', hm0, hg0, hl0⟩ := internSt_sound h fs[0]!
  generalize internSt st fs[0]! = r0 at h0' hm0 hg0 hl0 ⊢
  obtain ⟨i0, t0⟩ := r0
  dsimp only at h0' hm0 hg0 hl0 ⊢
  obtain ⟨h1', hm1, hg1, hl1⟩ := internSt_sound h0' fs[1]!
  generalize internSt t0 fs[1]! = r1 at h1' hm1 hg1 hl1 ⊢
  obtain ⟨i1, t1⟩ := r1
  dsimp only at h1' hm1 hg1 hl1 ⊢
  obtain ⟨h2', hm2, hg2, hl2⟩ := internSt_sound h1' fs[2]!
  generalize internSt t1 fs[2]! = r2 at h2' hm2 hg2 hl2 ⊢
  obtain ⟨i2, t2⟩ := r2
  dsimp only at h2' hm2 hg2 hl2 ⊢
  have e0 := (hm1.trans hm2).affs i0 hl0
  have e1 := hm2.affs i1 hl1
  refine ⟨h2', ?_, hlz⟩
  intro t ht
  have ht' : t ∈ (tz.push (i0, i1, i2)).toList := ht
  rw [Array.toList_push, List.mem_append, List.mem_singleton] at ht'
  rcases ht' with ht' | rfl
  · exact (htz.mono (hm0.trans (hm1.trans hm2))) t ht'
  · refine ⟨e0.1, e1.1, hl2, ?_⟩
    show ev ρ t2.affs[i0]! = 0 ∨ ev ρ t2.affs[i1]! = 0 ∨ ev ρ t2.affs[i2]! = 0
    rw [e0.2, hg0, e1.2, hg1, hg2]
    exact h0

theorem scanBody_sound {nodes : Array NodeView} {zeros : Array Nat}
    {affs : Array (Option Affine)} (hrow : RowSatZeros nodes zeros affs ρ) (z : Nat)
    (hz : z ∈ zeros.toList) (s : BuildState × Array (Nat × Nat × Nat) × Array Affine)
    (hs : ScanInv ρ s) : ScanInv ρ (scanBody nodes affs none z s).run.value := by
  obtain ⟨st, tz, lz⟩ := s
  obtain ⟨h, htz, hlz⟩ := hs
  dsimp only at h htz hlz
  unfold scanBody
  dsimp only
  split
  · rename_i tc fs hcm
    split
    · rename_i hcond
      have htc : tc = 0 ∧ fs.all Affine.isCurOnly = true := by
        simpa [Bool.and_eq_true, beq_iff_eq] using hcond
      have hprod := hrow z hz fs (by rw [hcm, htc.1]) htc.2
      obtain ⟨i, hi, hi0⟩ := factor_zero (prodEval_zero ρ _ hprod)
      split
      · rename_i h1
        have hsz : fs.size = 1 := by simpa using h1
        have h0 : ev ρ fs[0]! = 0 := by
          have : i = 0 := by omega
          subst this
          exact hi0
        split
        · rename_i v hv
          exact ⟨h.setZero v (singleVar_zero hv h0), htz, hlz⟩
        · split
          · refine ⟨h, htz, fun l hl => ?_⟩
            have hl' : l ∈ (lz.push fs[0]!).toList := hl
            rw [Array.toList_push, List.mem_append, List.mem_singleton] at hl'
            rcases hl' with hl' | rfl
            · exact hlz l hl'
            · exact h0
          · exact ⟨h, htz, hlz⟩
      · split
        · rename_i h2
          have hsz : fs.size = 2 := by simpa using h2
          have h01 : ev ρ fs[0]! = 0 ∨ ev ρ fs[1]! = 0 := by
            rcases i with _ | _ | i
            · exact Or.inl hi0
            · exact Or.inr hi0
            · omega
          obtain ⟨hr, hm⟩ := recordPairSt_sound h fs[0]! fs[1]! h01
          generalize recordPairSt st fs[0]! fs[1]! = r at hr hm ⊢
          obtain ⟨f, st'⟩ := r
          exact ⟨hr, htz.mono hm, hlz⟩
        · split
          · rename_i h3
            have hsz : fs.size = 3 := by simpa using h3
            have h012 : ev ρ fs[0]! = 0 ∨ ev ρ fs[1]! = 0 ∨ ev ρ fs[2]! = 0 := by
              rcases i with _ | _ | _ | i
              · exact Or.inl hi0
              · exact Or.inr (Or.inl hi0)
              · exact Or.inr (Or.inr hi0)
              · omega
            exact scanTriJp_sound h012 tz lz st ⟨h, htz, hlz⟩
          · exact ⟨h, htz, hlz⟩
    · exact ⟨h, htz, hlz⟩
  · exact ⟨h, htz, hlz⟩

/-! ## Section 2: `buildInner` with `assumedOne = none` -/

/-- The first interned affine of `buildInner` (`Affine.constant 0`, marked boolean). -/
theorem init_sound : RowSound ρ (markBoolSt ({} : BuildState) (Affine.constant 0)).2 := by
  have h0 : ({} : BuildState).internMap[Affine.constant 0]? = none := rawMapEmpty_getElem? _
  have hI : internSt ({} : BuildState) (Affine.constant 0) =
      (0, { internMap := (rawMapEmpty : Std.HashMap.Raw Affine Nat).insert (Affine.constant 0) 0,
            affs := #[Affine.constant 0], isBool := #[false] }) := by
    unfold internSt
    rw [h0]
    rfl
  have hM : (markBoolSt ({} : BuildState) (Affine.constant 0)).2 =
      { internMap := (rawMapEmpty : Std.HashMap.Raw Affine Nat).insert (Affine.constant 0) 0,
        affs := #[Affine.constant 0], isBool := #[true] } := by
    unfold markBoolSt
    rw [hI]
    rfl
  have hbs := (markBoolSt_spec ({} : BuildState) (Affine.constant 0) bsInv_empty).1
  rw [hM] at hbs ⊢
  refine ⟨hbs, by decide, ev_zero ρ, rawSetEmpty_wf, fun c hc => ?_, fun id hid => ?_,
    fun p hp => by cases hp⟩
  · rw [rawSetEmpty_contains] at hc
    cases hc
  · have hlt := lt_of_getElem!_true hid
    have : id = 0 := by simp at hlt; omega
    subst this
    exact Or.inl (ev_zero ρ)


set_option hygiene false in
/-- One `bind` of the `buildInner` tail: the loop result is irrelevant to `zeroVars`. -/
local macro "tail_step" : tactic => `(tactic|
  (refine id_run_bind_of (R := fun _ => True)
      (Q := fun ba : BoolAnalysis => ba.zeroVars.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0)
      trivial ?_
   intro _ _
   try extract_lets (config := { underBinder := false })))

/-- Every `zeroVars` column of the top-level analysis vanishes on any row satisfying the zeros. -/
theorem build_zeroVars_sound {nodes : Array NodeView} {zeros : Array Nat}
    {affs : Array (Option Affine)} (hrow : RowSatZeros nodes zeros affs ρ) (c : Nat) :
    (BoolAnalysis.build nodes zeros affs).zeroVars.contains c = true →
      ρ c % GOLDILOCKS_P_NAT = 0 := by
  unfold BoolAnalysis.build
  delta BoolAnalysis.buildInner
  extract_lets (config := { underBinder := false }) one st
  have hi0 : RowSound ρ (markBoolSt st (Affine.constant 0)).2 := init_sound
  split
  rename_i f0 s0 heq0
  rw [heq0] at hi0
  have hi1 := (markBoolSt_sound hi0 one (Or.inr (ev_one ρ))).1
  split
  rename_i f1 s1 heq1
  rw [heq1] at hi1
  extract_lets (config := { underBinder := false }) st1 tz0 lz0
  refine id_run_bind_of (R := ScanInv ρ)
    (Q := fun ba : BoolAnalysis => ba.zeroVars.contains c = true → ρ c % GOLDILOCKS_P_NAT = 0)
    ?_ ?_
  · refine forIn_array_inv (ScanInv ρ) _ _ _ ⟨hi1, ⟨(fun t ht => by
        have ht' : t ∈ ([] : List (Nat × Nat × Nat)) := ht
        cases ht'), (fun l hl => by
        have hl' : l ∈ ([] : List Affine) := hl
        cases hl')⟩⟩ ?_
    intro z hz s hs
    show ScanInv ρ (scanBody nodes affs none z s).run.value
    exact scanBody_sound hrow z hz s hs
  intro r hr
  extract_lets (config := { underBinder := false }) stA sB tzA lzA le0 stS bpl bal zf
  have hS : RowSound ρ stS := sortPairs_sound hr.1
  have htzS : TriSound ρ stS tzA := hr.2.1.mono (sortPairs_spec _ hr.1.bs).2
  have hfx := buildInnerFixpoint_sound none bpl bal zf tzA lzA hr.2.2 128 true 0 0 stS le0 le0 hS
    (MapSetInv.empty _) htzS
  split
  rename_i stF leF zwF heqF
  rw [heqF] at hfx
  extract_lets (config := { underBinder := false })
  tail_step
  tail_step
  tail_step
  tail_step
  tail_step
  rename_i jp
  split
  case isFalse hne => exact absurd rfl hne
  tail_step
  dsimp (config := { zeta := false }) only [jp]
  try extract_lets (config := { underBinder := false })
  tail_step
  tail_step
  tail_step
  tail_step
  tail_step
  tail_step
  exact hfx.1.zeros c

/-! ## Section 3: Headline -/

/-- **Tier C headline.** On any row satisfying the consumed zeros, a column with a nonzero value is
not in `(BoolAnalysis.build nodes zeros affs).zeroVars`. -/
theorem zeroVars_contains_false_of_row {nodes : Array NodeView} {zeros : Array Nat}
    {affs : Array (Option Affine)} (hrow : RowSatZeros nodes zeros affs ρ) {p : Nat}
    (hp : ρ p % GOLDILOCKS_P_NAT ≠ 0) :
    (BoolAnalysis.build nodes zeros affs).zeroVars.contains p = false := by
  cases h : (BoolAnalysis.build nodes zeros affs).zeroVars.contains p
  · rfl
  · exact absurd (build_zeroVars_sound hrow p h) hp

/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.build_zeroVars_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms build_zeroVars_sound
/-- info: 'Ix.Cert.ProgramBridge.DynamicMemsegCert.zeroVars_contains_false_of_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroVars_contains_false_of_row

end Ix.Cert.ProgramBridge.DynamicMemsegCert
