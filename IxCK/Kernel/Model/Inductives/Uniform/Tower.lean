module

public import IxCK.Kernel.Model.Inductives.Uniform.RecLeaf
public import IxCK.Kernel.Model.Inductives.Uniform.LfpClause
public import IxCK.Kernel.Semantics.Tower.SumMk
public import IxCK.Kernel.Semantics.Tower.FixLeafI
public import IxCK.Kernel.Model.Annot.Laws
import IxCK.Kernel.Semantics.DenoteClosed
import IxCK.Kernel.Semantics.Tower.SumWire

@[expose] public section

/-!
# Closed `AnnotTerm` leaf spellings for uniform inductive blocks (`Tower`)

Spells every member former and constructor leaf of a `k`-member uniform inductive
block using **ONLY existing IxCK `BConst`s** (zero new `BConst`s!), together with
the `CapsOk` (`EtaLaw`, `UnitLaw`, `TowerEtaLaw`) derivations from `LfpClause`:

1. **`jointIdxAV` / `jointInjAV`**: tagged disjoint union of the `k` index sets
   `Σ' (tag : Nat), caseAVAt uI [idxTyAV (us 0) (Idss 0), …] 1 (.bvar 0)`
   reading directly to `SetModel.jointIdxSet uI k Is`!
2. **`depCaseAV`**: dependent case dispatch over `Nat` returning `idxSet c → Sort w`
   for `c < k`, handling heterogeneous index arities and universes cleanly.
3. **`uniformJointLfpAV` / `uniformFormerAV`**: spells member `m`'s former via
   `BConst.lfpFam` over `jointIdxAV`, proved fibrewise identical to `lfpTuple` via
   `SetModel.app_lfpFamSet_tagged_eq_lfpTuple`, `WellDenotedV`, and `Term.Closed`.
4. **`uniformCtorAV`**: spells constructor `j` via `sumMkAV`, `WellDenotedV`,
   `Term.Closed`, evaluating to `injW w j (if w = 0 then pt else mkTower (fs ++ [pt]))`.
5. **Capability laws (`uniform_eta_eq`, `uniform_unit_eq`, `uniform_projS_mkTower`)**:
   proves the value-level content of `EtaLaw`, `UnitLaw`, and `TowerEtaLaw`
   (`entry.off = 1`) for 1-constructor, 0-index members directly from `LfpClause`.
-/

namespace Ix.Kernel.Model.Uniform

open Ix.Kernel.Semantics
open Ix.Kernel.Model
open Ix.Kernel.SetModel
open Ix.Kernel.SetTheory
open Ix.Kernel.SetTheory.Tower
open Ix.Kernel.Term SetTheory
open Ix.Kernel.Semantics (AnnotTerm)
open Ix.Kernel (Mode Env Key Level LevelParam)

universe uv

variable {V : Type uv} [SetTheory V]

/-! ## Joint index space `jointIdxAV` and injection `jointInjAV` -/

/-- The list of `k` component index-tuple types at the parameter frame. -/
def compIdxTysAV (us : List Nat) (Idss : List (List AnnotTerm)) : List AnnotTerm :=
  (List.range Idss.length).map fun c => idxTyAV (us.getD c 0) (Idss.getD c [])

/-- **Joint index space**: `Σ' (tag : Nat), caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)`. -/
def jointIdxAV (uI : Nat) (us : List Nat) (Idss : List (List AnnotTerm)) : AnnotTerm :=
  .app (.app (.const .psigma [uI, uI]) natAV)
    (.lam (uI + 1) natAV (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)))

/-- **Joint index injection**: `psigmaMk.{uI, uI} Nat (λ tag, case ...) tag payload`
read at depth `d` above the parameter frame. -/
def jointInjAV (uI : Nat) (us : List Nat) (Idss : List (List AnnotTerm)) (d : Nat)
    (tag payload : AnnotTerm) : AnnotTerm :=
  AnnotTerm.mkAppN (.const .psigmaMk [uI, uI])
    [natAV, .lam (uI + 1) natAV (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0)),
     tag, payload]

/-- Component index validity premise for a `k`-member block at parameter frame `ρp`. -/
def CompIdxsOk (uI : Nat) (ρp : Nat → V) (us : List Nat) (Idss : List (List AnnotTerm)) : Prop :=
  uI ≠ 0 ∧
  ∀ c, c < Idss.length →
    us.getD c 0 ≤ uI ∧
    IdxOk (us.getD c 0) ρp (Idss.getD c []) ∧
    FieldsValid ρp (Idss.getD c [])

theorem compIdxTysAV_facts {uI : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} (h : CompIdxsOk uI ρp us Idss) :
    (∀ T ∈ compIdxTysAV us Idss,
      interp V ρp T ∈ˢ (univ uI : V) ∧ WellDenotedV V ρp T) ∧
    (∀ c, selFibre ρp (compIdxTysAV us Idss) c =
      truncIdx Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) c) := by
  constructor
  · intro T hT
    unfold compIdxTysAV at hT
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hT
    have hcl : c < Idss.length := List.mem_range.mp hc
    obtain ⟨hle, hok, hval⟩ := h.2 c hcl
    have hf := idxTyAV_facts hok
    refine ⟨univ_mono hle _ (by rw [hf.1]; exact hf.2.1), hf.2.2, ?_⟩
    exact towerBodyAV_validV hval
  · intro c
    unfold selFibre compIdxTysAV truncIdx
    by_cases hcl : c < Idss.length
    · rw [if_pos hcl]
      have hget : ((List.range Idss.length).map fun m =>
            idxTyAV (us.getD m 0) (Idss.getD m []))[c]? =
          some (idxTyAV (us.getD c 0) (Idss.getD c [])) := by
        rw [List.getElem?_map, List.getElem?_range hcl]; rfl
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, hget]
      exact (idxTyAV_facts (h.2 c hcl).2.1).1
    · rw [if_neg hcl]
      rw [List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_eq_none (by simp; omega)]
      rfl

theorem jointIdxAV_facts {uI : Nat} {ρp : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} (h : CompIdxsOk uI ρp us Idss) :
    interp V ρp (jointIdxAV uI us Idss) =
      jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) ∧
    interp V ρp (jointIdxAV uI us Idss) ∈ˢ (univ uI : V) ∧
    WellDenotedV V ρp (jointIdxAV uI us Idss) := by
  obtain ⟨hT, hsel⟩ := compIdxTysAV_facts h
  have hcase : ∀ k : V, k ∈ˢ (omega : V) →
      interp V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)) ∈ˢ (univ uI : V) ∧
      (∀ i, k = vnat i →
        interp V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)) =
          truncIdx Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) i) ∧
      WellDenotedV V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)) := by
    intro k hk
    have hf := caseAVAt_facts (w := uI) (Ts := compIdxTysAV us Idss) (d := 1) (k := .bvar 0)
      (σ := cons k ρp)
      (fun T hTm => by rw [shiftE_succ_cons, shiftE_zero_zero]; exact (hT T hTm).1)
      (fun T hTm => by rw [shiftE_succ_cons, shiftE_zero_zero]; exact (hT T hTm).2.1)
      trivial hk
    have hv : AnnotValid V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)) :=
      caseAVAt_validV (fun T hTm => by rw [shiftE_succ_cons, shiftE_zero_zero]; exact (hT T hTm).2.2)
        trivial
    refine ⟨hf.1, fun i hi => ?_, hf.2.2, hv⟩
    rw [hf.2.1 i hi, shiftE_succ_cons, shiftE_zero_zero, hsel i]
  have hfib : (lamR (uI + 1) omega fun k =>
        interp V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0)))
      ∈ˢ psigmaFibreSpace V uI omega :=
    lamR_mem fun k hk => (hcase k hk).1
  have hhom : (omega : V) ∈ˢ (univ uI : V) := omega_mem_univ_pos h.1
  have hinterp : interp V ρp (jointIdxAV uI us Idss) =
      jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) := by
    show SetTheory.app (SetTheory.app (psigmaV V uI uI) omega)
      (lamR (uI + 1) omega fun k =>
        interp V (cons k ρp) (caseAVAt uI (compIdxTysAV us Idss) 1 (.bvar 0))) = _
    rw [psigmaV_app V hhom hfib, natMax_self]
    unfold jointIdxSet sumSet
    refine sigma_congr fun k hk => ?_
    rw [app_lamR_pos (Nat.succ_ne_zero uI) hk]
    obtain ⟨i, rfl⟩ := mem_omega_iff.mp hk
    rw [(hcase _ hk).2.1 i rfl, natFibre_vnat]
  have hmem : interp V ρp (jointIdxAV uI us Idss) ∈ˢ (univ uI : V) := by
    rw [hinterp]
    refine sumSet_mem_univ h.1 fun m => ?_
    unfold truncIdx
    split
    · rename_i hm
      exact univ_mono (h.2 m hm).1 _ (idxTyAV_facts (h.2 m hm).2.1).2.1
    · exact empty_mem_univ uI
  have hps := psigmaV_ww_mem (V := V) uI
  refine ⟨hinterp, hmem, ?_, ?_⟩
  · show WellDenoted V ρp (.app (.app (.const .psigma [uI, uI]) natAV) _)
    rw [WellDenoted_app]
    refine ⟨?_, ?_, uI + 1, psigmaFibreSpace V uI omega, fun _ => (univ uI : V), ?_, hfib,
      fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    · rw [WellDenoted_app]
      exact ⟨trivial, trivial, uI + 1, univ uI,
        fun A => piR (uI + 1) (psigmaFibreSpace V uI A) fun _ => (univ uI : V),
        hps, hhom, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    · rw [WellDenoted_lam]
      exact ⟨trivial, fun k hk => (hcase k hk).2.2.1, fun _ => (univ uI : V),
        fun k hk => (hcase k hk).1, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    · show SetTheory.app (psigmaV V uI uI) omega ∈ˢ _
      exact app_mem_piR_pos (Nat.succ_ne_zero uI) hps hhom
  · show AnnotValid V ρp (.app (.app (.const .psigma [uI, uI]) natAV) _)
    rw [AnnotValid_app, AnnotValid_app, AnnotValid_lam]
    exact ⟨⟨trivial, trivial⟩, trivial, fun k hk => (hcase k hk).2.2.2⟩

theorem jointInjAV_facts {uI d c : Nat} {ρp σ : Nat → V} {us : List Nat}
    {Idss : List (List AnnotTerm)} {tag payload : AnnotTerm}
    (hsh : shiftE d 0 σ = ρp)
    (h : CompIdxsOk uI ρp us Idss)
    (hc : c < Idss.length)
    (htagV : interp V σ tag = vnat c) (htagOk : WellDenotedV V σ tag)
    (hpayMem : interp V σ payload ∈ˢ idxSet (us.getD c 0) ρp (Idss.getD c []))
    (hpayOk : WellDenotedV V σ payload) :
    interp V σ (jointInjAV uI us Idss d tag payload) = inj c (interp V σ payload) ∧
    interp V σ (jointInjAV uI us Idss d tag payload) ∈ˢ
      jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) ∧
    WellDenotedV V σ (jointInjAV uI us Idss d tag payload) := by
  obtain ⟨hT, hsel⟩ := compIdxTysAV_facts h
  have hcase : ∀ k : V, k ∈ˢ (omega : V) →
      interp V (cons k σ) (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0)) ∈ˢ (univ uI : V) ∧
      (∀ i, k = vnat i →
        interp V (cons k σ) (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0)) =
          truncIdx Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) i) ∧
      WellDenotedV V (cons k σ) (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0)) := by
    intro k hk
    have hsh' : shiftE (d + 1) 0 (cons k σ) = ρp := by rw [shiftE_succ_cons, hsh]
    have hf := caseAVAt_facts (w := uI) (Ts := compIdxTysAV us Idss) (d := d + 1) (k := .bvar 0)
      (σ := cons k σ)
      (fun T hTm => by rw [hsh']; exact (hT T hTm).1)
      (fun T hTm => by rw [hsh']; exact (hT T hTm).2.1)
      trivial hk
    have hv : AnnotValid V (cons k σ) (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0)) :=
      caseAVAt_validV (fun T hTm => by rw [hsh']; exact (hT T hTm).2.2) trivial
    refine ⟨hf.1, fun i hi => ?_, hf.2.2, hv⟩
    rw [hf.2.1 i hi, hsh', hsel i]
  let Bfn := lamR (uI + 1) omega fun k =>
    interp V (cons k σ) (caseAVAt uI (compIdxTysAV us Idss) (d + 1) (.bvar 0))
  have hBmem : Bfn ∈ˢ psigmaFibreSpace V uI omega := lamR_mem fun k hk => (hcase k hk).1
  have hhom : (omega : V) ∈ˢ (univ uI : V) := omega_mem_univ_pos h.1
  have htagOm : interp V σ tag ∈ˢ (omega : V) := by rw [htagV]; exact vnat_mem_omega c
  have hpayB : interp V σ payload ∈ˢ SetTheory.app Bfn (interp V σ tag) := by
    rw [app_lamR_pos (Nat.succ_ne_zero uI) htagOm, (hcase _ htagOm).2.1 c htagV]
    unfold truncIdx
    rw [if_pos hc]
    exact hpayMem
  have hinterp : interp V σ (jointInjAV uI us Idss d tag payload) = inj c (interp V σ payload) := by
    show SetTheory.app (SetTheory.app (SetTheory.app (SetTheory.app (psigmaMkV V uI uI) omega) Bfn)
      (interp V σ tag)) (interp V σ payload) = _
    rw [psigmaMkV_app V hhom hBmem htagOm hpayB, natMax_self, if_neg h.1, htagV]
    rfl
  have hmem : interp V σ (jointInjAV uI us Idss d tag payload) ∈ˢ
      jointIdxSet uI Idss.length (fun m => idxSet (us.getD m 0) ρp (Idss.getD m [])) := by
    rw [hinterp]
    exact inj_mem_jointIdxSet h.1 hc hpayMem
  have hmk := psigmaMkV_ww_mem (V := V) uI
  have hne : uI ≠ 0 := h.1
  refine ⟨hinterp, hmem, ?_, ?_⟩
  · show WellDenoted V σ (.app (.app (.app (.app (.const .psigmaMk [uI, uI]) natAV) _) tag) payload)
    have hmk1 : SetTheory.app (psigmaMkV V uI uI) omega ∈ˢ
        piR uI (psigmaFibreSpace V uI omega) (fun B =>
          piR uI omega (fun a =>
            piR uI (SetTheory.app B a) (fun _ => sigmaSet uI omega fun x => SetTheory.app B x))) :=
      app_mem_piR_pos hne hmk hhom
    have hmk2 : SetTheory.app (SetTheory.app (psigmaMkV V uI uI) omega) Bfn ∈ˢ
        piR uI omega (fun a =>
          piR uI (SetTheory.app Bfn a) (fun _ => sigmaSet uI omega fun x => SetTheory.app Bfn x)) :=
      app_mem_piR_pos hne hmk1 hBmem
    have hmk3 : SetTheory.app (SetTheory.app (SetTheory.app (psigmaMkV V uI uI) omega) Bfn)
        (interp V σ tag) ∈ˢ
        piR uI (SetTheory.app Bfn (interp V σ tag))
          (fun _ => sigmaSet uI omega fun x => SetTheory.app Bfn x) :=
      app_mem_piR_pos hne hmk2 htagOm
    rw [WellDenoted_app]
    refine ⟨?_, hpayOk.1, uI, SetTheory.app Bfn (interp V σ tag),
      fun _ => sigmaSet uI omega (fun x => SetTheory.app Bfn x), hmk3, hpayB, fun h0 => absurd h0 hne⟩
    rw [WellDenoted_app]
    refine ⟨?_, htagOk.1, uI, omega,
      fun a => piR uI (SetTheory.app Bfn a) fun _ => sigmaSet uI omega (fun x => SetTheory.app Bfn x),
      hmk2, htagOm, fun h0 => absurd h0 hne⟩
    rw [WellDenoted_app]
    refine ⟨?_, ?_, uI, psigmaFibreSpace V uI omega,
      fun B => piR uI omega fun a => piR uI (SetTheory.app B a) fun _ =>
        sigmaSet uI omega (fun x => SetTheory.app B x), hmk1, hBmem, fun h0 => absurd h0 hne⟩
    · rw [WellDenoted_app]
      exact ⟨trivial, trivial, uI, univ uI,
        fun A => piR uI (psigmaFibreSpace V uI A) fun B =>
          piR uI A fun a => piR uI (SetTheory.app B a) fun _ =>
            sigmaSet uI A (fun x => SetTheory.app B x),
        hmk, hhom, fun h0 => absurd h0 hne⟩
    · rw [WellDenoted_lam]
      exact ⟨trivial, fun k hk => (hcase k hk).2.2.1, fun _ => (univ uI : V),
        fun k hk => (hcase k hk).1, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
  · show AnnotValid V σ (.app (.app (.app (.app (.const .psigmaMk [uI, uI]) natAV) _) tag) payload)
    rw [AnnotValid_app, AnnotValid_app, AnnotValid_app, AnnotValid_app, AnnotValid_lam]
    exact ⟨⟨⟨⟨trivial, trivial⟩, trivial, fun k hk => (hcase k hk).2.2.2⟩, htagOk.2⟩, hpayOk.2⟩

/-! ## Dependent case dispatch (`depCaseAV`) for heterogeneous component operators -/

/-- Dependent motive `λ (tag : Nat), (caseAVAt uI Ts (d + 1) (.bvar 0)) → Sort w`. -/
def depCaseMotiveAV (uI w : Nat) (Ts : List AnnotTerm) (d : Nat) : AnnotTerm :=
  .lam (Nat.max uI (w + 1) + 1) natAV
    (.pi uI (w + 1) (caseAVAt uI Ts (d + 1) (.bvar 0)) (.sort w))

/-- **Dependent `Nat` case dispatch**: given component index types `Ts` and
corresponding component fibre functions `fs` (where `fs[c] : Ts[c] → Sort w`,
both read at `shiftE d 0 σ`), returns the `k`-th function in `caseAVAt uI Ts d k → Sort w`. -/
def depCaseAV (uI w : Nat) : List AnnotTerm → List AnnotTerm → Nat → AnnotTerm → AnnotTerm
  | [], _, _, _ => .lam (w + 1) (.const .empty [uI]) (.const .empty [w])
  | _, [], _, _ => .lam (w + 1) (.const .empty [uI]) (.const .empty [w])
  | T :: Ts, f :: fs, d, k =>
    natRecAV (Nat.max uI (w + 1)) (depCaseMotiveAV uI w (T :: Ts) d) (f.liftN d 0)
      (.lam (Nat.max uI (w + 1)) natAV
        (.lam (Nat.max uI (w + 1))
          (.pi uI (w + 1) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) (.sort w))
          (depCaseAV uI w Ts fs (d + 2) (.bvar 1)))) k

theorem depCaseMotiveAV_facts {uI w d : Nat} {Ts : List AnnotTerm} {σ : Nat → V}
    (hT : ∀ T ∈ Ts, interp V (shiftE d 0 σ) T ∈ˢ (univ uI : V) ∧
      WellDenotedV V (shiftE d 0 σ) T) :
    interp V σ (depCaseMotiveAV uI w Ts d) ∈ˢ natMotiveSpace V (Nat.max uI (w + 1)) ∧
    WellDenotedV V σ (depCaseMotiveAV uI w Ts d) ∧
    (∀ k, k ∈ˢ (omega : V) →
      SetTheory.app (interp V σ (depCaseMotiveAV uI w Ts d)) k =
        piR (w + 1) (interp V (cons k σ) (caseAVAt uI Ts (d + 1) (.bvar 0))) (fun _ => univ w)) := by
  let U := Nat.max uI (w + 1)
  have hcase : ∀ k : V, k ∈ˢ (omega : V) →
      interp V (cons k σ) (caseAVAt uI Ts (d + 1) (.bvar 0)) ∈ˢ (univ uI : V) ∧
      WellDenotedV V (cons k σ) (caseAVAt uI Ts (d + 1) (.bvar 0)) := by
    intro k hk
    have hsh : shiftE (d + 1) 0 (cons k σ) = shiftE d 0 σ := by rw [shiftE_succ_cons]
    have hf := caseAVAt_facts (w := uI) (Ts := Ts) (d := d + 1) (k := .bvar 0) (σ := cons k σ)
      (fun T hTm => by rw [hsh]; exact (hT T hTm).1)
      (fun T hTm => by rw [hsh]; exact (hT T hTm).2.1)
      trivial hk
    have hv := caseAVAt_validV (w := uI) (Ts := Ts) (d := d + 1) (kx := .bvar 0) (σ := cons k σ)
      (fun T hTm => by rw [hsh]; exact (hT T hTm).2.2) trivial
    exact ⟨hf.1, hf.2.2, hv⟩
  have hpiMem : ∀ k : V, k ∈ˢ (omega : V) →
      piR (w + 1) (interp V (cons k σ) (caseAVAt uI Ts (d + 1) (.bvar 0))) (fun _ => univ w)
        ∈ˢ (univ U : V) := by
    intro k hk
    exact piR_mem_univ (hcase k hk).1 (fun _ _ => univ_mem_univ w)
  refine ⟨lamR_mem hpiMem, ⟨?_, ?_⟩, fun k hk => ?_⟩
  · show WellDenoted V σ (.lam (U + 1) natAV _)
    rw [WellDenoted_lam]
    refine ⟨trivial, fun k hk => ?_, fun _ => univ U, fun k hk => hpiMem k hk,
      fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    rw [WellDenoted_pi]
    exact ⟨(hcase k hk).2.1, fun _ _ => trivial⟩
  · show AnnotValid V σ (.lam (U + 1) natAV _)
    rw [AnnotValid_lam]
    refine ⟨trivial, fun k hk => ?_⟩
    rw [AnnotValid_pi]
    exact ⟨(hcase k hk).2.2, fun _ _ => trivial, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
  · show SetTheory.app (lamR (U + 1) omega _) k = _
    rw [app_lamR_pos (Nat.succ_ne_zero U) hk]
    rfl

/-- **Dependent case dispatch facts**: at `k = vnat c` (`c < Ts.length`),
`depCaseAV` evaluates to `fs[c]`, lies in `piR (w + 1) (selFibre ... c) (fun _ => univ w)`,
and is `WellDenotedV`! -/
theorem depCaseAV_facts {uI w : Nat} :
    ∀ {Ts fs : List AnnotTerm} {d : Nat} {k : AnnotTerm} {σ : Nat → V},
      Ts.length = fs.length →
      (∀ T ∈ Ts, interp V (shiftE d 0 σ) T ∈ˢ (univ uI : V) ∧ WellDenotedV V (shiftE d 0 σ) T) →
      (∀ (i : Nat) (T f : AnnotTerm), Ts[i]? = some T → fs[i]? = some f →
        interp V (shiftE d 0 σ) f ∈ˢ piR (w + 1) (interp V (shiftE d 0 σ) T) (fun _ => univ w) ∧
        WellDenotedV V (shiftE d 0 σ) f) →
      WellDenotedV V σ k → interp V σ k ∈ˢ (omega : V) →
      interp V σ (depCaseAV uI w Ts fs d k) ∈ˢ
        piR (w + 1) (interp V σ (caseAVAt uI Ts d k)) (fun _ => univ w) ∧
      (∀ i, interp V σ k = vnat i → i < fs.length →
        interp V σ (depCaseAV uI w Ts fs d k) = interp V (shiftE d 0 σ) (fs.getD i default)) ∧
      WellDenotedV V σ (depCaseAV uI w Ts fs d k)
  | [], [], d, k, σ, _, _, _, _, _ => by
    have hempty : lamR (w + 1) (empty : V) (fun _ => (empty : V)) ∈ˢ
        piR (w + 1) (empty : V) (fun _ => univ w) :=
      lamR_mem fun x hx => absurd hx (not_mem_empty x)
    refine ⟨hempty, fun _ _ hi => absurd hi (Nat.not_lt_zero _), ?_, ?_⟩
    · show WellDenoted V σ (.lam (w + 1) (.const .empty [uI]) (.const .empty [w]))
      rw [WellDenoted_lam]
      exact ⟨trivial, fun _ _ => trivial, fun _ => univ w, fun _ _ => empty_mem_univ w,
        fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩
    · show AnnotValid V σ (.lam (w + 1) (.const .empty [uI]) (.const .empty [w]))
      rw [AnnotValid_lam]
      exact ⟨trivial, fun _ _ => trivial⟩
  | [], _ :: _, _, _, _, hlen, _, _, _, _ => by simp at hlen
  | _ :: _, [], _, _, _, hlen, _, _, _, _ => by simp at hlen
  | T :: Ts, f :: fs, d, k, σ, hlen, hT, hf, hkOk, hkOm => by
    let U := Nat.max uI (w + 1)
    have hlen' : Ts.length = fs.length := by simpa using hlen
    have hM := depCaseMotiveAV_facts (uI := uI) (w := w) (d := d) hT
    have hcase0 : interp V (cons natzero σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) =
        interp V (shiftE d 0 σ) T := by
      have hc := (caseAVAt_facts (w := uI) (Ts := T :: Ts) (d := d + 1) (k := .bvar 0)
        (σ := cons natzero σ)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').1)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').2.1)
        trivial natzero_mem).2.1 0 (by simp [natzero, vnat])
      rw [hc, shiftE_succ_cons]; rfl
    have hcaseS : ∀ b : V, b ∈ˢ (omega : V) →
        interp V (cons (natsucc b) σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) =
        interp V (cons b σ) (caseAVAt uI Ts (d + 1) (.bvar 0)) := by
      intro b hb
      obtain ⟨i, rfl⟩ := mem_omega_iff.mp hb
      have h1 := (caseAVAt_facts (w := uI) (Ts := T :: Ts) (d := d + 1) (k := .bvar 0)
        (σ := cons (natsucc (vnat i)) σ)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').1)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').2.1)
        trivial (natsucc_mem hb)).2.1 (i + 1) (by simp [natsucc, vnat])
      have h2 := (caseAVAt_facts (w := uI) (Ts := Ts) (d := d + 1) (k := .bvar 0)
        (σ := cons (vnat i) σ)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' (.tail _ hT')).1)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' (.tail _ hT')).2.1)
        trivial hb).2.1 i rfl
      rw [h1, h2, shiftE_succ_cons, shiftE_succ_cons]
      rfl
    have hf0 := hf 0 T f rfl rfl
    have hz : interp V σ (f.liftN d 0) ∈ˢ SetTheory.app (interp V σ (depCaseMotiveAV uI w (T :: Ts) d)) natzero := by
      rw [hM.2.2 natzero natzero_mem, hcase0, interp_liftN]
      exact hf0.1
    have hinner : ∀ (a b : V), b ∈ˢ (omega : V) →
        interp V (cons a (cons b σ)) (depCaseAV uI w Ts fs (d + 2) (.bvar 1)) ∈ˢ
          piR (w + 1) (interp V (cons (natsucc b) σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0))) (fun _ => univ w) ∧
        (∀ i, b = vnat i → i < fs.length →
          interp V (cons a (cons b σ)) (depCaseAV uI w Ts fs (d + 2) (.bvar 1)) =
            interp V (shiftE d 0 σ) (fs.getD i default)) ∧
        WellDenotedV V (cons a (cons b σ)) (depCaseAV uI w Ts fs (d + 2) (.bvar 1)) := by
      intro a b hb
      have hih := depCaseAV_facts (uI := uI) (w := w) (Ts := Ts) (fs := fs) (d := d + 2) (k := .bvar 1)
        (σ := cons a (cons b σ)) hlen'
        (fun T' hT' => by rw [shiftE_step]; exact hT T' (.tail _ hT'))
        (fun i T' f' hiT hif => by
          rw [shiftE_step]; exact hf (i + 1) T' f' (by simpa using hiT) (by simpa using hif))
        ⟨trivial, trivial⟩ (by rw [interp_bvar]; exact hb)
      rw [shiftE_step] at hih
      have hce : interp V (cons a (cons b σ)) (caseAVAt uI Ts (d + 2) (.bvar 1)) =
          interp V (cons (natsucc b) σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) := by
        rw [hcaseS b hb]
        obtain ⟨i, rfl⟩ := mem_omega_iff.mp hb
        have h1 := (caseAVAt_facts (w := uI) (Ts := Ts) (d := d + 2) (k := .bvar 1)
          (σ := cons a (cons (vnat i) σ))
          (fun T' hT' => by rw [shiftE_step]; exact (hT T' (.tail _ hT')).1)
          (fun T' hT' => by rw [shiftE_step]; exact (hT T' (.tail _ hT')).2.1)
          trivial (by rw [interp_bvar]; exact hb)).2.1 i rfl
        have h2 := (caseAVAt_facts (w := uI) (Ts := Ts) (d := d + 1) (k := .bvar 0)
          (σ := cons (vnat i) σ)
          (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' (.tail _ hT')).1)
          (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' (.tail _ hT')).2.1)
          trivial hb).2.1 i rfl
        rw [h1, h2, shiftE_step, shiftE_succ_cons]
      rw [hce] at hih
      exact ⟨hih.1, fun i hi hlt => hih.2.1 i (by rw [interp_bvar]; exact hi) hlt, hih.2.2⟩
    let stepAV := AnnotTerm.lam U natAV
      (.lam U (.pi uI (w + 1) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) (.sort w))
        (depCaseAV uI w Ts fs (d + 2) (.bvar 1)))
    have hsMem : interp V σ stepAV ∈ˢ natStepSpace V U (interp V σ (depCaseMotiveAV uI w (T :: Ts) d)) := by
      refine lamR_mem fun b hb => ?_
      rw [hM.2.2 b hb, hM.2.2 (natsucc b) (natsucc_mem hb)]
      exact lamR_mem fun a _ => (hinner a b hb).1
    have hcaseK : SetTheory.app (interp V σ (depCaseMotiveAV uI w (T :: Ts) d)) (interp V σ k) =
        piR (w + 1) (interp V σ (caseAVAt uI (T :: Ts) d k)) (fun _ => univ w) := by
      rw [hM.2.2 _ hkOm]
      obtain ⟨i, hi⟩ := mem_omega_iff.mp hkOm
      have h1 := (caseAVAt_facts (w := uI) (Ts := T :: Ts) (d := d + 1) (k := .bvar 0)
        (σ := cons (interp V σ k) σ)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').1)
        (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').2.1)
        trivial hkOm).2.1 i hi
      have h2 := (caseAVAt_facts (w := uI) (Ts := T :: Ts) (d := d) (k := k) (σ := σ)
        (fun T' hT' => (hT T' hT').1) (fun T' hT' => (hT T' hT').2.1)
        hkOk.1 hkOm).2.1 i hi
      rw [h1, h2, shiftE_succ_cons]
    have hstepWd : WellDenotedV V σ stepAV := by
      have hcaseB : ∀ b : V, b ∈ˢ (omega : V) →
          WellDenotedV V (cons b σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) ∧
          interp V (cons b σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0)) ∈ˢ (univ uI : V) := by
        intro b hb
        have hf' := caseAVAt_facts (w := uI) (Ts := T :: Ts) (d := d + 1) (k := .bvar 0) (σ := cons b σ)
          (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').1)
          (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').2.1)
          trivial hb
        have hv' := caseAVAt_validV (w := uI) (Ts := T :: Ts) (d := d + 1) (kx := .bvar 0) (σ := cons b σ)
          (fun T' hT' => by rw [shiftE_succ_cons]; exact (hT T' hT').2.2) trivial
        exact ⟨⟨hf'.2.2, hv'⟩, hf'.1⟩
      constructor
      · show WellDenoted V σ (.lam U natAV (.lam U _ _))
        rw [WellDenoted_lam]
        refine ⟨trivial, fun b hb => ?_,
          fun b => piR U (piR (w + 1) (interp V (cons b σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0))) (fun _ => univ w))
            (fun _ => piR (w + 1) (interp V (cons (natsucc b) σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0))) (fun _ => univ w)),
          fun b hb => lamR_mem fun a _ => (hinner a b hb).1,
          fun h0 => absurd h0 (by simp [U])⟩
        rw [WellDenoted_lam]
        refine ⟨by rw [WellDenoted_pi]; exact ⟨(hcaseB b hb).1.1, fun _ _ => trivial⟩,
          fun a _ => (hinner a b hb).2.2.1,
          fun _ => piR (w + 1) (interp V (cons (natsucc b) σ) (caseAVAt uI (T :: Ts) (d + 1) (.bvar 0))) (fun _ => univ w),
          fun a _ => (hinner a b hb).1,
          fun h0 => absurd h0 (by simp [U])⟩
      · show AnnotValid V σ (.lam U natAV (.lam U _ _))
        rw [AnnotValid_lam]
        refine ⟨trivial, fun b hb => ?_⟩
        rw [AnnotValid_lam]
        refine ⟨by rw [AnnotValid_pi]; exact ⟨(hcaseB b hb).1.2, fun _ _ => trivial, fun h0 => absurd h0 (Nat.succ_ne_zero _)⟩,
          fun a _ => (hinner a b hb).2.2.2⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hm := natRecAV_mem hM.1 hz hsMem hkOm
      rwa [hcaseK] at hm
    · intro i hi hlt
      show interp V σ (natRecAV U (depCaseMotiveAV uI w (T :: Ts) d) (f.liftN d 0) stepAV k) = _
      rw [interp_natRecAV hM.1 hz hsMem hkOm, hi, natrec_vnat]
      cases i with
      | zero =>
        simp only [natIter, interp_liftN, List.getD_cons_zero]
      | succ i =>
        have hprev : natIter (interp V σ (f.liftN d 0)) (interp V σ stepAV) i ∈ˢ
            SetTheory.app (interp V σ (depCaseMotiveAV uI w (T :: Ts) d)) (vnat i) := by
          have hni := natRecAV_mem (k := numeralAV i) hM.1 hz hsMem
            (by rw [interp_numeralAV]; exact vnat_mem_omega i)
          rw [interp_natRecAV (k := numeralAV i) hM.1 hz hsMem
            (by rw [interp_numeralAV]; exact vnat_mem_omega i),
            interp_numeralAV, natrec_vnat] at hni
          exact hni
        simp only [natIter]
        have hstep1 : SetTheory.app (SetTheory.app (interp V σ stepAV) (vnat i))
            (natIter (interp V σ (f.liftN d 0)) (interp V σ stepAV) i) =
            interp V (cons (natIter (interp V σ (f.liftN d 0)) (interp V σ stepAV) i) (cons (vnat i) σ))
              (depCaseAV uI w Ts fs (d + 2) (.bvar 1)) := by
          show SetTheory.app (SetTheory.app (lamR U omega fun b => lamR U _ fun a => _) (vnat i)) _ = _
          rw [app_lamR_pos (by simp [U]) (vnat_mem_omega i)]
          rw [hM.2.2 (vnat i) (vnat_mem_omega i)] at hprev
          simp only [interp_pi, interp_sort]
          rw [app_lamR_pos (by simp [U]) hprev]
        rw [hstep1, (hinner _ (vnat i) (vnat_mem_omega i)).2.1 i rfl (by simpa using hlt)]
        rfl
    · exact natRecAV_wellDenoted hM.2.1.1
        (by rw [WellDenoted_liftN]; exact hf0.2.1) hstepWd.1 hkOk.1 hM.1 hz hsMem hkOm
    · exact natRecAV_validV hM.2.1.2 (by rw [AnnotValid_liftN]; exact hf0.2.2) hstepWd.2 hkOk.2

/-! ## Capability laws (`EtaLaw`, `UnitLaw`, `TowerEtaLaw`) from `LfpClause` -/

/-- `projS j (mkTower (fs ++ [pt])) = fs.getD j pt` for every `j < fs.length`. -/
theorem projS_mkTower_append_pt :
    ∀ (fs : List V) (j : Nat), j < fs.length →
      projS j (mkTower (fs ++ [pt])) = fs.getD j pt
  | [], _, hj => by simp at hj
  | f :: fs, 0, _ => by
    simp [mkTower, projS, sfst_spair]
  | f :: fs, j + 1, hj => by
    simp only [List.cons_append, mkTower, projS, ssnd_spair, List.getD_cons_succ]
    exact projS_mkTower_append_pt fs j (by simpa using hj)

/-- `projS (j + 1) (inj 0 (mkTower (fs ++ [pt]))) = fs.getD j pt` for `j < fs.length`. -/
theorem projS_succ_inj_zero_mkTower (fs : List V) {j : Nat} (hj : j < fs.length) :
    projS (j + 1) (inj 0 (mkTower (fs ++ [pt]))) = fs.getD j pt := by
  show projS j (ssnd (spair (vnat 0) (mkTower (fs ++ [pt])))) = _
  rw [ssnd_spair]
  exact projS_mkTower_append_pt fs j hj

/-- **Rebuilding a 1-constructor, 0-index member from its `projS (j + 1)` fields**:
discharges `TowerEtaLaw` (`entry.off = 1`) and `EtaLaw` directly from `LfpClause`! -/
theorem uniform_eta_of_lfpClause {md : Mode} {env : Env md} {m : EnvModel V env}
    {D : LfpDatum V md} (hL : LfpClause m.acval D)
    {ψ : LevelParam → Nat} {mm : Nat} (hmm : mm < D.k)
    (h1c : D.nctors mm = 1) (h0i : D.ids mm ψ = [])
    (hinj : ∀ fs : List V, D.inj ψ mm 0 fs =
      injW (D.w ψ) 0 (if D.w ψ = 0 then pt else mkTower (fs ++ [pt])))
    {ρ : Nat → V} {ps : List V} (hspP : SpineFit ρ (D.params ψ) ps)
    (hρp : Sat V (D.params ψ).reverse (consList ps ρ))
    (hctor0 : D.w ψ = 0 → ∀ xs : List V,
      (ps ++ xs).foldl SetTheory.app (interp V ρ (m.acval (D.ctorName mm 0) ψ)) = pt)
    {x : V} (hx : x ∈ˢ app (D.carrier ψ (consList ps ρ) mm) pt) :
    x = (ps ++ (List.range (D.fields ψ mm 0).length).map fun j => projS (j + 1) x).foldl
          SetTheory.app (interp V ρ (m.acval (D.ctorName mm 0) ψ)) := by
  have hht : pt ∈ˢ D.idx ψ (consList ps ρ) mm := by
    unfold LfpDatum.idx idxSet
    rw [h0i]; exact pt_mem_unitSet
  have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hL.kN
  obtain ⟨j, fs, hfit, rfl⟩ := hL.carrier_case hρp hmmN hht hx
  have hj0 : j = 0 := by have := hfit.1; omega
  subst hj0
  have hfslen : fs.length = (D.fields ψ mm 0).length := hfit.2.1.length_eq
  by_cases hw0 : D.w ψ = 0
  · rw [hL.mkZero ψ hw0 mm 0 fs, hctor0 hw0]
  · have hctor := hL.ctor mm hmmN 0 ψ ρ ps fs pt hspP hht hfit
    have hfs_eq : (List.range (D.fields ψ mm 0).length).map
        (fun j => projS (j + 1) (D.inj ψ mm 0 fs)) = fs := by
      rw [hinj fs, if_neg hw0, injW_pos hw0]
      apply List.ext_getElem
      · simp [hfslen]
      · intro i h1 h2
        simp only [List.getElem_map, List.getElem_range]
        rw [projS_succ_inj_zero_mkTower fs (by omega),
          List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2, Option.getD_some]
    rw [hfs_eq, hctor]

/-- **Unit-like subsingleton law**: for a 1-constructor, 0-index, 0-field member
(e.g. `PUnit`, `True`, `Unit`), any two elements of the carrier are equal! -/
theorem uniform_unit_of_lfpClause {md : Mode} {env : Env md} {m : EnvModel V env}
    {D : LfpDatum V md} (hL : LfpClause m.acval D)
    {ψ : LevelParam → Nat} {mm : Nat} (hmm : mm < D.k)
    (h1c : D.nctors mm = 1) (h0i : D.ids mm ψ = []) (h0f : D.fields ψ mm 0 = [])
    {ρp : Nat → V} (hρp : Sat V (D.params ψ).reverse ρp)
    {x y : V} (hx : x ∈ˢ app (D.carrier ψ ρp mm) pt) (hy : y ∈ˢ app (D.carrier ψ ρp mm) pt) :
    x = y := by
  have hht : pt ∈ˢ D.idx ψ ρp mm := by
    unfold LfpDatum.idx idxSet
    rw [h0i]; exact pt_mem_unitSet
  have hmmN : mm < D.N := Nat.lt_of_lt_of_le hmm hL.kN
  obtain ⟨jx, fsx, hfx, rfl⟩ := hL.carrier_case hρp hmmN hht hx
  obtain ⟨jy, fsy, hfy, rfl⟩ := hL.carrier_case hρp hmmN hht hy
  have hjx : jx = 0 := by have := hfx.1; omega
  have hjy : jy = 0 := by have := hfy.1; omega
  subst hjx; subst hjy
  have hnilx : fsx = [] := List.eq_nil_of_length_eq_zero (by rw [hfx.2.1.length_eq, h0f]; rfl)
  have hnily : fsy = [] := List.eq_nil_of_length_eq_zero (by rw [hfy.2.1.length_eq, h0f]; rfl)
  rw [hnilx, hnily]

end Ix.Kernel.Model.Uniform
