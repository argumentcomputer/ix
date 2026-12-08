import IxCC.Anf.Proof.Pass.Closures
import IxCC.Sem.SimConst

/-! # First-order value refinement through the ANF middle end

The standard `Sem.Refines` statements on `Anf.Program` fix the `Lang` input
type to `Nat × List Nat` (every argument is a `Nat` literal). Every middle-end
pass's value relation (`Convert.Proof.VR`, `WalkProof.WV`, `Prune.Proof.RV`,
`Rel.Ident.IdV`, `Defun.Proof.DV`, `Defun.Narrow.Proof.ValOk`/`ClosOk`,
`DeadParam.Proof.DV`) already relates **all first-order constructor values**
(`lit`, `box`, and `.con (.src c)` recursively).

This module defines `isFirstOrderVal`, lifts each pass of `Anf.Pipeline.run`
and `Anf.Pipeline.closures` to arbitrary first-order argument lists, and
composes them into:

- `Anf.Pipeline.Proof.run_refines_fo` (`Lam.Program` → `Anf.Program`),
- `Anf.Pipeline.Proof.closures_refines_fo` (`Anf.Program` → `Anf.Program`, on
  exact declared counts).
-/

set_option autoImplicit false

namespace IxCC.Anf

open IxCC.Sem (Result Behaviour ClockMono Sim SimUpTo Obs later behaviour)
open IxCC.Anf.Rel (Pw)

/-! ## First-order ANF values and their Lam mirror -/

/-- A first-order value built purely from literals, erased `.box`, source
constructors `.con (.src c)`, and native arrays `.con .arr`. -/
def isFirstOrderVal : Val → Bool
  | .lit _ => true
  | .box => true
  | .con (.src _) fs => fs.attach.all fun ⟨v, _⟩ => isFirstOrderVal v
  | .con .arr fs => fs.attach.all fun ⟨v, _⟩ => isFirstOrderVal v
  | .con _ _ => false
  | .clos .. => false

theorem isFirstOrderVal_con_src {c : Src.CId} {fs : List Val} :
    isFirstOrderVal (.con (.src c) fs) = true ↔ ∀ v ∈ fs, isFirstOrderVal v = true := by
  simp only [isFirstOrderVal, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

theorem isFirstOrderVal_con_arr {fs : List Val} :
    isFirstOrderVal (.con .arr fs) = true ↔ ∀ v ∈ fs, isFirstOrderVal v = true := by
  simp only [isFirstOrderVal, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

/-- The Lam value mirroring a first-order ANF value. -/
def lamOfFO : Val → Lam.Val
  | .lit l => .lit l
  | .box => .box
  | .con c fs => .con c (fs.attach.map fun ⟨v, _⟩ => lamOfFO v)
  | .clos .. => .box

theorem lamOfFO_con (c : Key.CtorKey) (fs : List Val) :
    lamOfFO (.con c fs) = .con c (fs.map lamOfFO) := by
  simp only [lamOfFO]
  congr 1
  induction fs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (lamOfFO x :: ·) (by simp [List.attach])

/-! ## Lifting first-order values into any structural relation -/

/-- Any relation with `.lit`, `.box`, and `.con` relates every first-order
value to itself. -/
theorem firstOrderVal_rel {R : Val → Val → Prop}
    (hlit : ∀ l, R (.lit l) (.lit l)) (hbox : R .box .box)
    (hcon : ∀ c fs, Pw R fs fs → R (.con c fs) (.con c fs)) :
    ∀ v, isFirstOrderVal v = true → R v v
  | .lit l, _ => hlit l
  | .box, _ => hbox
  | .con (.src c) fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_src.1 h
    refine hcon (.src c) fs ?_
    exact aux fs fun v hv => firstOrderVal_rel hlit hbox hcon v (hfs v hv)
  | .con .arr fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_arr.1 h
    refine hcon .arr fs ?_
    exact aux fs fun v hv => firstOrderVal_rel hlit hbox hcon v (hfs v hv)
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, R v v) → Pw R fs fs
    | [], _ => .nil
    | x :: xs, h => .cons (h x List.mem_cons_self) (aux xs fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem firstOrderVals_pw {R : Val → Val → Prop}
    (hlit : ∀ l, R (.lit l) (.lit l)) (hbox : R .box .box)
    (hcon : ∀ c fs, Pw R fs fs → R (.con c fs) (.con c fs)) :
    ∀ {xs : List Val}, (∀ v ∈ xs, isFirstOrderVal v = true) → Pw R xs xs
  | [], _ => .nil
  | x :: _, h =>
    .cons (firstOrderVal_rel hlit hbox hcon x (h x List.mem_cons_self))
      (firstOrderVals_pw hlit hbox hcon fun v hv => h v (List.mem_cons_of_mem _ hv))

/-- Lifting first-order ANF values into `Convert.Proof.VR`. -/
theorem firstOrderVal_convertVR {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ v, isFirstOrderVal v = true → Convert.Proof.VR A G (lamOfFO v) v
  | .lit l, _ => by simp only [lamOfFO]; exact .lit
  | .box, _ => by simp only [lamOfFO]; exact .box
  | .con (.src c) fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_src.1 h
    rw [lamOfFO_con]
    exact .con (aux fs fun v hv => firstOrderVal_convertVR v (hfs v hv))
  | .con .arr fs, h => by
    have hfs : ∀ v ∈ fs, isFirstOrderVal v = true := isFirstOrderVal_con_arr.1 h
    rw [lamOfFO_con]
    exact .con (aux fs fun v hv => firstOrderVal_convertVR v (hfs v hv))
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, Convert.Proof.VR A G (lamOfFO v) v) →
      Convert.Proof.VRs A G (fs.map lamOfFO) fs
    | [], _ => .nil
    | x :: xs, h =>
      .cons (h x List.mem_cons_self) (aux xs fun v hv => h v (List.mem_cons_of_mem _ hv))

theorem firstOrderVals_convertVRs {A : Convert.Arities} {G : Src.NatMap Lam.ModesOk.GInfo} :
    ∀ {xs : List Val}, (∀ v ∈ xs, isFirstOrderVal v = true) →
      Convert.Proof.VRs A G (xs.map lamOfFO) xs
  | [], _ => .nil
  | x :: _, h =>
    .cons (firstOrderVal_convertVR x (h x List.mem_cons_self))
      (firstOrderVals_convertVRs fun v hv => h v (List.mem_cons_of_mem _ hv))

/-! ## Running a root on arbitrary argument values -/

/-- Run root `idx` of ANF program `P` on value arguments `xs`. -/
def runAt (P : Program) (idx : Nat) (xs : List Val) (k : Nat) : Result Val :=
  match P.roots[idx]? with
  | some r => Anf.run P k r xs
  | none => .stuck

theorem runAt_mono (P : Program) (idx : Nat) (xs : List Val) : ClockMono (runAt P idx xs) := by
  unfold runAt
  cases P.roots[idx]? with
  | none => exact ClockMono.const _
  | some r => exact run_mono P r xs

/-- Observable behaviour of ANF program `P` at root `idx` on `xs`. -/
noncomputable def behavAt (P : Program) (idx : Nat) (xs : List Val) : Behaviour (Option Obs) :=
  behaviour fun k => (runAt P idx xs k).map obsV

/-- Observable behaviour of Lam program `L` at root `idx` on `xs`. -/
def lamRunAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) (k : Nat) : Result Lam.Val :=
  match L.roots[idx]? with
  | some r => Lam.run L k r xs
  | none => .stuck

theorem lamRunAt_mono (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) :
    ClockMono (lamRunAt L idx xs) := by
  unfold lamRunAt
  cases L.roots[idx]? with
  | none => exact ClockMono.const _
  | some r => exact Lam.run_mono (P := L) r xs

noncomputable def lamBehavAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) : Behaviour (Option Obs) :=
  behaviour fun k => (lamRunAt L idx xs k).map Lam.Erase.Proof.obsV

/-- Refinement between ANF programs at root `idx` on argument values `xs`. -/
def RefinesFOAt (P Q : Program) (idx : Nat) (xs : List Val) : Prop :=
  Behaviour.Refines Eq (behavAt P idx xs) (behavAt Q idx xs)

theorem RefinesFOAt.refl (P : Program) (idx : Nat) (xs : List Val) : RefinesFOAt P P idx xs :=
  Behaviour.Refines.refl (fun _ => rfl)

theorem RefinesFOAt.trans {P Q R : Program} {idx : Nat} {xs : List Val}
    (h1 : RefinesFOAt P Q idx xs) (h2 : RefinesFOAt Q R idx xs) : RefinesFOAt P R idx xs :=
  (Behaviour.Refines.trans h1 h2).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

theorem refinesFOAt_of_sim {P Q : Program} {idx : Nat} {xs : List Val}
    {R : Val → Val → Prop} {f : Nat → Nat}
    (hobs : ∀ v w, R v w → obsV v = obsV w)
    (hsim : Sim R f (runAt P idx xs) (runAt Q idx xs)) :
    RefinesFOAt P Q idx xs :=
  (hsim.map_eq hobs).refines
    (ClockMono.bind (runAt_mono P idx xs) fun _ => ClockMono.const _)
    (ClockMono.bind (runAt_mono Q idx xs) fun _ => ClockMono.const _)

private theorem sim_stuck {α β : Type} {R : α → β → Prop} {f : Nat → Nat} (c₂ : Nat → Result β) :
    Sim R f (fun _ => (.stuck : Result α)) c₂ where
  forward _ _ := ⟨0, .stuck⟩
  timeout _ h := nomatch h

/-! ## Pass 1: `Anf.Convert` -/

theorem convert_refines_fo {L : Lam.Program} {Q : Program} (h : convert L = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavAt L idx (xs.map lamOfFO)) (behavAt Q idx xs) := by
  obtain ⟨S, rfl, rfl⟩ := Convert.Proof.Setting.exists h
  have hsim : Sim S.V (fun k => k + 1) (lamRunAt S.L idx (xs.map lamOfFO)) (runAt S.Q idx xs) := by
    unfold lamRunAt runAt
    rw [S.roots]
    cases hr : S.L.roots[idx]? with
    | none => exact sim_stuck _
    | some g =>
      exact S.run_sim (List.mem_of_getElem? hr) (firstOrderVals_convertVRs hfo)
  exact (hsim.map_eq fun _ _ hvw => Convert.Proof.vr_obs hvw).refines
    (ClockMono.bind (lamRunAt_mono S.L idx (xs.map lamOfFO)) fun _ => ClockMono.const _)
    (ClockMono.bind (runAt_mono S.Q idx xs) fun _ => ClockMono.const _)

/-! ## Pass 2/3/4: `WalkProof` (`Shrink`, `Inline`, `Specialize`, `refines_of_globals`) -/

theorem walkProof_refines_fo {P Q : Program} {Valid Xc}
    (H : WalkProof.Hyp P Q Valid Xc) (hroots : Q.roots = P.roots)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs := by
  refine refinesFOAt_of_sim (R := WalkProof.WV Q Valid Xc) (f := id)
    (fun _ _ h => WalkProof.obs h) ?_
  unfold runAt
  rw [hroots]
  cases P.roots[idx]? with
  | none => exact sim_stuck _
  | some r =>
    have hxs := firstOrderVals_pw (R := WalkProof.WV Q Valid Xc)
      WalkProof.structural.lit WalkProof.structural.box
      (fun c fs h => WalkProof.structural.con c fs fs h) hfo
    exact SimUpTo.sim fun n =>
      Rel.run_simUpTo WalkProof.structural (WalkProof.levels H n).2.2.2 (WalkProof.levels H n).2.1 r hxs

theorem walkProg_refines_fo {P Q : Program} {Valid} (H : WalkProof.WalkProg P Q Valid)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs :=
  walkProof_refines_fo H.hyp H.roots idx xs hfo

theorem refines_of_globals_fo {P Q : Program} (hroots : Q.roots = P.roots)
    (hknown : Q.known = P.known) (hg : ∀ g, Q.global? g = P.global? g)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs :=
  walkProg_refines_fo (Valid := fun _ _ _ _ => False)
    { roots := hroots, known := hknown
      globals := fun g gd h => ⟨gd, by rw [hg, h], rfl, .inl rfl⟩
      suffix := fun _ _ _ _ _ _ h _ _ => h, cknown := fun _ _ _ _ h => h.elim
      cglob := fun _ _ _ _ h => h.elim, cbody := fun _ _ _ _ h => h.elim
      cdisp := fun _ _ _ _ h => h.elim, inl := fun _ _ _ _ _ h => h.elim
      noRed := fun _ _ _ _ h => h.elim } idx xs hfo

private theorem shrink_stage_refines_fo {P0 : Program} {p : Shrink.Params}
    (h0 : P0.GlobalsBelow) {cert : Shrink.Cert} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ i, RefinesFOAt P0 (Shrink.Proof.stage P0 p cert i) idx xs
  | 0 => RefinesFOAt.refl _ _ _
  | i + 1 =>
    (shrink_stage_refines_fo h0 idx xs hfo i).trans
      (walkProg_refines_fo (Shrink.Proof.roundOn_walkProg (Shrink.Proof.stage_agree h0 i)) idx xs hfo)

theorem shrink_run_refines_fo {P0 Q : Program} {p : Shrink.Params} {cert : Shrink.Cert}
    (h0 : P0.WF) (h : Shrink.run p cert P0 = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P0 Q idx xs := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Shrink.Proof.run_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0,
    (shrink_stage_refines_fo h0.1 idx xs hfo (cert.foldr max 0)).trans
      (refines_of_globals_fo (P := Shrink.Proof.stage P0 p cert (cert.foldr max 0))
        (by rw [hroots, (Shrink.Proof.stage_agree h0.1 _).roots])
        (by rw [hknown, (Shrink.Proof.stage_agree h0.1 _).known])
        (fun g => by
          rw [hQ, Shrink.Proof.stage_global h0.1,
            Nat.min_eq_right (Shrink.Proof.getD_le_foldr cert g)])
        idx xs hfo)⟩

theorem inline_round_refines_fo {P Q : Program} {r : Inline.Round} {f : Walk.Fires}
    (h0 : P.WF) (h : Inline.round P r = .ok (Q, f))
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P Q idx xs := by
  obtain ⟨hroots, hknown, hsize, hQ⟩ := Inline.Proof.round_global h
  refine ⟨PassProof.wf_of_mapped hsize hQ h0, walkProg_refines_fo (Valid := Inline.Proof.V P)
    { roots := hroots, known := hknown
      globals := fun g gd hg =>
        ⟨Inline.Proof.after P r g gd, by rw [hQ, ite_eq_left (h0.1 g gd hg), hg]; rfl,
          Inline.Proof.after_walked g gd⟩
      suffix := fun _ _ _ _ _ _ hV _ _ => hV
      cknown := fun _ _ _ _ hV => by rw [hV.1]
      cglob := fun _ _ _ _ hV _ => by rw [hV.1]
      cbody := fun _ _ _ _ hV _ _ => by rw [hV.1]
      cdisp := fun _ _ _ _ hV _ _ _ hgd _ => by rw [← hV.1]; exact hgd
      inl := fun _ _ _ _ _ hV => ⟨hV.1, rfl⟩
      noRed := fun _ _ _ _ hV => hV.2 } idx xs hfo⟩

theorem spec_run_refines_fo {P Q : Program} {cert : Specialize.Cert}
    (hw : P.WF) (h : Specialize.run cert P = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P Q idx xs := by
  obtain ⟨st, hi, hQ⟩ := Specialize.Proof.run_inv hw h
  exact ⟨by rw [hQ]; exact hi.ok.1,
    walkProof_refines_fo (Specialize.Proof.hyp hw hi hQ) (by rw [hQ]; exact hi.roots) idx xs hfo⟩

/-! ## Pruning (`Prune.run`) -/

theorem prune_run_refines_fo {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Prune.run P).WF ∧ RefinesFOAt P (Prune.run P) idx xs := by
  refine ⟨(Prune.Proof.run_refines hw).1, ?_⟩
  let X := Prune.Proof.setting hw.1 hw.2
  have hroots : X.Q.roots = X.P.roots.map fun r => X.m.getD r r := by
    show (Prune.run P).roots = _
    rw [Prune.Proof.run_eq' P]; rfl
  have hS : ∀ r ∈ X.P.roots, X.S.contains r = true := fun r hr =>
    (Prune.Proof.run_seen hw.1).2 r hr
  refine refinesFOAt_of_sim (R := Prune.Proof.RV X) (f := id)
    (fun _ _ h => Prune.Proof.obs h) ?_
  unfold runAt
  rw [show Prune.run P = X.Q from rfl, hroots, List.getElem?_map]
  cases hr : P.roots[idx]? with
  | none =>
    simp only [show X.P.roots[idx]? = none from hr, Option.map_none]
    exact sim_stuck _
  | some r =>
    simp only [show X.P.roots[idx]? = some r from hr, Option.map_some]
    have hrS := hS r (List.mem_of_getElem? hr)
    have hxs := firstOrderVals_pw (R := Prune.Proof.RV X)
      Prune.Proof.base.lit Prune.Proof.base.box
      (fun c fs h => Prune.Proof.base.con c fs fs h) hfo
    refine SimUpTo.sim fun n => ?_
    obtain ⟨-, ha, -, hg⟩ := Prune.Proof.levels (X := X) n
    exact (SimUpTo.bind (evalBind_mono X.Q [] _) (fun g => applyN_mono X.Q g _)
      ((hg r hrS).congr (fun k => evalBind_glob X.P k [] r) (fun k => evalBind_glob X.Q k [] _))
      fun _ _ hfg => ha hfg hxs).congr (fun k => run_eq X.P k r _) (fun k => run_eq X.Q k _ _)

/-! ## `Anf.Pipeline.run` -/

private theorem checkReachable_refines_fo {P P1 Q : Program} {cap idx : Nat} {xs : List Val}
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (h1 : P1.WF ∧ RefinesFOAt P P1 idx xs) (h : Pipeline.checkReachable P1 cap = .ok Q) :
    Q.WF ∧ RefinesFOAt P Q idx xs := by
  rw [Pipeline.Proof.checkReachable_ok h]
  obtain ⟨hw2, hr2⟩ := prune_run_refines_fo h1.1 idx xs hfo
  exact ⟨hw2, h1.2.trans hr2⟩

private theorem step_refines_fo (p : Shrink.Params) (cap idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (s : Pipeline.Step) (P Q : Program), P.WF → s.run p P cap = .ok Q →
      Q.WF ∧ RefinesFOAt P Q idx xs
  | .shrink c, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨x, hs, hc⟩ := Lam.ModesOk.bind_ok h
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      exact shrink_run_refines_fo hw hs idx xs hfo
    · cases h
  | .inline r, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      exact checkReachable_refines_fo hfo (inline_round_refines_fo hw hr idx xs hfo) hc
    · cases h
  | .specialize c, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    obtain ⟨x, hspec, hc⟩ := Lam.ModesOk.bind_ok h
    exact checkReachable_refines_fo hfo (spec_run_refines_fo hw hspec idx xs hfo) hc
  | .prune, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    cases h
    exact prune_run_refines_fo hw idx xs hfo

private theorem steps_refines_fo (p : Shrink.Params) (cap idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.Step) (P Q : Program), P.WF →
      steps.foldlM (fun P s => s.run p P cap) P = .ok Q →
      Q.WF ∧ RefinesFOAt P Q idx xs
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil] at h
    cases h
    exact ⟨hw, RefinesFOAt.refl _ _ _⟩
  | s :: steps, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hr1⟩ := step_refines_fo p cap idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := steps_refines_fo p cap idx xs hfo steps P1 Q hw1 h2
    exact ⟨hw2, hr1.trans hr2⟩

/-- **`Anf.Pipeline.run` refines on all first-order arguments**. -/
theorem Pipeline.Proof.run_refines_fo {cert : Pipeline.Cert} {L : Lam.Program} {Q : Program}
    {cap : Nat}
    (h : Pipeline.run cert L cap = .ok Q) (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Behaviour.Refines Eq (lamBehavAt L idx (xs.map lamOfFO)) (behavAt Q idx xs) := by
  unfold Pipeline.run at h
  obtain ⟨P, h1, h2⟩ := Lam.ModesOk.bind_ok h
  obtain ⟨P0, h0, hc⟩ := Lam.ModesOk.bind_ok h1
  obtain ⟨L', hl, h0⟩ := Lam.ModesOk.bind_ok h0
  rw [← Pipeline.Proof.checkLamNodes_ok hl] at h0
  have hP : P = P0 := Pipeline.Proof.checkGlobalNodes_ok hc
  rw [hP] at h2
  have hconv := convert_refines_fo h0 idx xs hfo
  have hst := (steps_refines_fo cert.shrink cap idx xs hfo cert.steps P0 Q
    (Pipeline.Proof.convert_wf h0) h2).2
  exact (hconv.trans hst).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

/-! ## `Entry.run` -/

theorem entry_run_refines_fo {decl : List Nat} {P E : Program}
    (hw : P.WF) (h : Entry.run decl P = .ok E)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOAt P E idx xs := by
  have L := Rel.Ident.level_ext (Entry.Proof.run_extends hw h)
  have hxs := firstOrderVals_pw (R := Rel.IdV)
    Rel.Ident.structural.lit Rel.Ident.structural.box
    (fun c fs h => Rel.Ident.structural.con c fs fs h) hfo
  refine refinesFOAt_of_sim (R := Rel.IdV) (f := id)
    (fun _ _ h => Rel.Ident.obs h) (SimUpTo.sim fun N => ?_)
  unfold runAt
  cases hr : E.roots[idx]? with
  | none =>
    have : P.roots[idx]? = none := by
      rw [List.getElem?_eq_none_iff] at hr ⊢
      rw [← Entry.Proof.run_roots_length h]; exact hr
    rw [this]; exact SimUpTo.stuck _
  | some r' =>
    obtain ⟨r, n, hp, hd, hcase⟩ := Entry.Proof.run_root h hr
    rw [hp]
    have hs := Rel.run_simUpTo Rel.Ident.structural (L N).glob (L N).app r hxs
    rcases hcase with ⟨-, rfl⟩ | he
    · exact hs
    · exact (SimUpTo.laterR (run_mono E r _) hs).congr (fun _ => rfl)
        (fun k => Entry.Proof.run_entry he rfl (hdecl n hd) k)

/-! ## `Anf.defun` (P8) -/

theorem defun_run_refines_fo {P Q : Program} {cap : Nat}
    (hwf : ∀ g gd, P.global? g = some gd → g < P.size) (h : Anf.defun P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (har : ∀ r gd, P.roots[idx]? = some r → P.global? r = some gd → xs.length = gd.ps.length) :
    RefinesFOAt P Q idx xs := by
  obtain ⟨X, rfl, rfl, hX⟩ := Defun.Proof.run_valid hwf (Defun.Proof.defun_run h)
  have hxs : Pw (Defun.Proof.DV X) xs xs :=
    firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (Defun.Proof.dvs_of_pw h)) hfo
  refine refinesFOAt_of_sim (R := Defun.Proof.DV X) (f := id)
    (fun _ _ h => Defun.Proof.dv_obs h) (SimUpTo.sim fun n => ?_)
  unfold runAt
  rw [hX.roots]
  cases hr : X.P.roots[idx]? with
  | none => exact SimUpTo.stuck _
  | some r =>
    refine SimUpTo.congr ?_ (fun k => run_eq X.P k r xs) (fun k => run_eq X.Q k r xs)
    cases hg : X.P.global? r with
    | none =>
      exact (SimUpTo.stuck _).congr (fun k => by rw [evalBind_glob, hg]; rfl) (fun _ => rfl)
    | some gd =>
      obtain ⟨gd', hq, hps, htr⟩ := hX.old r gd hg
      have hxl : xs.length = gd.ps.length := har r gd hr hg
      by_cases hnil : gd.ps = []
      · have hps' : gd'.ps = [] := by rw [hps, hnil]
        have hxs0 : xs = [] := List.eq_nil_of_length_eq_zero (by rw [hxl, hnil]; rfl)
        rw [hnil] at htr
        refine (SimUpTo.bind (d := fun f k => applyN X.P k f []) (d' := fun f k => applyN X.Q k f [])
          (ClockMono.later (eval_mono X.Q [] [] gd'.body)) (fun w => applyN_mono X.Q w [])
          (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr (Nat.zero_le _) .nil .nil)
          fun v w hvw => (SimUpTo.ok hvw).congr (fun k => applyN_nil' X.P k v)
            (fun k => applyN_nil' X.Q k w)).congr (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg, hxs0]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_caf hnil]
        · rw [evalBind_glob, hq, hxs0]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_caf hps']
      · have hne' : gd'.ps ≠ [] := by rw [hps]; exact hnil
        have hN : 0 < gd.ps.length := List.length_pos_iff.2 hnil
        refine (SimUpTo.later fun i _ => Defun.Proof.fund hX i htr
          (by rw [List.length_append, List.length_reverse, hxl]; omega)
          (Defun.Proof.dvs_of_pw (hxs.reverse.append .nil)) .nil).congr
          (fun k => ?_) (fun k => ?_)
        · rw [evalBind_glob, hg]
          show (globVal X.P k gd).bind _ = _
          rw [Defun.Proof.globVal_fn hnil, Result.bind_ok, Defun.Proof.applyN_exact hxl hN]
        · rw [evalBind_glob, hq]
          show (globVal X.Q k gd').bind _ = _
          rw [Defun.Proof.globVal_fn hne', Result.bind_ok,
            Defun.Proof.applyN_exact (by rw [hxl, hps]) (by rw [hps]; exact hN)]

/-! ## `Defun.Narrow.run` (P9) -/

private theorem firstOrderVal_closOk (a : Defun.Narrow.KAbs) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ClosOk a v
  | .lit l, _ => Defun.Narrow.Proof.ClosOk.lit a l
  | .box, _ => Defun.Narrow.Proof.ClosOk.box a
  | .con (.src s) fs, _ => Defun.Narrow.Proof.ClosOk.src a s fs
  | .con .arr _, _ => trivial
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h

private theorem firstOrderVal_valOk (dc : Defun.Narrow.DecCert) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ValOk dc v
  | .lit l, _ => .lit l
  | .box, _ => .box
  | .con (.src s) fs, h => by
    have hfs := isFirstOrderVal_con_src.1 h
    have hall : ∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v :=
      aux fs fun v hv => firstOrderVal_valOk dc v (hfs v hv)
    exact .con (.src s) fs
      (fun _ v hv => hall v (List.mem_of_getElem? hv))
      (fun _ v hv => firstOrderVal_closOk _ v (hfs v (List.mem_of_getElem? hv)))
  | .con .arr fs, h => by
    have hfs := isFirstOrderVal_con_arr.1 h
    have hall : ∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v :=
      aux fs fun v hv => firstOrderVal_valOk dc v (hfs v hv)
    exact .con .arr fs
      (fun _ v hv => hall v (List.mem_of_getElem? hv))
      (fun _ v hv => firstOrderVal_closOk _ v (hfs v (List.mem_of_getElem? hv)))
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .clos .., h => by simp [isFirstOrderVal] at h
where
  aux : ∀ (fs : List Val), (∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v) →
      ∀ v ∈ fs, Defun.Narrow.Proof.ValOk dc v
    | _, h => h

private theorem narrow_closed_refines_fo {P Q : Program}
    {dc : Defun.Narrow.DecCert} {S : GlobalId → Prop}
    (hcl : Defun.Narrow.Proof.Closed P Q dc S) (hroots : Q.roots = P.roots)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    RefinesFOAt P Q idx xs := by
  refine refinesFOAt_of_sim (R := fun a b => obsV a = obsV b) (f := id)
    (fun _ _ h => h) (SimUpTo.sim fun n => ?_)
  unfold runAt
  rw [hroots]
  cases hr : P.roots[idx]? with
  | none => exact SimUpTo.stuck _
  | some r =>
    dsimp only
    have hrMem : r ∈ P.roots := List.mem_of_getElem? hr
    have hSr : S r := hcl.roots r hrMem
    cases hPr : P.global? r with
    | none =>
      refine (SimUpTo.stuck _).congr (fun k => ?_) (fun _ => rfl)
      rw [run_eq, evalBind_glob, hPr]; rfl
    | some gd =>
      have hcall := Defun.Narrow.Proof.callOk_all hcl n
      cases hps : gd.ps with
      | nil =>
        have hcaf := (hcall r gd hPr (.inr hSr)).1 hps []
        refine (SimUpTo.bind (evalBind_mono Q [] (.glob r)) (fun w => applyN_mono Q w xs) hcaf
          fun v w hvw => Defun.Narrow.Proof.applyN_valOk_sim hvw xs).congr
          (fun k => run_eq P k r xs) (fun k => run_eq Q k r xs)
      | cons bm bms =>
        have hQgd : ∃ gd', Q.global? r = some gd' ∧ gd'.ps.length = (bm :: bms).length := by
          cases hdk : Walk.isDispatchKey gd.key with
          | false =>
            obtain ⟨gd', _, hQg, hps', _, _⟩ := hcl.nonDisp r gd hPr hdk
            exact ⟨gd', hQg, by rw [hps', hps]⟩
          | true =>
            obtain ⟨hQg, _⟩ := hcl.disp r gd hSr hPr hdk
            exact ⟨gd, hQg, by rw [hps]⟩
        obtain ⟨gd', hQr, hpslen'⟩ := hQgd
        have hpsEq : gd'.ps.length = gd.ps.length := by rw [hpslen', ← hps]
        cases hps' : gd'.ps with
        | nil => simp [hps'] at hpslen'
        | cons bm' bms' =>
          cases hxs : xs with
          | nil =>
            refine (SimUpTo.ok (v := Val.clos [] gd.ps.length gd.body [])
              (w := Val.clos [] gd'.ps.length gd'.body []) rfl).congr (fun k => ?_) (fun k => ?_)
            · rw [run_eq, evalBind_glob, hPr]; simp [Result.ofOption, globVal, hps, applyN_nil']
            · rw [run_eq, evalBind_glob, hQr]; simp [Result.ofOption, globVal, hps', applyN_nil']
          | cons x0 xrest =>
            by_cases hunder : (x0 :: xrest).length < gd.ps.length
            · have hunder' : (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
              have hlt : xrest.length < bms.length := by simp [hps] at hunder; omega
              have hlt' : xrest.length < bms'.length := by simp [hps'] at hunder'; omega
              refine (SimUpTo.later fun _ _ => SimUpTo.ok
                (v := Val.clos [] gd.ps.length gd.body (x0 :: xrest))
                (w := Val.clos [] gd'.ps.length gd'.body (x0 :: xrest)) rfl).congr
                (fun k => ?_) (fun k => ?_)
              · rw [run_eq, evalBind_glob, hPr]
                simp [Result.ofOption, globVal, hps, applyN_clos, hlt]
              · rw [run_eq, evalBind_glob, hQr]
                simp [Result.ofOption, globVal, hps', applyN_clos, hlt']
            · have hunder' : ¬ (x0 :: xrest).length < gd'.ps.length := by rw [hpsEq]; exact hunder
              let takeVs : List Val := (x0 :: xrest).take gd.ps.length
              let dropVs : List Val := (x0 :: xrest).drop gd.ps.length
              have htakeLen : takeVs.length = gd.ps.length := by
                simp only [takeVs, List.length_take]; omega
              have htakeEq : (x0 :: xrest).take gd'.ps.length = takeVs := by
                simp only [takeVs, hpsEq]
              have hdropEq : (x0 :: xrest).drop gd'.ps.length = dropVs := by
                simp only [dropVs, hpsEq]
              have htakeOk : Defun.Narrow.Proof.EnvOk dc
                  (Defun.Narrow.paramFlows P dc r gd.ps.length) takeVs := by
                intro i v hi
                have hvInXs : v ∈ xs := by
                  rw [hxs]; exact List.mem_of_mem_take (List.mem_of_getElem? hi)
                exact ⟨firstOrderVal_valOk dc v (hfo v hvInXs),
                  firstOrderVal_closOk _ v (hfo v hvInXs)⟩
              have hnlt : ¬ xrest.length < bms.length := by simp [hps] at hunder; omega
              have hnlt' : ¬ xrest.length < bms'.length := by simp [hps'] at hunder'; omega
              have htk : (x0 :: xrest).take (bms.length + 1) = takeVs := by simp [takeVs, hps]
              have hdr : (x0 :: xrest).drop (bms.length + 1) = dropVs := by simp [dropVs, hps]
              have htk' : (x0 :: xrest).take (bms'.length + 1) = takeVs := by
                rw [← htakeEq, hps']; rfl
              have hdr' : (x0 :: xrest).drop (bms'.length + 1) = dropVs := by
                rw [← hdropEq, hps']; rfl
              refine (SimUpTo.later
                (c₁ := fun k => (eval P k takeVs.reverse [] gd.body).bind fun v => applyN P (k + 1) v dropVs)
                (c₂ := fun k => (eval Q k takeVs.reverse [] gd'.body).bind fun v => applyN Q (k + 1) v dropVs)
                fun m' hm' => ?_).congr (fun k => ?_) (fun k => ?_)
              · have hbodySim : SimUpTo (Defun.Narrow.Proof.ValRel dc (Defun.Narrow.retFlow dc r)) m'
                    (fun k => eval P k takeVs.reverse [] gd.body)
                    (fun k => eval Q k takeVs.reverse [] gd'.body) := by
                  have hcm := Defun.Narrow.Proof.callOk_all hcl m'
                  cases hdk : Walk.isDispatchKey gd.key with
                  | false =>
                    obtain ⟨gd1, st', hQ1, _, hck, hu⟩ := hcl.nonDisp r gd hPr hdk
                    rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                    exact Defun.Narrow.Proof.checkRewriteExp_sim hcl hcm gd.body (Nat.le_refl m')
                      (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                      (Defun.Narrow.Proof.PlainJEnv.nil P Q dc _ m') hck hu
                  | true =>
                    obtain ⟨hQ1, u, hck, hu⟩ := hcl.disp r gd hSr hPr hdk
                    rw [hQr, Option.some.injEq] at hQ1; subst hQ1
                    exact Defun.Narrow.Proof.checkExpPlain_sim hcl hcm (Nat.le_refl m')
                      (htakeOk.reverse (by rw [Defun.Narrow.Proof.paramFlows_length, htakeLen]))
                      (Defun.Narrow.Proof.PlainJEnv.nil P Q dc _ m') hck hu
                refine SimUpTo.bind (eval_mono Q takeVs.reverse [] gd'.body)
                  (fun w _ _ h => applyN_mono Q w dropVs (Nat.succ_le_succ h))
                  hbodySim fun v w hvw => ?_
                obtain ⟨rfl, hv, _⟩ := hvw
                cases hdrop : dropVs with
                | nil =>
                  exact (SimUpTo.ok (R := fun a b => obsV a = obsV b) (v := v) (w := v) rfl).congr
                    (fun k => applyN_nil' P (k + 1) v)
                    (fun k => applyN_nil' Q (k + 1) v)
                | cons d0 drest =>
                  refine (SimUpTo.stuck _).congr
                    (fun k => applyN_not_clos P (k + 1) v d0 drest hv.not_clos) (fun _ => rfl)
              · rw [run_eq, evalBind_glob, hPr]
                simp only [Result.ofOption, Result.bind_ok, globVal, hps, List.length_cons,
                  applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                  Nat.add_lt_add_iff_right, hnlt, enter, List.nil_append, List.append_nil, htk, hdr]
              · rw [run_eq, evalBind_glob, hQr]
                simp only [Result.ofOption, Result.bind_ok, globVal, hps', List.length_cons,
                  applyN_clos, List.length_nil, Nat.zero_lt_succ, ↓reduceIte, Nat.zero_add,
                  Nat.add_lt_add_iff_right, hnlt', enter, List.nil_append, List.append_nil, htk', hdr']

theorem narrow_run_refines_fo {c : Defun.Narrow.Cert} {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (Defun.Narrow.run c P).WF ∧ RefinesFOAt P (Defun.Narrow.run c P) idx xs := by
  rcases Defun.Narrow.Proof.run_spec (c := c) hw with h | ⟨_, hw', _, hcl⟩
  · rw [h]; exact ⟨hw, RefinesFOAt.refl _ _ _⟩
  · exact ⟨hw', narrow_closed_refines_fo hcl (Defun.Narrow.Proof.run_tables c P).2.2 idx xs hfo⟩

/-! ## `DeadParam.run` (P5) -/

theorem deadParam_run_refines_fo {P : Program} (hw : P.WF)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    (DeadParam.run P).WF ∧ RefinesFOAt P (DeadParam.run P) idx xs := by
  rcases DeadParam.Proof.run_spec hw with h | ⟨hw', hglob, _, _, _⟩
  · rw [h]; exact ⟨hw, RefinesFOAt.refl _ _ _⟩
  · refine ⟨hw', ?_⟩
    let X : DeadParam.Proof.Setting :=
      { P, Q := DeadParam.run P, plan := _, known := (DeadParam.Proof.run_tables P).1, oldGlob := hglob }
    have hroots : X.Q.roots = X.P.roots := DeadParam.Proof.run_roots P
    have hxs : Pw (DeadParam.Proof.DV X) xs xs :=
      firstOrderVals_pw (fun _ => .lit) .box (fun _ _ h => .con (DeadParam.Proof.of_pw h)) hfo
    refine refinesFOAt_of_sim (R := DeadParam.Proof.DV X) (f := id)
      (fun _ _ h => DeadParam.Proof.dv_obs h) (SimUpTo.sim fun n => ?_)
    unfold runAt
    rw [show DeadParam.run P = X.Q from rfl, hroots]
    cases X.P.roots[idx]? with
    | none => exact SimUpTo.stuck _
    | some r =>
      refine (SimUpTo.bind (evalBind_mono X.Q [] (.glob r)) (fun w => applyN_mono X.Q w xs)
        (((DeadParam.Proof.levels X n).2.2.2 r).congr (fun k => evalBind_glob X.P k [] r)
          (fun k => evalBind_glob X.Q k [] r))
        fun _ _ hvw => (DeadParam.Proof.levels X n).2.1 hvw hxs).congr
        (fun k => run_eq X.P k r xs) (fun k => run_eq X.Q k r xs)

/-! ## `Anf.Pipeline.closures` (Entry + P8 + PostCert) -/

private theorem postStep_refines_fo (prm : Shrink.Params) (cap idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) (s : Pipeline.PostStep) (P Q : Program)
    (hw : P.WF) (h : s.run prm P cap = .ok Q) : Q.WF ∧ RefinesFOAt P Q idx xs := by
  cases s with
  | shrink c =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨P1, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact shrink_run_refines_fo hw hs idx xs hfo
    · cases h
  | inline r =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨⟨P1, f⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact inline_round_refines_fo hw hr idx xs hfo
    · cases h
  | prune =>
    simp only [Pipeline.PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact prune_run_refines_fo hw idx xs hfo
  | narrow c =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact narrow_run_refines_fo hw idx xs hfo
  | deadParam =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact deadParam_run_refines_fo hw idx xs hfo

private theorem postSteps_refines_fo (prm : Shrink.Params) (cap idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (steps : List Pipeline.PostStep) (P Q : Program), P.WF →
      steps.foldlM (fun Q s => s.run prm Q cap) P = .ok Q →
      Q.WF ∧ RefinesFOAt P Q idx xs
  | [], P, Q, hw, h => by
    simp only [List.foldlM_nil, pure, Except.pure, Except.ok.injEq] at h
    subst h; exact ⟨hw, RefinesFOAt.refl _ _ _⟩
  | s :: rest, P, Q, hw, h => by
    simp only [List.foldlM_cons] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    obtain ⟨hw1, hr1⟩ := postStep_refines_fo prm cap idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := postSteps_refines_fo prm cap idx xs hfo rest P1 Q hw1 h2
    exact ⟨hw2, hr1.trans hr2⟩

private theorem runPost_refines_fo {pc : Pipeline.PostCert} {P Q : Program} {cap : Nat}
    (hw : P.WF) (h : Pipeline.runPost pc P cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    Q.WF ∧ RefinesFOAt P Q idx xs := by
  unfold Pipeline.runPost at h
  cases hs : pc.steps with
  | nil =>
    rw [hs] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact ⟨hw, RefinesFOAt.refl _ _ _⟩
  | cons s rest =>
    rw [hs] at h
    obtain ⟨P1, h1, h2⟩ := Lam.ModesOk.bind_ok h
    split at h2
    · rw [Pipeline.Proof.checkGlobalNodes_ok h2]
      exact postSteps_refines_fo pc.shrink cap idx xs hfo (s :: rest) P P1 hw h1
    · cases h2

/-- **`Anf.Pipeline.closures` refines on all first-order arguments** matching
the root's declared parameter count. -/
theorem Pipeline.Proof.closures_refines_fo {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat} (hw : P.WF) (h : Pipeline.closures decl P post cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOAt P Q idx xs := by
  rcases Pipeline.Proof.closures_cases h with ⟨-, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · exact RefinesFOAt.refl _ _ _
  · have hwE := Entry.Proof.run_wf hw he
    have hE := entry_run_refines_fo hw he idx xs hfo hdecl
    have har : ∀ r gd, E.roots[idx]? = some r → E.global? r = some gd → xs.length = gd.ps.length := by
      intro r gd hrE hgE
      obtain ⟨r0, n, -, hd, hcase⟩ := Entry.Proof.run_root he hrE
      rw [hdecl n hd]
      rcases hcase with ⟨ha, rfl⟩ | hnew
      · obtain ⟨gd0, hg0, hn⟩ := Option.map_eq_some_iff.1 ha
        rw [Entry.Proof.run_global_old hw he hg0, Option.some.injEq] at hgE
        subst hgE; exact hn.symm
      · rw [hnew, Option.some.injEq] at hgE
        subst hgE; simp [Entry.entryDef]
    have h8ref := defun_run_refines_fo hwE.1 h8 idx xs hfo har
    have hw8 := (Defun.Proof.step_correct hwE h8).1
    have hpost := (runPost_refines_fo hw8 hr idx xs hfo).2
    exact (hE.trans h8ref).trans hpost

end IxCC.Anf
