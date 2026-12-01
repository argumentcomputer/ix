import IxCC.Recheck.Proof.RunFir
import IxCC.Anf.Proof.Pass.Closures
import IxCC.Sem.SimConst
import IxCC.Src.Readback

/-! # Structured First-Order Front-Half Refinement (`Src` → `Fir`)

Generalises `Recheck.front_fir` (`IxCC.Recheck.Proof.RunFir`) from `List Nat`
inputs to arbitrary first-order structured inputs (`Src.Value` / `Anf.Val` /
`Fir.Val` built from literals, erased `.box`/`.erased`, unboxed wrappers, and
recursive source constructors `.con (.src c)`).

## Key Components

1. **First-order ANF middle-end refinement (`namespace IxCC.Anf`)**:
   - `isFirstOrderVal` and `lamOfFO`,
   - `Pipeline.Proof.run_refines_fo` (`Lam` → `Anf`, parameterized by `cap`),
   - `Pipeline.Proof.closures_refines_fo` (`Anf` → `Anf`, on exact declared counts,
     parameterized by `cap`).
2. **Source uniqueness & readback (`namespace IxCC.Recheck`)**:
   - `src_run_unique` and `src_run_not_stuck` directly from `Src.run_mono`,
   - `srcReadbackAll_eq_nat_iff` and `srcObs_of_readbackAll_nat`.
3. **Structured front-to-Fir theorems (`namespace IxCC.Recheck`)**:
   - `StructuredVal` and `StructuredArgs` (with `.nil`, `.cons`, `.cons_nat`,
     `.cons_str`, `.append`, `.ofNats`, `.length_eq`),
   - `front_fir_structured`: behavioural refinement `Src` → `Fir` for any
     `StructuredArgs`,
   - `front_fir_structured_backward`: backward soundness from `Fir.run = .ok w`
     (exact arity is discharged automatically from `Fir.run`),
   - `verify_of_fir_run`, `verify_of_fir_run_one`, and `verify_of_fir_run_obs`:
     discharges the stuck-source disjunct via a total `Src.run` derivation
     (e.g. a translator soundness theorem) and concludes exact output equality.

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero `bv_decide`. -/

set_option autoImplicit false

namespace IxCC.Anf

open IxCC.Sem (Result Behaviour ClockMono Sim SimUpTo Obs later behaviour)
open IxCC.Anf.Rel (Pw)

/-! ## Section 1: First-Order ANF Values and Middle-End Refinement -/

/-- A first-order ANF value built purely from literals, erased `.box`, and source
constructors `.con (.src c)`. -/
def isFirstOrderVal : Val → Bool
  | .lit _ => true
  | .box => true
  | .con (.src _) fs => fs.attach.all fun ⟨v, _⟩ => isFirstOrderVal v
  | .con _ _ => false
  | .clos .. => false

theorem isFirstOrderVal_con_src {c : Src.CId} {fs : List Val} :
    isFirstOrderVal (.con (.src c) fs) = true ↔ ∀ v ∈ fs, isFirstOrderVal v = true := by
  simp only [isFirstOrderVal, List.all_eq_true, List.mem_attach, true_implies, Subtype.forall]

/-- The `Lam.Val` mirroring a first-order ANF value. -/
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
  | cons x xs _ =>
    simp only [List.attach_cons, List.map_cons, List.map_map, Function.comp_def]
    exact congrArg (lamOfFO x :: ·) (by simp [List.attach])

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
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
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
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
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

/-- Run root `idx` of `Lam.Program` `L` on value arguments `xs`. -/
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

/-- Observable behaviour of `Lam.Program` `L` at root `idx` on `xs`. -/
noncomputable def lamBehavAt (L : Lam.Program) (idx : Nat) (xs : List Lam.Val) :
    Behaviour (Option Obs) :=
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

/-! ### Conversion (`Anf.convert`) -/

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

/-! ### Walk-based Passes (`Shrink`, `Inline`, `Specialize`) -/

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

/-! ### Pruning (`Prune.run`) -/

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

/-! ### Middle-End Pipeline (`Anf.Pipeline.run`) -/

private theorem checkReachable_refines_fo {cap : Nat} {P P1 Q : Program}
    {idx : Nat} {xs : List Val}
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (h1 : P1.WF ∧ RefinesFOAt P P1 idx xs) (h : Pipeline.checkReachable P1 cap = .ok Q) :
    Q.WF ∧ RefinesFOAt P Q idx xs := by
  rw [Pipeline.Proof.checkReachable_ok h]
  obtain ⟨hw2, hr2⟩ := prune_run_refines_fo h1.1 idx xs hfo
  exact ⟨hw2, h1.2.trans hr2⟩

private theorem step_refines_fo (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) :
    ∀ (s : Pipeline.Step) (P Q : Program), P.WF → s.run p P cap = .ok Q →
      Q.WF ∧ RefinesFOAt P Q idx xs
  | .shrink _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨_, hs, hc⟩ := Lam.ModesOk.bind_ok h
      cases Pipeline.Proof.checkGlobalNodes_ok hc
      exact shrink_run_refines_fo hw hs idx xs hfo
    · cases h
  | .inline _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    split at h
    · obtain ⟨⟨_, _⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      exact checkReachable_refines_fo hfo (inline_round_refines_fo hw hr idx xs hfo) hc
    · cases h
  | .specialize _, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    obtain ⟨_, hspec, hc⟩ := Lam.ModesOk.bind_ok h
    exact checkReachable_refines_fo hfo (spec_run_refines_fo hw hspec idx xs hfo) hc
  | .prune, P, Q, hw, h => by
    simp only [Pipeline.Step.run] at h
    cases h
    exact prune_run_refines_fo hw idx xs hfo

private theorem steps_refines_fo (p : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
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
    obtain ⟨hw1, hr1⟩ := step_refines_fo p idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := steps_refines_fo p idx xs hfo steps P1 Q hw1 h2
    exact ⟨hw2, hr1.trans hr2⟩

/-- **`Anf.Pipeline.run` refines on all first-order arguments**. -/
theorem Pipeline.Proof.run_refines_fo {cert : Pipeline.Cert} {L : Lam.Program} {Q : Program}
    {cap : Nat} (h : Pipeline.run cert L cap = .ok Q) (idx : Nat) (xs : List Val)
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
  have hst := (steps_refines_fo cert.shrink idx xs hfo cert.steps P0 Q
    (Pipeline.Proof.convert_wf h0) h2).2
  exact (hconv.trans hst).mono fun _ _ ⟨_, h1', h2'⟩ => h1'.trans h2'

/-! ### Entries, Defunctionalization, Narrowing, Dead Parameters, and `Pipeline.closures` -/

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

private theorem firstOrderVal_closOk (a : Defun.Narrow.KAbs) :
    ∀ v, isFirstOrderVal v = true → Defun.Narrow.Proof.ClosOk a v
  | .lit l, _ => Defun.Narrow.Proof.ClosOk.lit a l
  | .box, _ => Defun.Narrow.Proof.ClosOk.box a
  | .con (.src s) fs, _ => Defun.Narrow.Proof.ClosOk.src a s fs
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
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
  | .con (.clo _ _) _, h => by simp [isFirstOrderVal] at h
  | .con .arr _, h => by simp [isFirstOrderVal] at h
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
                fun m' _ => ?_).congr (fun k => ?_) (fun k => ?_)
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

private theorem postStep_refines_fo (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
    (hfo : ∀ v ∈ xs, isFirstOrderVal v = true) (s : Pipeline.PostStep) (P Q : Program)
    (hw : P.WF) (h : s.run prm P cap = .ok Q) : Q.WF ∧ RefinesFOAt P Q idx xs := by
  cases s with
  | shrink _ =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨_, hs, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact shrink_run_refines_fo hw hs idx xs hfo
    · cases h
  | inline _ =>
    simp only [Pipeline.PostStep.run] at h
    split at h
    · obtain ⟨⟨_, _⟩, hr, hc⟩ := Lam.ModesOk.bind_ok h
      rw [Pipeline.Proof.checkGlobalNodes_ok hc]
      exact inline_round_refines_fo hw hr idx xs hfo
    · cases h
  | prune =>
    simp only [Pipeline.PostStep.run, pure, Except.pure, Except.ok.injEq] at h
    subst h
    exact prune_run_refines_fo hw idx xs hfo
  | narrow _ =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact narrow_run_refines_fo hw idx xs hfo
  | deadParam =>
    simp only [Pipeline.PostStep.run] at h
    rw [Pipeline.Proof.checkGlobalNodes_ok h]
    exact deadParam_run_refines_fo hw idx xs hfo

private theorem postSteps_refines_fo (prm : Shrink.Params) {cap : Nat} (idx : Nat) (xs : List Val)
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
    obtain ⟨hw1, hr1⟩ := postStep_refines_fo prm idx xs hfo s P P1 hw h1
    obtain ⟨hw2, hr2⟩ := postSteps_refines_fo prm idx xs hfo rest P1 Q hw1 h2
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
      exact postSteps_refines_fo pc.shrink idx xs hfo (s :: rest) P P1 hw h1
    · cases h2

/-- **`Anf.Pipeline.closures` refines on all first-order arguments** matching
the root's declared parameter count. -/
theorem Pipeline.Proof.closures_refines_fo {decl : List Nat} {P Q : Program}
    {post : Option Pipeline.PostCert} {cap : Nat}
    (hw : P.WF) (h : Pipeline.closures decl P post cap = .ok Q)
    (idx : Nat) (xs : List Val) (hfo : ∀ v ∈ xs, isFirstOrderVal v = true)
    (hdecl : ∀ n, decl[idx]? = some n → xs.length = n) :
    RefinesFOAt P Q idx xs := by
  rcases Pipeline.Proof.closures_cases h with ⟨-, rfl⟩ | ⟨E, Q8, pc, he, h8, hr⟩
  · exact RefinesFOAt.refl _ _ _
  · have hwE := Entry.Proof.run_wf hw he
    have hE := entry_run_refines_fo hw he idx xs hfo hdecl
    have har : ∀ r gd, E.roots[idx]? = some r → E.global? r = some gd → xs.length = gd.ps.length := by
      intro r gd hrE hgE
      obtain ⟨_, n, -, hd, hcase⟩ := Entry.Proof.run_root he hrE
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

/-! ## Section 2: Structured Front-to-Fir Refinement, Uniqueness, and Verification Bridge -/

namespace IxCC.Recheck

open IxCC.Sem (Result Behaviour ClockMono Obs behaviour)

/-! ### Source Determinism and Readback Helpers -/

/-- Two terminating `Src.run` evaluations on the same root and arguments return the
exact same `Src.Value`. -/
theorem src_run_unique {P : Src.Program} {k k' : Nat} {c : Src.CId} {xs : List Src.Value}
    {v v' : Src.Value}
    (h1 : Src.run P k c xs = .ok v) (h2 : Src.run P k' c xs = .ok v') : v' = v := by
  have heq := (Src.run_mono P c xs).eq_of_ne_timeout (by simp [h1]) (by simp [h2])
  rw [h1, h2] at heq
  exact (Result.ok.inj heq).symm

/-- A `Src.run` evaluation that terminates with `.ok v` at some clock `k` cannot be
`.stuck` at any other clock `k'`. -/
theorem src_run_not_stuck {P : Src.Program} {k k' : Nat} {c : Src.CId} {xs : List Src.Value}
    {v : Src.Value}
    (h1 : Src.run P k c xs = .ok v) (h2 : Src.run P k' c xs = .stuck) : False := by
  have heq := (Src.run_mono P c xs).eq_of_ne_timeout (by simp [h1]) (by simp [h2])
  rw [h1, h2] at heq
  cases heq

/-- `Src.readbackAll P v = some (.nat n)` holds if and only if `v = .lit n`. -/
theorem srcReadbackAll_eq_nat_iff {P : Src.Program} {v : Src.Value} {n : Nat} :
    Src.readbackAll P v = some (.nat n) ↔ v = .lit n := by
  cases v with
  | lit m => simp [Src.readbackAll, Src.readback]
  | str _ => simp [Src.readbackAll, Src.readback]
  | con c ls _ fs =>
    constructor
    · intro h
      unfold Src.readbackAll Src.readback at h
      simp only [bind, Option.bind] at h
      cases hrf : Src.readbackFields P (fun _ _ _ => true) c ls 0 fs with
      | none => rw [hrf] at h; cases h
      | some _ => rw [hrf] at h; simp [pure, Option.pure] at h
    · intro h; cases h
  | clo .. | pap .. | irr .. => simp [Src.readbackAll, Src.readback]

/-- `Src.readbackAll P v = some (.bytes bs)` holds if and only if `v = .str s` with
`s.toUTF8.toList = bs`. -/
theorem srcReadbackAll_eq_bytes_iff {P : Src.Program} {v : Src.Value} {bs : List UInt8} :
    Src.readbackAll P v = some (.bytes bs) ↔ ∃ s : String, v = .str s ∧ s.toUTF8.toList = bs := by
  cases v with
  | lit _ => simp [Src.readbackAll, Src.readback]
  | str s => simp [Src.readbackAll, Src.readback]
  | con c ls _ fs =>
    constructor
    · intro h
      unfold Src.readbackAll Src.readback at h
      simp only [bind, Option.bind] at h
      cases hrf : Src.readbackFields P (fun _ _ _ => true) c ls 0 fs with
      | none => rw [hrf] at h; cases h
      | some _ => rw [hrf] at h; simp [pure, Option.pure] at h
    · rintro ⟨_, h, _⟩; cases h
  | clo .. | pap .. | irr .. => simp [Src.readbackAll, Src.readback]

/-- Source observation through erasure for a `FrontFir` artifact's checked program. -/
def FrontFir.srcObs (f : FrontFir) (v : Src.Value) : Option Obs :=
  (Lam.Erase.eraseVal (Lam.Erase.Input.ofProgram f.src f.checked) v).bind Lam.Erase.Proof.obsV

theorem srcObs_lit (f : FrontFir) (n : Nat) : f.srcObs (.lit n) = some (.nat n) := rfl

theorem srcObs_of_readbackAll_nat {f : FrontFir} {v : Src.Value} {n : Nat}
    (hrb : Src.readbackAll f.src v = some (.nat n)) : f.srcObs v = some (.nat n) := by
  rw [srcReadbackAll_eq_nat_iff.mp hrb]
  rfl

theorem srcObs_of_readbackAll_bytes {f : FrontFir} {v : Src.Value} {bs : List UInt8}
    (hrb : Src.readbackAll f.src v = some (.bytes bs)) : f.srcObs v = some (.bytes bs) := by
  obtain ⟨s, rfl, hs⟩ := srcReadbackAll_eq_bytes_iff.mp hrb
  simp [FrontFir.srcObs, Lam.Erase.eraseVal, Lam.Erase.Proof.obsV, hs]

/-! ### Structured First-Order Argument Relation -/

/-- Exact declared parameter count at root `idx` for an arbitrary argument list length. -/
def ExactDeclaredFO (src : Src.Program) (idx : Nat) (arity : Nat) : Prop :=
  ∀ addr c, src.roots[idx]? = some (addr, c) → ∀ n, declaredParams src c = some n → arity = n

/-- Coverage predicate for structured first-order inputs of arity `arity` at root `idx`:
either `arity` matches the source root's declared parameter count, or the closures step
left the middle-end program unchanged. -/
def FrontFir.CoveredFO (f : FrontFir) (cfg : Config) (c : Cert) (idx : Nat) (arity : Nat) : Prop :=
  ExactDeclaredFO f.src idx arity ∨ Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf

/-- A single first-order value aligned across `Src`, `Lam`, `Anf`, and `Fir` for `f`. -/
structure StructuredVal (f : FrontFir) (sv : Src.Value) (fv : Fir.Val) : Prop where
  anfVal : Anf.Val
  firstOrder : Anf.isFirstOrderVal anfVal = true
  srcToLam : ∀ G, Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G
    sv (Anf.lamOfFO anfVal)
  anfToFir : Fir.Proof.VR f.anf anfVal fv

theorem StructuredVal.nat (f : FrontFir) (n : Nat) :
    StructuredVal f (.lit n) (.lit (.nat n)) :=
  ⟨.lit (.nat n), rfl, fun _ => .lit, .lit (.nat n)⟩

theorem StructuredVal.str (f : FrontFir) (s : String) :
    StructuredVal f (.str s) (.lit (.str s)) :=
  ⟨.lit (.str s), rfl, fun _ => .str, .lit (.str s)⟩

/-- A structured first-order argument list aligned across `Src`, `Lam`, `Anf`, and `Fir`
for a `FrontFir` artifact `f`. -/
structure StructuredArgs (f : FrontFir) (srcArgs : List Src.Value) (firArgs : List Fir.Val) : Prop where
  anfArgs : List Anf.Val
  firstOrder : ∀ v ∈ anfArgs, Anf.isFirstOrderVal v = true
  srcToLam : ∀ G, Lam.Erase.Proof.Forall2
    (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G)
    srcArgs (anfArgs.map Anf.lamOfFO)
  anfToFir : Fir.Proof.VRs f.anf anfArgs firArgs

theorem StructuredArgs.nil (f : FrontFir) : StructuredArgs f [] [] :=
  ⟨[], fun _ h => nomatch h, fun _ => .nil, .nil⟩

theorem StructuredArgs.cons {f : FrontFir} {sv : Src.Value} {fv : Fir.Val}
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hv : StructuredVal f sv fv) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (sv :: srcArgs) (fv :: firArgs) :=
  ⟨hv.anfVal :: hrest.anfArgs,
   fun v hmem => by
     rcases List.mem_cons.mp hmem with rfl | htl
     · exact hv.firstOrder
     · exact hrest.firstOrder v htl,
   fun G => .cons (hv.srcToLam G) (hrest.srcToLam G),
   .cons hv.anfToFir hrest.anfToFir⟩

theorem StructuredArgs.cons_nat {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (n : Nat) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (.lit n :: srcArgs) (.lit (.nat n) :: firArgs) :=
  StructuredArgs.cons (.nat f n) hrest

theorem StructuredArgs.cons_str {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (s : String) (hrest : StructuredArgs f srcArgs firArgs) :
    StructuredArgs f (.str s :: srcArgs) (.lit (.str s) :: firArgs) :=
  StructuredArgs.cons (.str f s) hrest

private theorem lamForall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : Lam.Erase.Proof.Forall2 R xs₁ ys₁) (h2 : Lam.Erase.Proof.Forall2 R xs₂ ys₂) :
    Lam.Erase.Proof.Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

private theorem semForall2_append {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : IxCC.Sem.Forall2 R xs₁ ys₁) (h2 : IxCC.Sem.Forall2 R xs₂ ys₂) :
    IxCC.Sem.Forall2 R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons h _ ih => exact .cons h ih

theorem StructuredArgs.append {f : FrontFir}
    {s1 s2 : List Src.Value} {f1 f2 : List Fir.Val}
    (h1 : StructuredArgs f s1 f1) (h2 : StructuredArgs f s2 f2) :
    StructuredArgs f (s1 ++ s2) (f1 ++ f2) :=
  ⟨h1.anfArgs ++ h2.anfArgs,
   fun v hmem => by
     rcases List.mem_append.mp hmem with hm | hm
     · exact h1.firstOrder v hm
     · exact h2.firstOrder v hm,
   fun G => by rw [List.map_append]; exact lamForall2_append (h1.srcToLam G) (h2.srcToLam G),
   semForall2_append h1.anfToFir h2.anfToFir⟩

theorem StructuredArgs.ofNats (f : FrontFir) : ∀ (ns : List Nat),
    StructuredArgs f (ns.map .lit) (ns.map fun n => .lit (.nat n))
  | [] => .nil f
  | n :: ns => .cons_nat n (ofNats f ns)

private theorem lamForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

private theorem semForall2_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : IxCC.Sem.Forall2 R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem StructuredArgs.length_eq {f : FrontFir} {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (h : StructuredArgs f srcArgs firArgs) :
    srcArgs.length = h.anfArgs.length ∧ h.anfArgs.length = firArgs.length := by
  have h1 := lamForall2_length (h.srcToLam (fun _ _ => False))
  rw [List.length_map] at h1
  exact ⟨h1, semForall2_length h.anfToFir⟩

/-! ### Middle-End and Front-to-Fir Refinement for Structured Inputs -/

private theorem forall2_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : Lam.Erase.Proof.Forall2 R xs ys) :
    ∀ {idx : Nat} {a : α}, xs[idx]? = some a → ∃ b, ys[idx]? = some b ∧ R a b := by
  induction h with
  | nil => intro idx a ha; simp at ha
  | cons hab _ ih =>
    intro idx a ha
    cases idx with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha
      subst ha
      exact ⟨_, rfl, hab⟩
    | succ idx' =>
      simp only [List.getElem?_cons_succ] at ha
      exact ih ha

/-- Middle-end refinement (`anfOf`) on arbitrary first-order arguments `xs`. -/
theorem anfOf_refines_fo {c : Cert} {src : Src.Program} {lam : Lam.Program} {A : Anf.Program}
    {cap : Nat} (h : anfOf c src lam cap = .ok A) (idx : Nat) (xs : List Anf.Val)
    (hfo : ∀ v ∈ xs, Anf.isFirstOrderVal v = true)
    (hcov : ExactDeclaredFO src idx xs.length ∨ Anf.Pipeline.run c.mid lam cap = .ok A) :
    Behaviour.Refines Eq (Anf.lamBehavAt lam idx (xs.map Anf.lamOfFO)) (Anf.behavAt A idx xs) := by
  rcases hcov with hexact | hunch
  · obtain ⟨pre, hpre, hcl⟩ := anfOf_ok h
    obtain ⟨decl, hdecl, hclos⟩ := closuresOf_ok hcl
    have hLamPre := Anf.Pipeline.Proof.run_refines_fo hpre idx xs hfo
    have hdeclIdx : ∀ n, decl[idx]? = some n → xs.length = n := by
      intro n hn
      obtain ⟨addr, root, hr, hd⟩ := declaredCounts_get hdecl hn
      exact hexact addr root hr n hd
    have hPreA := Anf.Pipeline.Proof.closures_refines_fo (Anf.Pipeline.Proof.run_wf hpre) hclos
      idx xs hfo hdeclIdx
    exact (hLamPre.trans hPreA).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  · exact Anf.Pipeline.Proof.run_refines_fo hunch idx xs hfo

/-- Any terminating `Fir.run` automatically implies the target function exists and
received exactly `fd.params.length` arguments. -/
theorem fir_run_ok_arity {F : Fir.Program} {k : Nat} {g : Fir.FunId} {args : List Fir.Val}
    {w : Fir.Val} (hrun : Fir.run F k g args = .ok w) :
    ∃ fd, F.fun? g = some fd ∧ args.length = fd.params.length := by
  rw [Fir.run_eq, Fir.evalCall_eq] at hrun
  cases hf : F.fun? g with
  | none => rw [hf] at hrun; cases hrun
  | some fd =>
    rw [hf] at hrun
    by_cases hlen : args.length = fd.params.length
    · exact ⟨fd, rfl, hlen⟩
    · simp [Result.ofOption, Fir.callFun, hlen] at hrun

private theorem result_ofOption_ne_resource {α : Type} (o : Option α) (fl : Sem.Resource) :
    Result.ofOption o ≠ .resource fl := by
  cases o <;> simp [Result.ofOption]

private theorem result_bind_ne_resource {α β : Type} {r : Result α} {f : α → Result β}
    {fl : Sem.Resource} (hr : r ≠ .resource fl) (hf : ∀ a, r = .ok a → f a ≠ .resource fl) :
    r.bind f ≠ .resource fl := by
  cases r with
  | ok a => exact hf a rfl
  | timeout => simp [Result.bind]
  | resource fl' =>
    intro h
    simp only [Result.bind, Result.resource.injEq] at h
    exact hr (by subst h; rfl)
  | trap => simp [Result.bind]
  | stuck => simp [Result.bind]

private theorem fir_arrResult_ne_resource (lc : Option (Fir.CtorInfo × Fir.CtorInfo))
    (op : Lam.Prim) (vs : List Fir.Val) (fl : Sem.Resource) :
    Fir.arrResult lc op vs ≠ .resource fl := by
  cases op with
  | arr aop => exact Src.ArrOp.eval_ne_resource (Fir.modelOf lc) aop vs fl
  | _ => simp [Fir.arrResult]

private theorem fir_primResult_ne_resource (P : Fir.Program) (op : Lam.Prim)
    (vs : List Fir.Val) (fl : Sem.Resource) :
    Fir.primResult P op vs ≠ .resource fl := by
  unfold Fir.primResult
  cases Fir.natArgs vs with
  | none => exact fir_arrResult_ne_resource _ op vs fl
  | some ns =>
    cases op.sem ns with
    | none => exact fir_arrResult_ne_resource _ op vs fl
    | some sv =>
      cases sv with
      | nat _ => simp
      | bool _ => exact result_ofOption_ne_resource _ fl

/-- `Fir.evalRhs` never returns `.resource`. -/
theorem fir_evalRhs_ne_resource (P : Fir.Program) (ρ : Fir.Env) (r : Fir.Rhs)
    (fl : Sem.Resource) : Fir.evalRhs P ρ r ≠ .resource fl := by
  cases r with
  | arg _ => exact result_ofOption_ne_resource _ fl
  | ctor _ _ =>
    rw [Fir.evalRhs_ctor]
    exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun _ _ => by
      split <;> simp
  | proj _ _ _ =>
    rw [Fir.evalRhs_proj]
    refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun v _ => ?_
    unfold Fir.projVal
    cases v.asCtor P.known with
    | none => simp
    | some _ => split <;> [exact result_ofOption_ne_resource _ fl; simp]
  | prim op _ =>
    rw [Fir.evalRhs_prim]
    exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ =>
      fir_primResult_ne_resource P op vs fl
  | call .. => simp [Fir.evalRhs]

/-- `Fir.eval` never returns `.resource`. -/
theorem fir_eval_ne_resource (P : Fir.Program) (fl : Sem.Resource) :
    ∀ k ρ J c, Fir.eval P k ρ J c ≠ .resource fl := by
  intro k
  induction k using Nat.strongRecOn with
  | _ k ihK =>
    have hCall : ∀ g vs, Fir.evalCall P k g vs ≠ .resource fl := by
      intro g vs
      rw [Fir.evalCall_eq]
      refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun fd _ => ?_
      unfold Fir.callFun
      split
      · cases k with
        | zero => simp [Sem.later]
        | succ k' => exact ihK k' (Nat.lt_succ_self k') _ [] fd.body
      · simp
    have byW : ∀ w ρ J c, c.size + Fir.jweight J = w → Fir.eval P k ρ J c ≠ .resource fl := by
      intro w
      induction w using Nat.strongRecOn with
      | _ w ihW =>
        intro ρ J c hw
        cases c with
        | bind x rhs k' =>
          cases rhs with
          | call g as =>
            rw [Fir.eval_bindCall]
            refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ =>
              result_bind_ne_resource (hCall g vs) fun v _ =>
                ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                  (ρ.insert x v) J k' rfl
          | arg a =>
            rw [Fir.eval_bind_arg]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.arg a) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | ctor ci as =>
            rw [Fir.eval_bind_ctor]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.ctor ci as) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | proj y ci i =>
            rw [Fir.eval_bind_proj]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.proj y ci i) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
          | prim op as =>
            rw [Fir.eval_bind_prim]
            exact result_bind_ne_resource (fir_evalRhs_ne_resource P ρ (.prim op as) fl) fun v _ =>
              ihW (k'.size + Fir.jweight J) (by simp [Fir.Code.size] at hw; omega)
                (ρ.insert x v) J k' rfl
        | jp j ps isRec b k' =>
          rw [Fir.eval_jp]
          exact ihW (k'.size + Fir.jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec := isRec } :: J))
            (by simp [Fir.Code.size, Fir.jweight, Fir.JEntry.weight] at hw ⊢; omega)
            ρ _ k' rfl
        | jmp j _ =>
          rw [Fir.eval_jmp]
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun p hp => ?_
          have hlook : Fir.lookupJ j J = some p := by
            cases hl : Fir.lookupJ j J with
            | none => rw [hl] at hp; cases hp
            | some _ => rw [hl] at hp; cases hp; rfl
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun _ _ => ?_
          unfold Fir.jumpTo
          split
          · cases hch : p.1.charged with
            | true =>
              simp only [↓reduceIte]
              cases k with
              | zero => simp [Sem.later]
              | succ k' => exact ihK k' (Nat.lt_succ_self k') _ _ p.1.body
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              have hm := Fir.jump_measure hlook hch
              exact ihW (p.1.body.size + Fir.jweight (p.1.after p.2))
                (by simp [Fir.Code.size] at hm hw; omega) _ _ p.1.body rfl
          · simp
        | «case» _ alts d =>
          rw [Fir.eval_case]
          refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun v _ => ?_
          cases v.asCtor P.known with
          | none => simp
          | some pk =>
            have hAlts : ∀ (alts' : List Fir.Alt),
                Fir.Code.altsSize alts' + Fir.Code.optSize d + Fir.jweight J < w →
                Fir.evalAlts P k ρ J pk.1 alts' d ≠ .resource fl := by
              intro alts'
              induction alts' with
              | nil =>
                intro hlt
                rw [Fir.evalAlts_nil]
                cases d with
                | none => simp
                | some dc =>
                  exact ihW (dc.size + Fir.jweight J)
                    (by simp [Fir.Code.altsSize, Fir.Code.optSize] at hlt; omega) ρ J dc rfl
              | cons alt rest ihA =>
                intro hlt
                rcases alt with ⟨_, body⟩
                rw [Fir.evalAlts_cons]
                split
                · exact ihW (body.size + Fir.jweight J)
                    (by simp [Fir.Code.altsSize] at hlt; omega) ρ J body rfl
                · exact ihA (by
                    have hpos := Fir.Code.size_pos body
                    simp [Fir.Code.altsSize] at hlt ⊢; omega)
            exact hAlts alts (by simp [Fir.Code.size] at hw; omega)
        | ret _ =>
          rw [Fir.eval_ret]
          exact result_ofOption_ne_resource _ fl
        | tcall g _ =>
          rw [Fir.eval_tcall]
          exact result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun vs _ => hCall g vs
        | trap =>
          rw [Fir.eval_trap]; simp
    intro ρ J c
    exact byW (c.size + Fir.jweight J) ρ J c rfl

/-- `Fir.run` never returns `.resource`. -/
theorem fir_run_ne_resource (P : Fir.Program) (k : Nat) (g : Fir.FunId) (args : List Fir.Val)
    (fl : Sem.Resource) : Fir.run P k g args ≠ .resource fl := by
  rw [Fir.run_eq, Fir.evalCall_eq]
  refine result_bind_ne_resource (result_ofOption_ne_resource _ fl) fun fd _ => ?_
  unfold Fir.callFun
  split
  · cases k with
    | zero => simp [Sem.later]
    | succ k' => exact fir_eval_ne_resource P fl k' _ [] fd.body
  · simp

/-- **Structured front-half refinement (`Src` → `Fir`)**: generalizes `Recheck.front_fir`
from `List Nat` inputs to arbitrary `StructuredArgs`. -/
theorem front_fir_structured {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length) :
    Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k root srcArgs).map f.srcObs)
      (behaviour fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) := by
  obtain ⟨-, ⟨_, herase⟩, hanfOf, hfir⟩ := runFir_spec h
  have hlenEq := hargs.length_eq
  -- 1. Src → Lam
  obtain ⟨G, hF2⟩ := Lam.Erase.Proof.erase_correct herase
  have hmapIdx : (f.src.roots.map (·.2))[idx]? = some root := by simp [hsrc]
  obtain ⟨gLam, hlamIdx, hsimLam⟩ := forall2_getElem? hF2 hmapIdx
  have hSrcLamSim : Sem.Sim (Lam.Erase.Proof.VR (Lam.Erase.Input.ofProgram f.src f.checked) G) id
      (fun k => Src.run f.src k root srcArgs)
      (fun k => Lam.run f.lam k gLam (hargs.anfArgs.map Anf.lamOfFO)) :=
    hsimLam srcArgs (hargs.anfArgs.map Anf.lamOfFO) (hargs.srcToLam G)
  have hSrcLam : Behaviour.Refines Eq
      (behaviour fun k => (Src.run f.src k root srcArgs).map f.srcObs)
      (Anf.lamBehavAt f.lam idx (hargs.anfArgs.map Anf.lamOfFO)) := by
    have hbeh := (hSrcLamSim.map_eq (g₁ := f.srcObs) (g₂ := Lam.Erase.Proof.obsV)
      fun _ _ hvr => Lam.Erase.Proof.vr_obs hvr).refines
      (ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _)
      (ClockMono.bind (Lam.run_mono (P := f.lam) gLam (hargs.anfArgs.map Anf.lamOfFO))
        fun _ => ClockMono.const _)
    unfold Anf.lamBehavAt Anf.lamRunAt
    simp only [hlamIdx]
    exact hbeh
  -- 2. Lam → Anf
  have hcovAnf : ExactDeclaredFO f.src idx hargs.anfArgs.length ∨
      Anf.Pipeline.run c.mid f.lam cfg.maxBackWork = .ok f.anf := by
    rw [hlenEq.2]; exact hcov
  have hLamAnf := anfOf_refines_fo hanfOf idx hargs.anfArgs hargs.firstOrder hcovAnf
  -- 3. Anf → Fir
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  obtain ⟨gd, hgd⟩ := Fir.Proof.lower_global hfir hgLt
  have hAnfFirSim := Fir.Proof.run_sim hfir hgLt hgd hargs.anfToFir (hlenEq.2.trans (har gd hgd))
  have hAnfFir : Behaviour.Refines Eq
      (Anf.behavAt f.anf idx hargs.anfArgs)
      (behaviour fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) := by
    have hbeh := (hAnfFirSim.map_eq fun _ _ hvr => Fir.Proof.vr_obs hvr).refines
      (ClockMono.bind (Anf.run_mono f.anf g hargs.anfArgs) fun _ => ClockMono.const _)
      (ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _)
    unfold Anf.behavAt Anf.runAt
    simp only [hanfIdx]
    exact hbeh
  -- 4. Compose
  have hSrcAnf := (hSrcLam.trans hLamAnf).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (hSrcAnf.trans hAnfFir).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

private theorem result_map_eq_ok {α β : Type} {f : α → β} {r : Result α} {b : β}
    (h : r.map f = .ok b) : ∃ a, r = .ok a ∧ f a = b := by
  cases r with
  | ok a => simp [Result.map] at h; exact ⟨a, rfl, h⟩
  | timeout | resource _ | trap | stuck => simp [Result.map, Result.bind] at h

private theorem result_map_eq_stuck {α β : Type} {f : α → β} {r : Result α}
    (h : r.map f = .stuck) : r = .stuck := by
  cases r with
  | stuck => rfl
  | ok _ | timeout | resource _ | trap => simp [Result.map, Result.bind] at h

private theorem result_map_eq_resource {α β : Type} {f : α → β} {r : Result α} {fl : Sem.Resource}
    (h : r.map f = .resource fl) : r = .resource fl := by
  cases r with
  | resource fl' => simp [Result.map, Result.bind] at h; subst h; rfl
  | ok _ | timeout | trap | stuck => simp [Result.map, Result.bind] at h

/-- **Structured forward simulation (`Src` → `Fir`)**: because `Fir.run` never produces
a resource failure (`fir_run_ne_resource`), any terminating `Src.run` on aligned
structured first-order arguments yields a terminating `Fir.run` with equal observation.
This directly discharges `BoundSound.body_spec` from a translator totality theorem. -/
theorem front_fir_structured_forward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    (har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length)
    {kSrc : Nat} {vSrc : Src.Value} (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc) :
    ∃ kFir w, Fir.run f.fir kFir g firArgs = .ok w ∧ f.srcObs vSrc = Fir.obsV w := by
  have href := front_fir_structured h hsrc hexp hargs hcov har
  have hmonoSrc : ClockMono (fun k => (Src.run f.src k root srcArgs).map f.srcObs) :=
    ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _
  have hmonoFir : ClockMono (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) :=
    ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _
  have hbehSrc : behaviour (fun k => (Src.run f.src k root srcArgs).map f.srcObs) =
      .terminates (f.srcObs vSrc) :=
    (Sem.behaviour_eq_terminates_iff hmonoSrc).2 ⟨kSrc, by simp [Result.map, hSrcRun]⟩
  rw [hbehSrc] at href
  generalize hbf : behaviour (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) = bf at href
  cases href with
  | terminates hEq =>
    obtain ⟨kFir, hkFir⟩ := (Sem.behaviour_eq_terminates_iff hmonoFir).1 hbf
    obtain ⟨w, hFirOk, hObsW⟩ := result_map_eq_ok hkFir
    exact ⟨kFir, w, hFirOk, hEq.trans hObsW.symm⟩
  | resource fl =>
    obtain ⟨kFir, hkFir⟩ := (Sem.behaviour_eq_resource_iff hmonoFir).1 hbf
    exact False.elim (fir_run_ne_resource f.fir kFir g firArgs fl (result_map_eq_resource hkFir))

/-- **Structured backward simulation (`Fir` → `Src`)**: any terminating `Fir.run` on
structured first-order arguments comes from a terminating `Src.run` with equal observation,
or a stuck `Src.run`. Exact arity is discharged automatically from `hrun`. -/
theorem front_fir_structured_backward {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {k : Nat} {w : Fir.Val} (hrun : Fir.run f.fir k g firArgs = .ok w) :
    (∃ k' v, Src.run f.src k' root srcArgs = .ok v ∧ f.srcObs v = Fir.obsV w) ∨
      ∃ k', Src.run f.src k' root srcArgs = .stuck := by
  obtain ⟨-, -, -, hfir⟩ := runFir_spec h
  obtain ⟨fd, hfd, hargLen⟩ := fir_run_ok_arity hrun
  have hanfIdx : f.anf.roots[idx]? = some g := by
    rw [← (Fir.Proof.lower_fields hfir).2.1]; exact hexp
  have hgLt : g < f.anf.size := (Fir.Proof.lower_ok hfir).2.2.1 g (List.mem_of_getElem? hanfIdx)
  have har : ∀ gd, f.anf.global? g = some gd → firArgs.length = gd.ps.length := by
    intro gd hgd
    obtain ⟨fd', hfd', hfun⟩ := Fir.Proof.lower_fun hfir hgd hgLt
    rw [hfd, Option.some.injEq] at hfd'
    subst hfd'
    obtain ⟨_, _, hfp⟩ := Fir.Proof.function_ok hfun
    rw [hargLen, hfp]
    simp
  have href := front_fir_structured h hsrc hexp hargs hcov har
  have hmonoSrc : ClockMono (fun k => (Src.run f.src k root srcArgs).map f.srcObs) :=
    ClockMono.bind (Src.run_mono f.src root srcArgs) fun _ => ClockMono.const _
  have hmonoFir : ClockMono (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) :=
    ClockMono.bind (Fir.run_mono f.fir g firArgs) fun _ => ClockMono.const _
  have hbehFir : behaviour (fun k => (Fir.run f.fir k g firArgs).map Fir.obsV) =
      .terminates (Fir.obsV w) :=
    (Sem.behaviour_eq_terminates_iff hmonoFir).2 ⟨k, by simp [Result.map, hrun]⟩
  rw [hbehFir] at href
  rcases href.of_terminates with ⟨o, ho, hEq⟩ | hst
  · obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_terminates_iff hmonoSrc).1 ho
    obtain ⟨v, hSrcOk, hObsV⟩ := result_map_eq_ok hk'
    exact .inl ⟨k', v, hSrcOk, hObsV.trans hEq⟩
  · obtain ⟨k', hk'⟩ := (Sem.behaviour_eq_stuck_iff hmonoSrc).1 hst
    exact .inr ⟨k', result_map_eq_stuck hk'⟩

/-- **Structured verification bridge (general observation):**
combining `Recheck.runFir`, `StructuredArgs`, `CoveredFO`, a total `Src.run` proof
(removing the stuck-source disjunct via `src_run_not_stuck` and `src_run_unique`),
and a terminating `Fir.run` proves their observations are equal. -/
theorem verify_of_fir_run_obs {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {kSrc : Nat} {vSrc : Src.Value}
    (hSrcRun : Src.run f.src kSrc root srcArgs = .ok vSrc)
    {kFir : Nat} {w : Fir.Val} (hrun : Fir.run f.fir kFir g firArgs = .ok w) :
    f.srcObs vSrc = Fir.obsV w := by
  rcases front_fir_structured_backward h hsrc hexp hargs hcov hrun with
    ⟨k', v', hSrcRun', hObs⟩ | ⟨kStuck, hStuck⟩
  · have hv : v' = vSrc := src_run_unique hSrcRun hSrcRun'
    rwa [hv] at hObs
  · exact False.elim (src_run_not_stuck hSrcRun hStuck)

/-- **Structured verification bridge (`Nat` result):**
given `Recheck.runFir cfg P c = .ok f`, aligned structured inputs, a total translator
evaluation `∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧ Src.readbackAll f.src vSrc = some (.nat n)`,
and a terminating Fir execution `Fir.run f.fir kFir g firArgs = .ok (.lit (.nat m))`,
concludes `n = m`. -/
theorem verify_of_fir_run {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {n m : Nat}
    (htrans : ∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧
      Src.readbackAll f.src vSrc = some (.nat n))
    {kFir : Nat} (hrun : Fir.run f.fir kFir g firArgs = .ok (.lit (.nat m))) :
    n = m := by
  obtain ⟨kSrc, vSrc, hSrcRun, hRb⟩ := htrans
  have hobs := verify_of_fir_run_obs h hsrc hexp hargs hcov hSrcRun hrun
  rw [srcObs_of_readbackAll_nat hRb] at hobs
  have hfirObs : Fir.obsV (.lit (.nat m)) = some (.nat m) := rfl
  rw [hfirObs] at hobs
  cases hobs
  rfl

/-- Specialization of `verify_of_fir_run` for a `1` (`true` / accepted) Fir outcome. -/
theorem verify_of_fir_run_one {cfg : Config} {P : Src.Program} {c : Cert} {f : FrontFir}
    (h : runFir cfg P c = .ok f)
    {idx : Nat} {addr : Ixon.Address} {root : Src.CId} {g : Fir.FunId}
    (hsrc : f.src.roots[idx]? = some (addr, root))
    (hexp : f.fir.exports[idx]? = some g)
    {srcArgs : List Src.Value} {firArgs : List Fir.Val}
    (hargs : StructuredArgs f srcArgs firArgs)
    (hcov : f.CoveredFO cfg c idx firArgs.length)
    {n : Nat}
    (htrans : ∃ kSrc vSrc, Src.run f.src kSrc root srcArgs = .ok vSrc ∧
      Src.readbackAll f.src vSrc = some (.nat n))
    {kFir : Nat} (hrun : Fir.run f.fir kFir g firArgs = .ok (.lit (.nat 1))) :
    n = 1 :=
  verify_of_fir_run h hsrc hexp hargs hcov htrans hrun

/-! ## Axiom Fences -/

/--
info: 'IxCC.Recheck.src_run_unique' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms src_run_unique

/--
info: 'IxCC.Recheck.src_run_not_stuck' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms src_run_not_stuck

/--
info: 'IxCC.Recheck.fir_run_ne_resource' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms fir_run_ne_resource

/--
info: 'IxCC.Recheck.front_fir_structured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured

/--
info: 'IxCC.Recheck.front_fir_structured_forward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_forward

/--
info: 'IxCC.Recheck.front_fir_structured_backward' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms front_fir_structured_backward

/--
info: 'IxCC.Recheck.verify_of_fir_run' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms verify_of_fir_run

end IxCC.Recheck
