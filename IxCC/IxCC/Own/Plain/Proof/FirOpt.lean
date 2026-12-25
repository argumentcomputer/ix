import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.TailAssoc
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.ArityRaise
import IxCC.Own.Plain.Proof.SmallInline
import IxCC.Own.Plain.Proof.CtorFold
import IxCC.Own.Plain.Proof.UnboxReturn
import IxCC.Own.Plain.Proof.SpecInline
import IxCC.Own.Plain.Proof.ProjHoist
import IxCC.Own.Plain.Proof.LoopUnroll
import IxCC.Own.Plain.Proof.ArrLitFuse
import IxCC.Own.Plain.Proof.NatDemand
import IxCC.Own.Plain.Proof.PreLoopAlias
import IxCC.Own.Plain.Proof.WordToNatFuse
import IxCC.Own.Plain.Proof.UntailBorrow
import IxCC.Own.Plain.Proof.AlphaRename
import IxCC.Own.Plain.Proof.Admission

/-! # Combined soundness proof for `IxCC.Own.Plain.FirOpt` -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir
open IxCC.Sem (Sim Lang)

theorem runRaw_size_le {A : CopyGate.Gate} (P : Fir.Program) : P.size ≤ (runRaw A P).size := by
  unfold runRaw
  rw [AlphaRename.run_size, UntailBorrow.run_size, WordToNatFuse.run_size,
    PreLoopAlias.run_size, NatDemand.run_size, ArrLitFuse.run_size,
    LoopUnroll.run_size, Sink.run_size, CtorFold.run_size]
  refine Nat.le_trans ?_ (UnboxProd.step_size_le _)
  rw [CtorFold.run_size, ProjHoist.run_size, SpecInline.run_size,
    UnboxReturn.run_size, CtorFold.run_size, SmallInline.run_size]
  let P2 := CafHoist.run (Sink.run P)
  have h0 : P.size = P2.size := by simp [P2, CafHoist.run_size, Sink.run_size]
  rw [h0]
  exact Nat.le_trans (TailAssoc.run_size_le P2)
    (Nat.le_trans (UnboxProd.run_size_le (TailAssoc.run P2))
      (ArityRaise.run_size_le (UnboxProd.run (TailAssoc.run P2))))

theorem run_size_le {A : CopyGate.Gate} (P : Fir.Program) : P.size ≤ (run A P).size := by
  rw [run, plainLowerFir_size]
  exact runRaw_size_le P

theorem runRaw_exports {A : CopyGate.Gate} (P : Fir.Program) : (runRaw A P).exports = P.exports := by
  simp only [runRaw, AlphaRename.run_exports, UntailBorrow.run_exports, WordToNatFuse.run_exports,
    PreLoopAlias.run_exports, NatDemand.run_exports,
    ArrLitFuse.run_exports, LoopUnroll.run_exports, Sink.run_exports, CtorFold.run_exports,
    UnboxProd.step_exports, ProjHoist.run_exports,
    SpecInline.run_exports, UnboxReturn.run_exports, SmallInline.run_exports,
    ArityRaise.run_exports, UnboxProd.run_exports, TailAssoc.run_exports, CafHoist.run_exports]

theorem run_exports {A : CopyGate.Gate} (P : Fir.Program) : (run A P).exports = P.exports := by
  rw [run, plainLowerFir_exports]
  exact runRaw_exports P

theorem runRaw_ctors {A : CopyGate.Gate} (P : Fir.Program) : (runRaw A P).ctors = P.ctors := by
  simp only [runRaw, AlphaRename.run_ctors, UntailBorrow.run_ctors, WordToNatFuse.run_ctors,
    PreLoopAlias.run_ctors, NatDemand.run_ctors,
    ArrLitFuse.run_ctors, LoopUnroll.run_ctors, Sink.run_ctors, CtorFold.run_ctors,
    UnboxProd.step_ctors, ProjHoist.run_ctors,
    SpecInline.run_ctors, UnboxReturn.run_ctors, SmallInline.run_ctors,
    ArityRaise.run_ctors, UnboxProd.run_ctors, TailAssoc.run_ctors, CafHoist.run_ctors]

theorem run_ctors {A : CopyGate.Gate} (P : Fir.Program) : (run A P).ctors = P.ctors := by
  rw [run, plainLowerFir_ctors]
  exact runRaw_ctors P

theorem runRaw_known {A : CopyGate.Gate} (P : Fir.Program) : (runRaw A P).known = P.known := by
  simp only [runRaw, AlphaRename.run_known, UntailBorrow.run_known, WordToNatFuse.run_known,
    PreLoopAlias.run_known, NatDemand.run_known,
    ArrLitFuse.run_known, LoopUnroll.run_known, Sink.run_known, CtorFold.run_known,
    UnboxProd.step_known, ProjHoist.run_known,
    SpecInline.run_known, UnboxReturn.run_known, SmallInline.run_known,
    ArityRaise.run_known, UnboxProd.run_known, TailAssoc.run_known, CafHoist.run_known]

theorem run_known {A : CopyGate.Gate} (P : Fir.Program) : (run A P).known = P.known := by
  rw [run, plainLowerFir_known]
  exact runRaw_known P

/-- Combined clock map for `FirOpt.run`. -/
noncomputable def clockMap (A : CopyGate.Gate) (P : Fir.Program) (i : Nat × List Nat) (k : Nat) : Nat :=
  let P2 := CafHoist.run (Sink.run P)
  let P3u := UnboxReturn.run A (CtorFold.run (SmallInline.run A (ArityRaise.run (UnboxProd.run (TailAssoc.run P2)))))
  TailAssoc.clockMap P2 i
    (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1

theorem runRaw_sim {A : CopyGate.Gate} (P : Fir.Program) (i : Nat × List Nat) :
    Sim Eq (clockMap A P i) (firRun P i) (firRun (runRaw A P) i) := by
  unfold runRaw clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P2t := TailAssoc.run P2
  let P3 := UnboxProd.run P2t
  let P3a := ArityRaise.run P3
  let P3i := SmallInline.run A P3a
  let P3f := CtorFold.run P3i
  let P3u := UnboxReturn.run A P3f
  let P4 := SpecInline.run P3u
  let P4p := ProjHoist.run P4
  let P4c := CtorFold.run P4p
  let P4up := UnboxProd.step P4c
  let P4c2 := CtorFold.run P4up
  let P4s := Sink.run P4c2
  let P4u := LoopUnroll.run P4s
  let P4f := ArrLitFuse.run P4u
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  let P5w := WordToNatFuse.run P5a
  let P5u := UntailBorrow.run P5w
  let P6 := AlphaRename.run P5u
  have s12 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P2 i) :=
    (Sim.comp (Lang.mono P2 i) (Sink.run_sim P i) (CafHoist.run_sim P1 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s12t : Sim Eq (fun k => TailAssoc.clockMap P2 i k + 1) (firRun P i) (firRun P2t i) :=
    (Sim.comp (Lang.mono P2t i) s12 (TailAssoc.tailAssoc_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq (fun k => TailAssoc.clockMap P2 i k + 1) (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12t (UnboxProd.run_sim P2t i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13a : Sim Eq (fun k => TailAssoc.clockMap P2 i k + 1) (firRun P i) (firRun P3a i) :=
    (Sim.comp (Lang.mono P3a i) s13 (ArityRaise.run_sim P3 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13i : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap k) + 1)
      (firRun P i) (firRun P3i i) :=
    (Sim.comp (Lang.mono P3i i) s13a (SmallInline.run_sim A P3a i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13f : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap k) + 1)
      (firRun P i) (firRun P3f i) :=
    (Sim.comp (Lang.mono P3f i) s13i (CtorFold.run_sim P3i i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13u : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap k)) + 1)
      (firRun P i) (firRun P3u i) :=
    (Sim.comp (Lang.mono P3u i) s13f (UnboxReturn.run_sim A P3f i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13u (SpecInline.run_sim P3u i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14p : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4p i) :=
    (Sim.comp (Lang.mono P4p i) s14 (ProjHoist.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14c : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4c i) :=
    (Sim.comp (Lang.mono P4c i) s14p (CtorFold.run_sim P4p i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14up : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4up i) :=
    (Sim.comp (Lang.mono P4up i) s14c (UnboxProd.step_sim P4c i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14c2 : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4c2 i) :=
    (Sim.comp (Lang.mono P4c2 i) s14up (CtorFold.run_sim P4up i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14s : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4s i) :=
    (Sim.comp (Lang.mono P4s i) s14c2 (Sink.run_sim P4c2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14u : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P4u i) :=
    (Sim.comp (Lang.mono P4u i) s14s (LoopUnroll.run_sim P4s i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14f : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P4f i) :=
    (Sim.comp (Lang.mono P4f i) s14u (ArrLitFuse.run_sim P4u i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15 : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P5 i) :=
    (Sim.comp (Lang.mono P5 i) s14f (NatDemand.run_sim P4f i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15a : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P5a i) :=
    (Sim.comp (Lang.mono P5a i) s15 (PreLoopAlias.run_sim P5 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15w : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P5w i) :=
    (Sim.comp (Lang.mono P5w i) s15a (WordToNatFuse.run_sim P5a i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15u : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1)
      (firRun P i) (firRun P5u i) :=
    (Sim.comp (Lang.mono P5u i) s15w (UntailBorrow.run_sim P5w i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono P6 i) s15u (AlphaRename.run_sim P5u i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

private theorem firRun_normalizeProgramContracts_eq (F : Fir.Program) (i : Nat × List Nat) (k : Nat) :
    firRun (normalizeProgramContracts F) i k = firRun F i k := by
  obtain ⟨r, ns⟩ := i
  unfold firRun
  have hex : (normalizeProgramContracts F).exports = F.exports := rfl
  rw [hex]
  cases F.exports[r]? with
  | none => rfl
  | some f =>
    simp only [normalizeProgramContracts_fun?]
    cases F.fun? f with
    | none => rfl
    | some fd =>
      simp only [Option.map_some, normalizeFunContracts, Sem.entryRun,
        firRun_normalizeProgramContracts]

theorem firRun_plainLowerFir (F : Fir.Program) (i : Nat × List Nat) (k : Nat) :
    firRun (plainLowerFir F) i k = firRun F i k := by
  cases h : programDomain F with
  | true => rw [plainLowerFir_eq_self h]
  | false =>
    rw [plainLowerFir_eq_norm h]
    exact firRun_normalizeProgramContracts_eq F i k

theorem plainLowerFir_sim (F : Fir.Program) (i : Nat × List Nat) :
    Sim Eq id (firRun F i) (firRun (plainLowerFir F) i) where
  forward k _ := ⟨k, by rw [firRun_plainLowerFir]; exact Sem.Result.Refines.refl (fun _ => rfl)⟩
  timeout k h := Or.inl (by rw [firRun_plainLowerFir]; exact h)

theorem run_sim {A : CopyGate.Gate} (P : Fir.Program) (i : Nat × List Nat) :
    Sim Eq (clockMap A P i) (firRun P i) (firRun (run A P) i) := by
  have hraw := runRaw_sim (A := A) P i
  exact (Sim.comp (Lang.mono (run A P) i) hraw (plainLowerFir_sim (runRaw A P) i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained {A : CopyGate.Gate} (P : Fir.Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run A P) i) :=
  (run_sim (A := A) P i).refines (Lang.mono P i) (Lang.mono (run A P) i)

theorem run_refines {A : CopyGate.Gate} (P : Fir.Program) : Sem.Refines P (run A P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap A P i, (run_sim (A := A) P i).mono fun _ _ h => by rw [h]; rfl⟩

/-! ## Call-level simulation for exported functions -/

open Classical in
/-- The first clock (chosen classically) at which `c` stops timing out, or the identity when
`c` times out at every clock. -/
noncomputable def refClock {α : Type} (c : Nat → Sem.Result α) (k : Nat) : Nat :=
  if h : ∃ k₁, c k₁ ≠ .timeout then Classical.choose h else k

private theorem exists_ne_timeout_of_behaviour {α : Type} {c : Nat → Sem.Result α}
    {b : Sem.Behaviour α} (hb : Sem.behaviour c = b) (hnd : b ≠ .diverges) :
    ∃ k, c k ≠ .timeout :=
  Classical.byContradiction fun h => by
    have hdiv : ∀ k, c k = .timeout := fun k =>
      Classical.byContradiction fun hk => h ⟨k, hk⟩
    rw [Sem.behaviour_of_forall_timeout hdiv] at hb
    exact hnd hb.symm

private theorem result_refines_of_toBehaviour {α : Type} {r₁ r₂ : Sem.Result α}
    (h₂ : r₂ ≠ .timeout) (h : Sem.Behaviour.Refines Eq r₁.toBehaviour r₂.toBehaviour) :
    Sem.Result.Refines Eq r₁ r₂ := by
  cases r₂ with
  | timeout => exact absurd rfl h₂
  | resource e => exact .resource e
  | ok w =>
    cases r₁ with
    | stuck => exact .stuck
    | ok v =>
      simp only [Sem.Result.toBehaviour_ok] at h
      cases h with
      | terminates hr => exact .ok hr
    | timeout => simp only [Sem.Result.toBehaviour_ok, Sem.Result.toBehaviour_timeout] at h; cases h
    | trap => simp only [Sem.Result.toBehaviour_ok, Sem.Result.toBehaviour_trap] at h; cases h
    | resource e =>
      simp only [Sem.Result.toBehaviour_ok, Sem.Result.toBehaviour_resource] at h; cases h
  | trap =>
    cases r₁ with
    | stuck => exact .stuck
    | trap => exact .trap
    | ok v => simp only [Sem.Result.toBehaviour_ok, Sem.Result.toBehaviour_trap] at h; cases h
    | timeout => simp only [Sem.Result.toBehaviour_timeout, Sem.Result.toBehaviour_trap] at h; cases h
    | resource e =>
      simp only [Sem.Result.toBehaviour_trap, Sem.Result.toBehaviour_resource] at h; cases h
  | stuck =>
    cases r₁ with
    | stuck => exact .stuck
    | ok v => simp only [Sem.Result.toBehaviour_ok, Sem.Result.toBehaviour_stuck] at h; cases h
    | timeout => simp only [Sem.Result.toBehaviour_timeout, Sem.Result.toBehaviour_stuck] at h; cases h
    | trap => simp only [Sem.Result.toBehaviour_trap, Sem.Result.toBehaviour_stuck] at h; cases h
    | resource e =>
      simp only [Sem.Result.toBehaviour_stuck, Sem.Result.toBehaviour_resource] at h; cases h

/-- A behavioural `Eq` refinement between clock-monotone semantics yields a clocked
simulation with clock map `refClock c₁`. -/
theorem sim_of_behaviour_refines {α : Type} {c₁ c₂ : Nat → Sem.Result α}
    (hm1 : Sem.ClockMono c₁) (hm2 : Sem.ClockMono c₂)
    (hret : Sem.Behaviour.Refines Eq (Sem.behaviour c₁) (Sem.behaviour c₂)) :
    Sim Eq (refClock c₁) c₁ c₂ where
  forward k hk := by
    rw [Sem.behaviour_of_ne_timeout hm1 hk] at hret
    by_cases hs : c₁ k = .stuck
    · rw [hs]; exact ⟨0, .stuck⟩
    · obtain ⟨k₂, hk₂⟩ := exists_ne_timeout_of_behaviour (c := c₂) rfl (by
        intro hd
        rw [hd] at hret
        cases hc : c₁ k with
        | timeout => exact hk hc
        | stuck => exact hs hc
        | ok v => rw [hc, Sem.Result.toBehaviour_ok] at hret; cases hret
        | trap => rw [hc, Sem.Result.toBehaviour_trap] at hret; cases hret
        | resource e => rw [hc, Sem.Result.toBehaviour_resource] at hret; cases hret)
      rw [Sem.behaviour_of_ne_timeout hm2 hk₂] at hret
      exact ⟨k₂, result_refines_of_toBehaviour hk₂ hret⟩
  timeout k hk := by
    unfold refClock at hk
    split at hk
    · next hex => exact absurd hk (Classical.choose_spec hex)
    · next hnex =>
      have hdiv1 : ∀ k₁, c₁ k₁ = .timeout := fun k₁ =>
        Classical.byContradiction fun hk1 => hnex ⟨k₁, hk1⟩
      rw [Sem.behaviour_of_forall_timeout hdiv1] at hret
      generalize hb2 : Sem.behaviour c₂ = b2 at hret
      cases hret with
      | diverges => exact .inl ((Sem.behaviour_eq_diverges_iff hm2).mp hb2 k)
      | resource e =>
        by_cases htk : c₂ k = .timeout
        · exact .inl htk
        · rw [Sem.behaviour_of_ne_timeout hm2 htk] at hb2
          exact .inr ⟨e, Sem.Result.toBehaviour_injective hb2⟩

/-- Behavioural refinement of the call `f vs` from `P` to `Q`. -/
abbrev CallRefines (P Q : Fir.Program) (f : Fir.FunId) (vs : List Fir.Val) : Prop :=
  Sem.Behaviour.Refines Eq (Sem.behaviour fun k => Fir.run P k f vs)
    (Sem.behaviour fun k => Fir.run Q k f vs)

private theorem CallRefines.trans' {P Q R : Fir.Program} {f : Fir.FunId} {vs : List Fir.Val}
    (h₁ : CallRefines P Q f vs) (h₂ : CallRefines Q R f vs) : CallRefines P R f vs :=
  (Sem.Behaviour.Refines.trans h₁ h₂).mono fun _ _ ⟨_, a, b⟩ => a.trans b

private theorem callRefines_of_sim {P Q : Fir.Program} {f : Fir.FunId} {vs : List Fir.Val}
    {c : Nat → Nat}
    (h : Sim Eq c (fun k => Fir.run P k f vs) (fun k => Fir.run Q k f vs)) :
    CallRefines P Q f vs :=
  h.refines (Fir.run_mono P f vs) (Fir.run_mono Q f vs)

theorem run_plainLowerFir (F : Fir.Program) (k : Nat) (f : Fir.FunId) (vs : List Fir.Val) :
    Fir.run (plainLowerFir F) k f vs = Fir.run F k f vs := by
  cases h : programDomain F with
  | true => rw [plainLowerFir_eq_self h]
  | false =>
    rw [plainLowerFir_eq_norm h]
    exact firRun_normalizeProgramContracts F k f vs

theorem plainLowerFir_fun_params (F : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hfd : F.fun? f = some fd) :
    ∃ fd', (plainLowerFir F).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  cases h : programDomain F with
  | true => rw [plainLowerFir_eq_self h]; exact ⟨fd, hfd, rfl⟩
  | false =>
    rw [plainLowerFir_eq_norm h]
    exact ⟨normalizeFunContracts fd, by rw [normalizeProgramContracts_fun?, hfd]; rfl, rfl⟩

theorem run_export_fun_params {A : CopyGate.Gate} (P : Fir.Program) {f : Fir.FunId} {fd : Fir.Fun}
    (hf : f ∈ P.exports) (hfd : P.fun? f = some fd) :
    ∃ fd', (run A P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P2t := TailAssoc.run P2
  let P3 := UnboxProd.run P2t
  let P3a := ArityRaise.run P3
  let P3i := SmallInline.run A P3a
  let P3f := CtorFold.run P3i
  let P3u := UnboxReturn.run A P3f
  let P4 := SpecInline.run P3u
  let P4p := ProjHoist.run P4
  let P4c := CtorFold.run P4p
  let P4up := UnboxProd.step P4c
  let P4c2 := CtorFold.run P4up
  let P4s := Sink.run P4c2
  let P4u := LoopUnroll.run P4s
  let P4f := ArrLitFuse.run P4u
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  let P5w := WordToNatFuse.run P5a
  let P5u := UntailBorrow.run P5w
  let P6 := AlphaRename.run P5u
  have hf1 : f ∈ P1.exports := by simpa [P1, Sink.run_exports] using hf
  have hf3a : f ∈ P3a.exports := by
    simpa [P3a, P3, P2t, P2, P1, ArityRaise.run_exports, UnboxProd.run_exports,
      TailAssoc.run_exports, CafHoist.run_exports, Sink.run_exports] using hf
  have h1 : P1.fun? f = some (Sink.sinkFun fd) := by rw [Sink.run_fun?, hfd]; rfl
  have hp1 : (Sink.sinkFun fd).params.length = fd.params.length := rfl
  obtain ⟨fd2, h2, hp2⟩ := CafHoist.run_export_fun_params P1 hf1 h1
  obtain ⟨fd2t, h2t, hp2t⟩ := TailAssoc.run_fun_params P2 h2
  obtain ⟨fd3, h3, hp3⟩ := UnboxProd.run_fun_params P2t h2t
  obtain ⟨fd3a, h3a, hp3a⟩ := ArityRaise.run_fun_params P3 h3
  obtain ⟨fd3i, h3i, hp3i⟩ := SmallInline.run_export_fun_params A P3a hf3a h3a
  obtain ⟨fd3f, h3f, hp3f⟩ := CtorFold.run_fun_params P3i h3i
  obtain ⟨fd3u, h3u, hp3u⟩ := UnboxReturn.run_fun_params A P3f h3f
  obtain ⟨fd4, h4, hp4⟩ := SpecInline.run_fun_params P3u h3u
  obtain ⟨fd4p, h4p, hp4p⟩ := ProjHoist.run_fun_params P4 h4
  obtain ⟨fd4c, h4c, hp4c⟩ := CtorFold.run_fun_params P4p h4p
  obtain ⟨fd4up, h4up, hp4up⟩ := UnboxProd.step_fun?_some P4c h4c
  obtain ⟨fd4c2, h4c2, hp4c2⟩ := CtorFold.run_fun_params P4up h4up
  have h4s : P4s.fun? f = some (Sink.sinkFun fd4c2) := by rw [Sink.run_fun?, h4c2]; rfl
  have hp4s : (Sink.sinkFun fd4c2).params.length = fd4c2.params.length := rfl
  obtain ⟨fd4u, h4u, hp4u⟩ := LoopUnroll.run_fun_params P4s h4s
  obtain ⟨fd4f, h4f, hp4f⟩ :
      ∃ fd', P4f.fun? f = some fd' ∧ fd'.params.length = fd4u.params.length := by
    show ∃ fd', (ArrLitFuse.run P4u).fun? f = some fd' ∧ _
    cases hlc : Fir.listCtors P4u.ctors P4u.known with
    | none =>
      refine ⟨fd4u, ?_, rfl⟩
      unfold ArrLitFuse.run; rw [hlc]; exact h4u
    | some p =>
      exact ⟨ArrLitFuse.fuseFun p.1 p.2 fd4u,
        by rw [ArrLitFuse.run_fun?_of_some hlc, h4u]; rfl, rfl⟩
  have h5 : P5.fun? f = some (NatDemand.transformFun fd4f) := by
    rw [NatDemand.run_fun?, h4f]; rfl
  have hp5 : (NatDemand.transformFun fd4f).params.length = fd4f.params.length := rfl
  have h5p : (PreLoopAlias.promoteJoinCaps P5).fun? f =
      some (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f
        (NatDemand.transformFun fd4f)) := by
    rw [PreLoopAlias.promoteJoinCaps_fun?, h5]; rfl
  have h5a : P5a.fun? f = some (PreLoopAlias.rewriteFun
      (PreLoopAlias.programMutMasks (PreLoopAlias.promoteJoinCaps P5)) f
      (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f
        (NatDemand.transformFun fd4f))) := by
    show (PreLoopAlias.wrapAliases (PreLoopAlias.promoteJoinCaps P5)).fun? f = _
    rw [PreLoopAlias.wrapAliases_fun?, h5p]; rfl
  have hp5a : (PreLoopAlias.rewriteFun
      (PreLoopAlias.programMutMasks (PreLoopAlias.promoteJoinCaps P5)) f
      (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f
        (NatDemand.transformFun fd4f))).params.length =
      (NatDemand.transformFun fd4f).params.length := rfl
  have h5w : P5w.fun? f = some (WordToNatFuse.fuseFun
      (PreLoopAlias.rewriteFun
        (PreLoopAlias.programMutMasks (PreLoopAlias.promoteJoinCaps P5)) f
        (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f
          (NatDemand.transformFun fd4f)))) := by
    rw [WordToNatFuse.run_fun?, h5a]; rfl
  have hp5w : (WordToNatFuse.fuseFun
      (PreLoopAlias.rewriteFun
        (PreLoopAlias.programMutMasks (PreLoopAlias.promoteJoinCaps P5)) f
        (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f
          (NatDemand.transformFun fd4f)))).params.length =
      (NatDemand.transformFun fd4f).params.length := rfl
  obtain ⟨fd5u, h5u, hp5u⟩ := UntailBorrow.run_fun_params P5w h5w
  obtain ⟨fd6, h6, hp6⟩ := AlphaRename.run_fun_params P5u h5u
  obtain ⟨fd7, h7, hp7⟩ := plainLowerFir_fun_params P6 h6
  exact ⟨fd7, h7, by omega⟩

/-- Call-level behavioural refinement of `FirOpt.run` for an exported function `f` called on
arguments whose constructors carry `P`'s canonical constructor info. -/
theorem run_export_call_refines {A : CopyGate.Gate} (P : Fir.Program) (f : Fir.FunId) (hf : f ∈ P.exports)
    (vs : List Fir.Val) (hvs : ∀ v ∈ vs, ProjHoist.ValCanonical P v) :
    CallRefines P (run A P) f vs := by
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P2t := TailAssoc.run P2
  let P3 := UnboxProd.run P2t
  let P3a := ArityRaise.run P3
  let P3i := SmallInline.run A P3a
  let P3f := CtorFold.run P3i
  let P3u := UnboxReturn.run A P3f
  let P4 := SpecInline.run P3u
  let P4p := ProjHoist.run P4
  let P4c := CtorFold.run P4p
  let P4up := UnboxProd.step P4c
  let P4c2 := CtorFold.run P4up
  let P4s := Sink.run P4c2
  let P4u := LoopUnroll.run P4s
  let P4f := ArrLitFuse.run P4u
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  let P5w := WordToNatFuse.run P5a
  let P5u := UntailBorrow.run P5w
  let P6 := AlphaRename.run P5u
  have hf1 : f ∈ P1.exports := by simpa [P1, Sink.run_exports] using hf
  have hf3a : f ∈ P3a.exports := by
    simpa [P3a, P3, P2t, P2, P1, ArityRaise.run_exports, UnboxProd.run_exports,
      TailAssoc.run_exports, CafHoist.run_exports, Sink.run_exports] using hf
  have hc4 : P4.ctors = P.ctors := by
    simp only [P4, P3u, P3f, P3i, P3a, P3, P2t, P2, P1, SpecInline.run_ctors, UnboxReturn.run_ctors,
      CtorFold.run_ctors, SmallInline.run_ctors, ArityRaise.run_ctors, UnboxProd.run_ctors,
      TailAssoc.run_ctors, CafHoist.run_ctors, Sink.run_ctors]
  have hvs4 : ∀ v ∈ vs, ProjHoist.ValCanonical P4 v := fun v hv => (hvs v hv).of_ctors hc4
  have r1 : CallRefines P P1 f vs := callRefines_of_sim (Sink.run_call_sim P f vs)
  have r2 : CallRefines P1 P2 f vs := callRefines_of_sim (CafHoist.run_export_call_sim P1 f hf1 vs)
  have r3 : CallRefines P2 P2t f vs := TailAssoc.run_call_refines P2 f vs
  have hf2t : f ∈ P2t.exports := by
    simpa [P2t, P2, P1, TailAssoc.run_exports, CafHoist.run_exports, Sink.run_exports] using hf
  have r4 : CallRefines P2t P3 f vs :=
    callRefines_of_sim (UnboxProd.run_export_call_sim P2t f hf2t vs)
  have r5 : CallRefines P3 P3a f vs := callRefines_of_sim (ArityRaise.run_call_sim P3 f vs)
  have r6 : CallRefines P3a P3i f vs :=
    callRefines_of_sim (SmallInline.run_export_call_sim A P3a hf3a vs)
  have r6f : CallRefines P3i P3f f vs := callRefines_of_sim (CtorFold.run_call_sim P3i f vs)
  have r7 : CallRefines P3f P3u f vs := callRefines_of_sim (UnboxReturn.run_call_sim A P3f f vs)
  have r8 : CallRefines P3u P4 f vs := callRefines_of_sim (SpecInline.run_call_sim P3u f vs)
  have r9 : CallRefines P4 P4p f vs := callRefines_of_sim (ProjHoist.run_call_sim P4 f vs hvs4)
  have r9c : CallRefines P4p P4c f vs := callRefines_of_sim (CtorFold.run_call_sim P4p f vs)
  have r9up : CallRefines P4c P4up f vs := callRefines_of_sim (UnboxProd.step_call_sim P4c f vs)
  have r9c2 : CallRefines P4up P4c2 f vs := callRefines_of_sim (CtorFold.run_call_sim P4up f vs)
  have r10 : CallRefines P4c2 P4s f vs := callRefines_of_sim (Sink.run_call_sim P4c2 f vs)
  have r11 : CallRefines P4s P4u f vs := callRefines_of_sim (LoopUnroll.run_call_sim P4s f vs)
  have r12 : CallRefines P4u P4f f vs := callRefines_of_sim (ArrLitFuse.run_call_sim P4u f vs)
  have r13 : CallRefines P4f P5 f vs := callRefines_of_sim (NatDemand.run_call_sim P4f f vs)
  have r14 : CallRefines P5 P5a f vs := callRefines_of_sim (PreLoopAlias.run_call_sim P5 f vs)
  have r14w : CallRefines P5a P5w f vs := callRefines_of_sim (WordToNatFuse.run_call_sim P5a f vs)
  have r14u : CallRefines P5w P5u f vs := callRefines_of_sim (UntailBorrow.run_call_sim P5w f vs)
  have r15 : CallRefines P5u P6 f vs := callRefines_of_sim (AlphaRename.run_call_sim P5u f vs)
  have r16 : CallRefines P6 (plainLowerFir P6) f vs := by
    have heq : (fun k => Fir.run (plainLowerFir P6) k f vs) = fun k => Fir.run P6 k f vs :=
      funext fun k => run_plainLowerFir P6 k f vs
    unfold CallRefines
    rw [heq]
    exact Sem.Behaviour.Refines.refl (fun _ => rfl)
  exact r1.trans' r2 |>.trans' r3 |>.trans' r4 |>.trans' r5 |>.trans' r6 |>.trans' r6f |>.trans' r7
    |>.trans' r8 |>.trans' r9 |>.trans' r9c |>.trans' r9up |>.trans' r9c2 |>.trans' r10 |>.trans' r11
    |>.trans' r12 |>.trans' r13 |>.trans' r14 |>.trans' r14w |>.trans' r14u |>.trans' r15 |>.trans' r16

/-- Clock map for `run_export_call_sim`, specific to the call `f vs` in `P`. -/
noncomputable def callClockMap (P : Fir.Program) (f : Fir.FunId) (vs : List Fir.Val) : Nat → Nat :=
  refClock (fun k => Fir.run P k f vs)

/-- Call-level clocked simulation of `FirOpt.run` for an exported function `f` called on
arguments whose constructors carry `P`'s canonical constructor info. -/
theorem run_export_call_sim {A : CopyGate.Gate} (P : Fir.Program) (f : Fir.FunId) (hf : f ∈ P.exports) (vs : List Fir.Val)
    (hvs : ∀ v ∈ vs, ProjHoist.ValCanonical P v) :
    Sim Eq (callClockMap P f vs) (fun k => Fir.run P k f vs) (fun k => Fir.run (run A P) k f vs) :=
  sim_of_behaviour_refines (Fir.run_mono P f vs) (Fir.run_mono (run A P) f vs)
    (run_export_call_refines (A := A) P f hf vs hvs)

end IxCC.Own.Plain.FirOpt
