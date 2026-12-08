import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.TailAssoc
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.ArityRaise
import IxCC.Own.Plain.Proof.SmallInline
import IxCC.Own.Plain.Proof.UnboxReturn
import IxCC.Own.Plain.Proof.SpecInline
import IxCC.Own.Plain.Proof.ProjHoist
import IxCC.Own.Plain.Proof.LoopUnroll
import IxCC.Own.Plain.Proof.ArrLitFuse
import IxCC.Own.Plain.Proof.NatDemand
import IxCC.Own.Plain.Proof.PreLoopAlias
import IxCC.Own.Plain.Proof.AlphaRename
import IxCC.Own.Plain.Proof.Admission

/-! # Combined soundness proof for `IxCC.Own.Plain.FirOpt` -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir
open IxCC.Sem (Sim Lang)

theorem runRaw_size_le (P : Fir.Program) : P.size ≤ (runRaw P).size := by
  unfold runRaw
  rw [AlphaRename.run_size, PreLoopAlias.run_size, NatDemand.run_size, ArrLitFuse.run_size,
    LoopUnroll.run_size, Sink.run_size, ProjHoist.run_size, SpecInline.run_size,
    UnboxReturn.run_size, SmallInline.run_size]
  let P2 := CafHoist.run (Sink.run P)
  have h0 : P.size = P2.size := by simp [P2, CafHoist.run_size, Sink.run_size]
  rw [h0]
  exact Nat.le_trans (TailAssoc.run_size_le P2)
    (Nat.le_trans (UnboxProd.run_size_le (TailAssoc.run P2))
      (ArityRaise.run_size_le (UnboxProd.run (TailAssoc.run P2))))

theorem run_size_le (P : Fir.Program) : P.size ≤ (run P).size := by
  rw [run, plainLowerFir_size]
  exact runRaw_size_le P

theorem runRaw_exports (P : Fir.Program) : (runRaw P).exports = P.exports := by
  simp only [runRaw, AlphaRename.run_exports, PreLoopAlias.run_exports, NatDemand.run_exports,
    ArrLitFuse.run_exports, LoopUnroll.run_exports, Sink.run_exports, ProjHoist.run_exports,
    SpecInline.run_exports, UnboxReturn.run_exports, SmallInline.run_exports,
    ArityRaise.run_exports, UnboxProd.run_exports, TailAssoc.run_exports, CafHoist.run_exports]

theorem run_exports (P : Fir.Program) : (run P).exports = P.exports := by
  rw [run, plainLowerFir_exports]
  exact runRaw_exports P

theorem runRaw_ctors (P : Fir.Program) : (runRaw P).ctors = P.ctors := by
  simp only [runRaw, AlphaRename.run_ctors, PreLoopAlias.run_ctors, NatDemand.run_ctors,
    ArrLitFuse.run_ctors, LoopUnroll.run_ctors, Sink.run_ctors, ProjHoist.run_ctors,
    SpecInline.run_ctors, UnboxReturn.run_ctors, SmallInline.run_ctors,
    ArityRaise.run_ctors, UnboxProd.run_ctors, TailAssoc.run_ctors, CafHoist.run_ctors]

theorem run_ctors (P : Fir.Program) : (run P).ctors = P.ctors := by
  rw [run, plainLowerFir_ctors]
  exact runRaw_ctors P

theorem runRaw_known (P : Fir.Program) : (runRaw P).known = P.known := by
  simp only [runRaw, AlphaRename.run_known, PreLoopAlias.run_known, NatDemand.run_known,
    ArrLitFuse.run_known, LoopUnroll.run_known, Sink.run_known, ProjHoist.run_known,
    SpecInline.run_known, UnboxReturn.run_known, SmallInline.run_known,
    ArityRaise.run_known, UnboxProd.run_known, TailAssoc.run_known, CafHoist.run_known]

theorem run_known (P : Fir.Program) : (run P).known = P.known := by
  rw [run, plainLowerFir_known]
  exact runRaw_known P

/-- Combined clock map for `FirOpt.run`. -/
noncomputable def clockMap (P : Fir.Program) (i : Nat × List Nat) (k : Nat) : Nat :=
  let P2 := CafHoist.run (Sink.run P)
  let P3u := UnboxReturn.run (SmallInline.run (ArityRaise.run (UnboxProd.run (TailAssoc.run P2))))
  TailAssoc.clockMap P2 i
    (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u (LoopUnroll.clockMap k)))) + 1

theorem runRaw_sim (P : Fir.Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P i) (firRun P i) (firRun (runRaw P) i) := by
  unfold runRaw clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P2t := TailAssoc.run P2
  let P3 := UnboxProd.run P2t
  let P3a := ArityRaise.run P3
  let P3i := SmallInline.run P3a
  let P3u := UnboxReturn.run P3i
  let P4 := SpecInline.run P3u
  let P4p := ProjHoist.run P4
  let P4s := Sink.run P4p
  let P4u := LoopUnroll.run P4s
  let P4f := ArrLitFuse.run P4u
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  let P6 := AlphaRename.run P5a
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
    (Sim.comp (Lang.mono P3i i) s13a (SmallInline.run_sim P3a i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13u : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap k)) + 1)
      (firRun P i) (firRun P3u i) :=
    (Sim.comp (Lang.mono P3u i) s13i (UnboxReturn.run_sim P3i i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13u (SpecInline.run_sim P3u i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14p : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4p i) :=
    (Sim.comp (Lang.mono P4p i) s14 (ProjHoist.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14s : Sim Eq (fun k => TailAssoc.clockMap P2 i (SmallInline.clockMap (UnboxReturn.clockMap (SpecInline.clockMap P3u k))) + 1)
      (firRun P i) (firRun P4s i) :=
    (Sim.comp (Lang.mono P4s i) s14p (Sink.run_sim P4p i)).mono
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
  exact (Sim.comp (Lang.mono P6 i) s15a (AlphaRename.run_sim P5a i)).mono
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

theorem run_sim (P : Fir.Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P i) (firRun P i) (firRun (run P) i) := by
  have hraw := runRaw_sim P i
  exact (Sim.comp (Lang.mono (run P) i) hraw (plainLowerFir_sim (runRaw P) i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Fir.Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Fir.Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P i, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.FirOpt
