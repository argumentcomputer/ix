import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.SmallInline
import IxCC.Own.Plain.Proof.SpecInline
import IxCC.Own.Plain.Proof.ProjHoist
import IxCC.Own.Plain.Proof.LoopUnroll
import IxCC.Own.Plain.Proof.ArrLitFuse
import IxCC.Own.Plain.Proof.NatDemand
import IxCC.Own.Plain.Proof.PreLoopAlias
import IxCC.Own.Plain.Proof.AlphaRename

/-! # Combined soundness proof for `IxCC.Own.Plain.FirOpt` -/

set_option autoImplicit false

namespace IxCC.Own.Plain.FirOpt

open IxCC.Fir
open IxCC.Sem (Sim Lang)

theorem run_size_le (P : Program) : P.size ≤ (run P).size := by
  unfold run
  rw [AlphaRename.run_size, PreLoopAlias.run_size, NatDemand.run_size, ArrLitFuse.run_size,
    LoopUnroll.run_size, Sink.run_size, ProjHoist.run_size, SpecInline.run_size,
    SmallInline.run_size, SpecInline.run_size]
  have h1 := UnboxProd.run_size_le (CafHoist.run (Sink.run P))
  rw [CafHoist.run_size, Sink.run_size] at h1
  exact h1

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  simp only [run, AlphaRename.run_exports, PreLoopAlias.run_exports, NatDemand.run_exports,
    ArrLitFuse.run_exports, LoopUnroll.run_exports, Sink.run_exports, ProjHoist.run_exports,
    SpecInline.run_exports, SmallInline.run_exports, UnboxProd.run_exports, CafHoist.run_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  simp only [run, AlphaRename.run_ctors, PreLoopAlias.run_ctors, NatDemand.run_ctors,
    ArrLitFuse.run_ctors, LoopUnroll.run_ctors, Sink.run_ctors, ProjHoist.run_ctors,
    SpecInline.run_ctors, SmallInline.run_ctors, UnboxProd.run_ctors, CafHoist.run_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  simp only [run, AlphaRename.run_known, PreLoopAlias.run_known, NatDemand.run_known,
    ArrLitFuse.run_known, LoopUnroll.run_known, Sink.run_known, ProjHoist.run_known,
    SpecInline.run_known, SmallInline.run_known, UnboxProd.run_known, CafHoist.run_known]

/-- Combined clock map for `FirOpt.run`. -/
def clockMap (P : Program) (k : Nat) : Nat :=
  let P3 := UnboxProd.run (CafHoist.run (Sink.run P))
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i (LoopUnroll.clockMap k))) + 1

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  unfold run clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  let P4 := SpecInline.run P3i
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
  have s13 : Sim Eq (fun k => k + 1) (firRun P i) (firRun P3 i) :=
    (Sim.comp (Lang.mono P3 i) s12 (UnboxProd.run_sim P2 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13s : Sim Eq (fun k => SpecInline.clockMap P3 k + 1) (firRun P i) (firRun P3s i) :=
    (Sim.comp (Lang.mono P3s i) s13 (SpecInline.run_sim P3 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13i : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap k) + 1) (firRun P i) (firRun P3i i) :=
    (Sim.comp (Lang.mono P3i i) s13s (SmallInline.run_sim P3s i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P4 i) :=
    (Sim.comp (Lang.mono P4 i) s13i (SpecInline.run_sim P3i i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14p : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P4p i) :=
    (Sim.comp (Lang.mono P4p i) s14 (ProjHoist.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14s : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P4s i) :=
    (Sim.comp (Lang.mono P4s i) s14p (Sink.run_sim P4p i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14u : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i (LoopUnroll.clockMap k))) + 1)
      (firRun P i) (firRun P4u i) :=
    (Sim.comp (Lang.mono P4u i) s14s (LoopUnroll.run_sim P4s i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14f : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i (LoopUnroll.clockMap k))) + 1)
      (firRun P i) (firRun P4f i) :=
    (Sim.comp (Lang.mono P4f i) s14u (ArrLitFuse.run_sim P4u i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15 : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i (LoopUnroll.clockMap k))) + 1)
      (firRun P i) (firRun P5 i) :=
    (Sim.comp (Lang.mono P5 i) s14f (NatDemand.run_sim P4f i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15a : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i (LoopUnroll.clockMap k))) + 1)
      (firRun P i) (firRun P5a i) :=
    (Sim.comp (Lang.mono P5a i) s15 (PreLoopAlias.run_sim P5 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  exact (Sim.comp (Lang.mono P6 i) s15a (AlphaRename.run_sim P5a i)).mono
    fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_retained (P : Program) (i : Nat × List Nat) :
    Sem.Behaviour.Refines Eq (Lang.behaviour P i) (Lang.behaviour (run P) i) :=
  (run_sim P i).refines (Lang.mono P i) (Lang.mono (run P) i)

theorem run_refines (P : Program) : Sem.Refines P (run P) :=
  Sem.Refines.of_sim (R := Lang.ObsEq) (fun _ _ h => h) fun i =>
    ⟨clockMap P, (run_sim P i).mono fun _ _ h => by rw [h]; rfl⟩

end IxCC.Own.Plain.FirOpt
