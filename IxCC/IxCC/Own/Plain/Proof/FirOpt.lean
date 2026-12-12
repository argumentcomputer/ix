import IxCC.Own.Plain.FirOpt
import IxCC.Own.Plain.Proof.Sink
import IxCC.Own.Plain.Proof.CafHoist
import IxCC.Own.Plain.Proof.UnboxProd
import IxCC.Own.Plain.Proof.SmallInline
import IxCC.Own.Plain.Proof.SpecInline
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
    Sink.run_size, SpecInline.run_size, SmallInline.run_size, SpecInline.run_size]
  have h1 := UnboxProd.run_size_le (CafHoist.run (Sink.run P))
  rw [CafHoist.run_size, Sink.run_size] at h1
  exact h1

theorem run_exports (P : Program) : (run P).exports = P.exports := by
  simp only [run, AlphaRename.run_exports, PreLoopAlias.run_exports, NatDemand.run_exports,
    ArrLitFuse.run_exports, Sink.run_exports, SpecInline.run_exports, SmallInline.run_exports,
    UnboxProd.run_exports, CafHoist.run_exports]

theorem run_ctors (P : Program) : (run P).ctors = P.ctors := by
  simp only [run, AlphaRename.run_ctors, PreLoopAlias.run_ctors, NatDemand.run_ctors,
    ArrLitFuse.run_ctors, Sink.run_ctors, SpecInline.run_ctors, SmallInline.run_ctors,
    UnboxProd.run_ctors, CafHoist.run_ctors]

theorem run_known (P : Program) : (run P).known = P.known := by
  simp only [run, AlphaRename.run_known, PreLoopAlias.run_known, NatDemand.run_known,
    ArrLitFuse.run_known, Sink.run_known, SpecInline.run_known, SmallInline.run_known,
    UnboxProd.run_known, CafHoist.run_known]

/-- Combined clock map for `FirOpt.run`. -/
def clockMap (P : Program) (k : Nat) : Nat :=
  let P3 := UnboxProd.run (CafHoist.run (Sink.run P))
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1

theorem run_export_fun_params (P : Program) {f : FunId} {fd : Fun}
    (hf : f ∈ P.exports) (hfd : P.fun? f = some fd) :
    ∃ fd', (run P).fun? f = some fd' ∧ fd'.params.length = fd.params.length := by
  unfold run
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  let P4 := SpecInline.run P3i
  let P4s := Sink.run P4
  let P4f := ArrLitFuse.run P4s
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  have hf1 : f ∈ P1.exports := by simpa [P1, Sink.run_exports] using hf
  have hf2 : f ∈ P2.exports := by simpa [P2, CafHoist.run_exports] using hf1
  have hf3 : f ∈ P3.exports := by simpa [P3, UnboxProd.run_exports] using hf2
  have hf3s : f ∈ P3s.exports := by simpa [P3s, SpecInline.run_exports] using hf3
  have h1 : P1.fun? f = some (Sink.sinkFun fd) := by rw [Sink.run_fun?, hfd]; rfl
  obtain ⟨fd2, h2, hp2⟩ := CafHoist.run_export_fun_params P1 hf1 h1
  obtain ⟨fd3, h3, hp3⟩ := UnboxProd.run_fun_params P2 h2
  have h3s : P3s.fun? f = some (SpecInline.simpFun P3 fd3) := by rw [SpecInline.run_fun?, h3]; rfl
  obtain ⟨fd3i, h3i, hp3i⟩ := SmallInline.run_export_fun_params P3s hf3s h3s
  have h4 : P4.fun? f = some (SpecInline.simpFun P3i fd3i) := by rw [SpecInline.run_fun?, h3i]; rfl
  have h4s : P4s.fun? f = some (Sink.sinkFun (SpecInline.simpFun P3i fd3i)) := by
    rw [Sink.run_fun?, h4]; rfl
  obtain ⟨fd4f, h4f, hp4f⟩ : ∃ fd', P4f.fun? f = some fd' ∧ fd'.params.length = fd3i.params.length := by
    show ∃ fd', (ArrLitFuse.run P4s).fun? f = some fd' ∧ _
    cases hlc : Fir.listCtors P4s.ctors P4s.known with
    | none =>
      refine ⟨Sink.sinkFun (SpecInline.simpFun P3i fd3i), ?_, rfl⟩
      unfold ArrLitFuse.run; rw [hlc]; exact h4s
    | some p =>
      exact ⟨ArrLitFuse.fuseFun p.1 p.2 (Sink.sinkFun (SpecInline.simpFun P3i fd3i)),
        by rw [ArrLitFuse.run_fun?_of_some hlc, h4s]; rfl, rfl⟩
  have h5 : P5.fun? f = some (NatDemand.transformFun fd4f) := by rw [NatDemand.run_fun?, h4f]; rfl
  have h5p : (PreLoopAlias.promoteJoinCaps P5).fun? f =
      some (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f (NatDemand.transformFun fd4f)) := by
    rw [PreLoopAlias.promoteJoinCaps_fun?, h5]; rfl
  have h5a : P5a.fun? f = some (PreLoopAlias.rewriteFun
      (PreLoopAlias.programMutMasks (PreLoopAlias.promoteJoinCaps P5)) f
      (PreLoopAlias.promoteFun (PreLoopAlias.programAllMutMasks P5) f (NatDemand.transformFun fd4f))) := by
    show (PreLoopAlias.wrapAliases (PreLoopAlias.promoteJoinCaps P5)).fun? f = _
    rw [PreLoopAlias.wrapAliases_fun?, h5p]; rfl
  obtain ⟨fd6, h6, hp6⟩ := AlphaRename.run_fun_params P5a h5a
  refine ⟨fd6, h6, ?_⟩
  rw [hp6]
  change (NatDemand.transformFun fd4f).params.length = _
  change fd4f.params.length = _
  rw [hp4f, hp3i]
  change fd3.params.length = _
  rw [hp3, hp2]
  rfl

theorem run_export_call_sim (P : Program) (f : FunId) (hf : f ∈ P.exports) (vs : List Val) :
    Sim Eq (clockMap P) (fun k => Fir.run P k f vs) (fun k => Fir.run (run P) k f vs) := by
  unfold run clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  let P4 := SpecInline.run P3i
  let P4s := Sink.run P4
  let P4f := ArrLitFuse.run P4s
  let P5 := NatDemand.run P4f
  let P5a := PreLoopAlias.run P5
  let P6 := AlphaRename.run P5a
  have hf1 : f ∈ P1.exports := by simpa [P1, Sink.run_exports] using hf
  have hf2 : f ∈ P2.exports := by simpa [P2, CafHoist.run_exports] using hf1
  have hf3 : f ∈ P3.exports := by simpa [P3, UnboxProd.run_exports] using hf2
  have hf3s : f ∈ P3s.exports := by simpa [P3s, SpecInline.run_exports] using hf3
  have s12 : Sim Eq (fun k => k + 1) (fun k => Fir.run P k f vs) (fun k => Fir.run P2 k f vs) :=
    (Sim.comp (Fir.run_mono P2 f vs) (Sink.run_call_sim P f vs)
      (CafHoist.run_export_call_sim P1 f hf1 vs)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13 : Sim Eq (fun k => k + 1) (fun k => Fir.run P k f vs) (fun k => Fir.run P3 k f vs) :=
    (Sim.comp (Fir.run_mono P3 f vs) s12 (UnboxProd.run_call_sim P2 f vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13s : Sim Eq (fun k => SpecInline.clockMap P3 k + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P3s k f vs) :=
    (Sim.comp (Fir.run_mono P3s f vs) s13
      (by simpa [Fir.run_eq] using SpecInline.run_call_sim P3 f vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s13i : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap k) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P3i k f vs) :=
    (Sim.comp (Fir.run_mono P3i f vs) s13s (SmallInline.run_export_call_sim P3s hf3s vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14 : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P4 k f vs) :=
    (Sim.comp (Fir.run_mono P4 f vs) s13i
      (by simpa [Fir.run_eq] using SpecInline.run_call_sim P3i f vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14s : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P4s k f vs) :=
    (Sim.comp (Fir.run_mono P4s f vs) s14 (Sink.run_call_sim P4 f vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14f : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P4f k f vs) :=
    (Sim.comp (Fir.run_mono P4f f vs) s14s (ArrLitFuse.run_call_sim P4s f vs)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have h15 : Sim Eq id (fun k => Fir.run P4f k f vs) (fun k => Fir.run P5 k f vs) := by
    simpa only [Fir.run_eq] using NatDemand.run_call_sim P4f f vs
  have s15 : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P5 k f vs) :=
    (Sim.comp (Fir.run_mono P5 f vs) s14f h15).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have h15a : Sim Eq id (fun k => Fir.run P5 k f vs) (fun k => Fir.run P5a k f vs) := by
    simpa only [Fir.run_eq] using PreLoopAlias.run_call_sim P5 f vs
  have s15a : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (fun k => Fir.run P k f vs) (fun k => Fir.run P5a k f vs) :=
    (Sim.comp (Fir.run_mono P5a f vs) s15 h15a).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have h16 : Sim Eq id (fun k => Fir.run P5a k f vs) (fun k => Fir.run P6 k f vs) := by
    simpa only [Fir.run_eq] using AlphaRename.run_call_sim P5a f vs
  exact (Sim.comp (Fir.run_mono P6 f vs) s15a h16).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem run_sim (P : Program) (i : Nat × List Nat) :
    Sim Eq (clockMap P) (firRun P i) (firRun (run P) i) := by
  unfold run clockMap
  let P1 := Sink.run P
  let P2 := CafHoist.run P1
  let P3 := UnboxProd.run P2
  let P3s := SpecInline.run P3
  let P3i := SmallInline.run P3s
  let P4 := SpecInline.run P3i
  let P4s := Sink.run P4
  let P4f := ArrLitFuse.run P4s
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
  have s14s : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P4s i) :=
    (Sim.comp (Lang.mono P4s i) s14 (Sink.run_sim P4 i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s14f : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P4f i) :=
    (Sim.comp (Lang.mono P4f i) s14s (ArrLitFuse.run_sim P4s i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15 : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
      (firRun P i) (firRun P5 i) :=
    (Sim.comp (Lang.mono P5 i) s14f (NatDemand.run_sim P4f i)).mono
      fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  have s15a : Sim Eq (fun k => SpecInline.clockMap P3 (SmallInline.clockMap (SpecInline.clockMap P3i k)) + 1)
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
