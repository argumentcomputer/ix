import IxCC.Xv.Select.Driver
import IxCC.Xv.Select.Proof.Rules
import IxCC.Xv.Select.Proof.CarryChainAdx

/-!
# Correctness of target selection (`Xv.Select.Proof.Target`)

`Select.selectFor isa` is `select` when no target is named and `select`
followed by `retarget t` for a target `t` (`Select.Driver`). This module proves:

1. `retarget_base` / `retarget_v3`: the list-style rewrite is
   `demoteMulxProgram` on `.base` and `optAdxProgram ∘ upgradeBmi2Program` on
   `.v3`, the `Array.map` forms whose step preservation `Proof.Rules` and
   `Proof.CarryChainAdx` prove;
2. `retarget_sim`: the rewritten program simulates the selected one with the
   identity clock;
3. `selectFor_sim`, `selectFor_correct`, `selectFor_tsim` and the `runFor`
   forms: the statements `Select.sim`, `Select.correct`, `Select.tsim` and
   `Select.run_sim` make of `select` and `run`, for every target;
4. the interface facts the back end's proofs read: a retargeted function keeps
   its name, parameters, results and convention, and the program its entry.
-/

set_option autoImplicit false

namespace IxCC.Xv.Select.Proof

open IxCC.Lir (VReg Word)
open IxCC.Xv IxCC.Xv.Select

private theorem toArray_map_toList {α β : Type} (f : α → β) (a : Array α) :
    (a.toList.map f).toArray = a.map f := by
  apply Array.ext'; simp

private theorem retargetBlock_base : retargetBlock .base = demoteMulxBlock := by
  funext b; simp only [retargetBlock, demoteMulxBlock, toArray_map_toList, retargetInst]

private theorem retargetBlock_modern : retargetBlock .modern = upgradeBmi2Block := by
  funext b; simp only [retargetBlock, upgradeBmi2Block, toArray_map_toList, retargetInst]

private theorem retargetBlock_avx512 : retargetBlock .avx512 = upgradeBmi2Block := by
  funext b; simp only [retargetBlock, upgradeBmi2Block, toArray_map_toList, retargetInst]

private theorem adxFunc_eq : adxFunc = CarryChain.optAdxFunc := by
  funext f; simp only [adxFunc, CarryChain.optAdxFunc, toArray_map_toList]

theorem retargetFunc_base (f : Func VReg) :
    retargetFunc .base f = Schedule.optFunc (demoteMulxFunc f) := by
  simp only [retargetFunc, demoteMulxFunc, retargetBlock_base, toArray_map_toList]

theorem retargetFunc_modern (f : Func VReg) :
    retargetFunc .modern f = Schedule.optFunc (CarryChain.optAdxFunc (upgradeBmi2Func f)) := by
  simp only [retargetFunc, upgradeBmi2Func, retargetBlock_modern, adxFunc_eq, toArray_map_toList]

theorem retargetFunc_avx512 (f : Func VReg) :
    retargetFunc .avx512 f = Schedule.optFunc (CarryChain.optAdxFunc (upgradeBmi2Func f)) := by
  simp only [retargetFunc, upgradeBmi2Func, retargetBlock_avx512, adxFunc_eq, toArray_map_toList]

theorem retarget_base (p : VProgram) :
    retarget .base p = Schedule.optProgram (demoteMulxProgram p) := by
  have h : retargetFunc .base = Schedule.optFunc ∘ demoteMulxFunc :=
    funext retargetFunc_base
  simp only [retarget, Schedule.optProgram, demoteMulxProgram, h, toArray_map_toList,
    Array.map_map]

theorem retarget_modern (p : VProgram) :
    retarget .modern p = Schedule.optProgram (CarryChain.optAdxProgram (upgradeBmi2Program p)) := by
  have h : retargetFunc .modern = Schedule.optFunc ∘ (CarryChain.optAdxFunc ∘ upgradeBmi2Func) :=
    funext retargetFunc_modern
  simp only [retarget, Schedule.optProgram, CarryChain.optAdxProgram, upgradeBmi2Program, h,
    toArray_map_toList, Array.map_map]

theorem retarget_avx512 (p : VProgram) :
    retarget .avx512 p = Schedule.optProgram (CarryChain.optAdxProgram (upgradeBmi2Program p)) := by
  have h : retargetFunc .avx512 = Schedule.optFunc ∘ (CarryChain.optAdxFunc ∘ upgradeBmi2Func) :=
    funext retargetFunc_avx512
  simp only [retarget, Schedule.optProgram, CarryChain.optAdxProgram, upgradeBmi2Program, h,
    toArray_map_toList, Array.map_map]

/-- A retargeted program simulates the selected one with the identity clock. -/
theorem retarget_sim (t : IsaTarget) (p : VProgram) (args : List Word) (mem : X86.Memory)
    (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx) (fun k => Xv.eval (retarget t p) k args mem ctx) := by
  cases t with
  | base =>
      rw [retarget_base]
      exact (Sem.Sim.comp (Xv.eval_mono (Schedule.optProgram (demoteMulxProgram p)) args mem ctx)
        (demoteMulxProgram_sim p args mem ctx)
        (Schedule.optProgram_sim (demoteMulxProgram p) args mem ctx)).mono
        fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
  | modern =>
      rw [retarget_modern]
      let q1 := CarryChain.optAdxProgram (upgradeBmi2Program p)
      have h12 : Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx) (fun k => Xv.eval q1 k args mem ctx) :=
        (Sem.Sim.comp (Xv.eval_mono q1 args mem ctx)
          (upgradeBmi2Program_sim p args mem ctx)
          (CarryChainAdx.optAdxProgram_sim (upgradeBmi2Program p) args mem ctx)).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      exact (Sem.Sim.comp (Xv.eval_mono (Schedule.optProgram q1) args mem ctx)
        h12 (Schedule.optProgram_sim q1 args mem ctx)).mono
        fun _ _ ⟨_, ha, hb⟩ => ha.trans hb
  | avx512 =>
      rw [retarget_avx512]
      let q1 := CarryChain.optAdxProgram (upgradeBmi2Program p)
      have h12 : Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx) (fun k => Xv.eval q1 k args mem ctx) :=
        (Sem.Sim.comp (Xv.eval_mono q1 args mem ctx)
          (upgradeBmi2Program_sim p args mem ctx)
          (CarryChainAdx.optAdxProgram_sim (upgradeBmi2Program p) args mem ctx)).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      exact (Sem.Sim.comp (Xv.eval_mono (Schedule.optProgram q1) args mem ctx)
        h12 (Schedule.optProgram_sim q1 args mem ctx)).mono
        fun _ _ ⟨_, ha, hb⟩ => ha.trans hb

/-- The rewrite of an optional target: none for `none`. -/
def retargetOpt : Option IsaTarget → VProgram → VProgram
  | none, q => q
  | some t, q => retarget t q

theorem retargetOpt_sim (isa : Option IsaTarget) (p : VProgram) (args : List Word)
    (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx)
      (fun k => Xv.eval (retargetOpt isa p) k args mem ctx) := by
  cases isa with
  | none => exact Sem.Sim.refl (fun _ => rfl) _
  | some t => exact retarget_sim t p args mem ctx

/-- The post-selection pipeline of an optional target applied to a raw selected program. -/
def postSelectOpt : Option IsaTarget → VProgram → VProgram
  | none, q => Vec16.optProgram q
  | some t, q => Select.Schedule.optProgram (retarget t (Vec16.optProgramPreSchedWith t q))

theorem postSelectOpt_sim (isa : Option IsaTarget) (p : VProgram) (args : List Word)
    (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx)
      (fun k => Xv.eval (postSelectOpt isa p) k args mem ctx) := by
  cases isa with
  | none => exact Vec16.optProgram_sim p args mem ctx
  | some t =>
      let q1 := Vec16.optProgramPreSchedWith t p
      let q2 := retarget t q1
      have h12 : Sem.Sim Eq id (fun k => Xv.eval p k args mem ctx)
          (fun k => Xv.eval q2 k args mem ctx) :=
        (Sem.Sim.comp (Xv.eval_mono q2 args mem ctx)
          (Vec16.optProgramPreSchedWith_sim t p args mem ctx)
          (retarget_sim t q1 args mem ctx)).mono
          fun _ _ ⟨_, h1, h2⟩ => h1.trans h2
      exact (Sem.Sim.comp (Xv.eval_mono (Select.Schedule.optProgram q2) args mem ctx)
        h12 (Schedule.optProgram_sim q2 args mem ctx)).mono
        fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem selectFor_spec {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    (h : selectFor isa p = .ok q) : ∃ q₀, ProgSel p q₀ ∧ q = postSelectOpt isa q₀ := by
  cases isa with
  | none =>
      obtain ⟨q₀, rfl, hps⟩ := select_spec h
      exact ⟨q₀, hps, rfl⟩
  | some t =>
      simp only [selectFor] at h
      cases hr : (selectFuncs false p.funcs.toList.zipIdx).run ∅ with
      | error e => rw [hr] at h; cases h
      | ok r =>
          obtain ⟨fs, _⟩ := r
          rw [hr] at h
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
          subst h
          exact ⟨{ funcs := fs.toArray, main := p.main }, progSel_of_funcs hr, rfl⟩

theorem runFor_spec {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    {fired : Std.TreeMap String Nat compare} (h : runFor isa p = .ok (q, fired)) :
    ∃ q₀, ProgSel p q₀ ∧ q = postSelectOpt isa q₀ := by
  cases isa with
  | none =>
      obtain ⟨q₀, rfl, hps⟩ := run_spec h
      exact ⟨q₀, hps, rfl⟩
  | some t =>
      simp only [runFor] at h
      cases hr : (selectFuncs true p.funcs.toList.zipIdx).run {} with
      | error e => rw [hr] at h; cases h
      | ok r =>
          obtain ⟨fs, fired'⟩ := r
          rw [hr] at h
          simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨{ funcs := fs.toArray, main := p.main }, progSel_of_funcs hr, rfl⟩

/-! ## Interface facts -/

theorem retargetFunc_name (t : IsaTarget) (f : Func VReg) : (retargetFunc t f).name = f.name := by
  cases t
  · rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl

theorem retargetFunc_params (t : IsaTarget) (f : Func VReg) :
    (retargetFunc t f).params = f.params := by
  cases t
  · rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl

theorem retargetFunc_results (t : IsaTarget) (f : Func VReg) :
    (retargetFunc t f).results = f.results := by
  cases t
  · rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl

theorem retargetFunc_conv (t : IsaTarget) (f : Func VReg) : (retargetFunc t f).conv = f.conv := by
  cases t
  · rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl
  · simp only [retargetFunc, Schedule.optFunc, adxFunc]; split <;> rfl

theorem retarget_main (t : IsaTarget) (q : VProgram) : (retarget t q).main = q.main := rfl

theorem retarget_withMain (t : IsaTarget) (q : VProgram) (g : Lir.FunId) :
    retarget t { q with main := g } = { retarget t q with main := g } := rfl

theorem retarget_getElem? (t : IsaTarget) (q : VProgram) (g : Nat) :
    (retarget t q).funcs[g]? = (q.funcs[g]?).map (retargetFunc t) := by
  simp [retarget]

theorem retargetOpt_main (isa : Option IsaTarget) (q : VProgram) :
    (retargetOpt isa q).main = q.main := by
  cases isa <;> rfl

theorem retargetOpt_withMain (isa : Option IsaTarget) (q : VProgram) (g : Lir.FunId) :
    retargetOpt isa { q with main := g } = { retargetOpt isa q with main := g } := by
  cases isa <;> rfl

/-- A function of a retargeted program is a function of the selected one with
the same name, parameters, results and convention. -/
theorem retargetOpt_func {isa : Option IsaTarget} {q : VProgram} {g : Nat} {vf : Func VReg}
    (h : (retargetOpt isa q).funcs[g]? = some vf) :
    ∃ vf₀, q.funcs[g]? = some vf₀ ∧ vf.name = vf₀.name ∧ vf.params = vf₀.params ∧
      vf.results = vf₀.results ∧ vf.conv = vf₀.conv := by
  cases isa with
  | none => exact ⟨vf, h, rfl, rfl, rfl, rfl⟩
  | some t =>
      simp only [retargetOpt, retarget_getElem?, Option.map_eq_some_iff] at h
      obtain ⟨vf₀, h0, rfl⟩ := h
      exact ⟨vf₀, h0, retargetFunc_name t vf₀, retargetFunc_params t vf₀,
        retargetFunc_results t vf₀, retargetFunc_conv t vf₀⟩

theorem retargetOpt_getElem?_isSome {isa : Option IsaTarget} {q : VProgram} {g : Nat} :
    ((retargetOpt isa q).funcs[g]?).isSome = (q.funcs[g]?).isSome := by
  cases isa with
  | none => rfl
  | some t => simp [retargetOpt, retarget_getElem?]

end IxCC.Xv.Select.Proof

namespace IxCC.Xv.Select

open IxCC.Lir (Word)

/-- **`Select.selectFor` simulates its Lir program** for every target, with the
identity clock and equal values (`Select.sim` for `none`). -/
theorem selectFor_sim {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    (h : selectFor isa p = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Lir.eval p k args mem ctx) (fun k => Xv.eval q k args mem ctx) := by
  obtain ⟨q₀, hps, rfl⟩ := Proof.selectFor_spec h
  exact (Sem.Sim.comp (Xv.eval_mono (Proof.postSelectOpt isa q₀) args mem ctx)
    (Proof.prog_sim hps args mem ctx)
    (Proof.postSelectOpt_sim isa q₀ args mem ctx)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

/-- **`Select.selectFor` refines its Lir program** for every target. -/
theorem selectFor_correct {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    (h : selectFor isa p = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.Behaviour.Refines Eq (Sem.behaviour fun k => Lir.eval p k args mem ctx)
      (Sem.behaviour fun k => Xv.eval q k args mem ctx) :=
  (selectFor_sim h args mem ctx).refines (Lir.eval_mono p args mem ctx) (Xv.eval_mono q args mem ctx)

/-- The traced form of `selectFor_sim`. -/
theorem selectFor_tsim {Env E : Type} {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    (h : selectFor isa p = .ok q) (args : List Word) (mem : X86.Memory) (ctx : Word) :
    Sem.TSim (Env := Env) (E := E) Eq id (fun _ k => Sem.Traced.lift (Lir.eval p k args mem ctx))
      (fun _ k => Sem.Traced.lift (Xv.eval q k args mem ctx)) :=
  Sem.TSim.ofPure (selectFor_sim h args mem ctx)

theorem runFor_sim {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    {fired : Std.TreeMap String Nat compare} (h : runFor isa p = .ok (q, fired)) (args : List Word)
    (mem : X86.Memory) (ctx : Word) :
    Sem.Sim Eq id (fun k => Lir.eval p k args mem ctx) (fun k => Xv.eval q k args mem ctx) := by
  obtain ⟨q₀, hps, rfl⟩ := Proof.runFor_spec h
  exact (Sem.Sim.comp (Xv.eval_mono (Proof.postSelectOpt isa q₀) args mem ctx)
    (Proof.prog_sim hps args mem ctx)
    (Proof.postSelectOpt_sim isa q₀ args mem ctx)).mono fun _ _ ⟨_, h1, h2⟩ => h1.trans h2

theorem runFor_correct {isa : Option IsaTarget} {p : Lir.Program} {q : VProgram}
    {fired : Std.TreeMap String Nat compare} (h : runFor isa p = .ok (q, fired)) (args : List Word)
    (mem : X86.Memory) (ctx : Word) :
    Sem.Behaviour.Refines Eq (Sem.behaviour fun k => Lir.eval p k args mem ctx)
      (Sem.behaviour fun k => Xv.eval q k args mem ctx) :=
  (runFor_sim h args mem ctx).refines (Lir.eval_mono p args mem ctx) (Xv.eval_mono q args mem ctx)

theorem selectFor_none (p : Lir.Program) : selectFor none p = select p := rfl

theorem runFor_none (p : Lir.Program) : runFor none p = run p := rfl

end IxCC.Xv.Select
