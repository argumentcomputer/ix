import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.SplitFastpath
import IxCCAiur.TypedBackward

/-!
# End-to-end backward soundness of the certified Fir-to-Fir pass chain

The typed driver runs four certified Fir-to-Fir rewrites before typed lowering:

1. `FuelErase.runFuelErase`          (certified by `FuelErase.eraseProgram?`),
2. `DeadFieldErase.runDeadFieldErase` (certified by `DeadFieldErase.eraseProgram?`),
3. `PolyFunSpecialize.runPolyFunSpecialize` (certified by `checkCloneProgram`),
4. `SplitFastpath.runSplitFastpath`  (certified by `checkSplitProgram`).

Every runner is fail-closed: it returns either its input unchanged or a program that its
checker accepted. `FirChain` records exactly this disjunction for each stage, and
`evalCall_firChain` composes the four per-pass backward simulation theorems into one:
a successful evaluation of the final program at clock `k ≤ minFuel` is a successful
evaluation of the original program at the same clock, with the result related by
`DeadFieldErase.ValRel` (equality on literal and nullary-constructor results).

The run lemmas `runFuelErase_step`, `runDeadFieldErase_step` and `runSplitFastpath_step`
discharge the corresponding `FirChain` fields from the actual runners. The polyvariant
specializer's postcondition is taken as the decidable hypothesis
`P3 = P2 ∨ checkCloneProgram P2 P3 origOf = true`; `runPolyFunSpecializeChecked` is an
output-identical re-checking wrapper whose run lemma discharges it unconditionally.

## Clock bound

Fuel erasure is exact only at clocks `k ≤ minFuel`. `typed_backward_sound` produces an
unbounded `∃ k`; `evalCall_firChain_of_clock` bridges the two under the named hypothesis
`evalCall P4 minFuel f vs ≠ .timeout` (the final program finishes within `minFuel`), using
clock monotonicity of `Fir.evalCall`. `typed_backward_sound_firChain` is the resulting
end-to-end statement from a typed-lowered Aiur derivation back to the original program.

The two shape-checked constant folds (`foldOversizedNatCmp`, `foldWord64`) that run after
`SplitFastpath` are outside this chain: the typed corollary is stated for the program
handed to typed lowering when those folds are switched off.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.FirPassCompose

open IxCC.Fir (Program FunId Val evalCall)
open IxCC.Key (CtorKey)

section Chain

/-- The four certified Fir-to-Fir stages, each either the identity or accepted by its
certified checker. `plan`/`minFuel` belong to fuel erasure, `isDead` to dead-field
erasure and `origOf` to polyvariant specialization. -/
structure FirChain (P0 P1 P2 P3 P4 : Program) (plan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId) : Prop where
  fuel : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1
  dead : P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2
  poly : P3 = P2 ∨ PolyFunSpecialize.checkCloneProgram P2 P3 origOf = true
  split : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true

/-! ### Per-stage steps -/

theorem fuel_exports {P0 P1 : Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    (h : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1) :
    P1.exports = P0.exports := by
  rcases h with h | h
  · rw [h]
  · exact (FuelErase.eraseProgram?_spec h).2.2.1

theorem dead_exports {P1 P2 : Program} {isDead : CtorKey → Nat → Bool}
    (h : P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2) :
    P2.exports = P1.exports := by
  rcases h with h | h
  · rw [h]
  · exact (DeadFieldErase.eraseProgram?_spec h).2.2.1

theorem fuel_step {P0 P1 : Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    (h : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    {vs : List Val} {v : Val} (heval : evalCall P1 k f vs = .ok v) :
    evalCall P0 k f vs = .ok v := by
  rcases h with h | h
  · rw [← h]; exact heval
  · exact FuelErase.evalCall_fuelErase_exact h hk hplan heval

theorem dead_step {P1 P2 : Program} {isDead : CtorKey → Nat → Bool}
    (h : P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} (heval : evalCall P2 k f vs = .ok v) :
    ∃ v1, evalCall P1 k f vs = .ok v1 ∧ DeadFieldErase.ValRel isDead v v1 := by
  rcases h with h | h
  · rw [h] at heval
    exact ⟨v, heval, DeadFieldErase.ValRel.refl isDead v⟩
  · exact DeadFieldErase.evalCall_deadFieldErase h (DeadFieldErase.ValListRel.refl isDead vs) heval

theorem poly_step {P2 P3 : Program} {origOf : Array FunId}
    (h : P3 = P2 ∨ PolyFunSpecialize.checkCloneProgram P2 P3 origOf = true)
    {k : Nat} {f : FunId} (hexp : f ∈ P2.exports) {vs : List Val} {v : Val}
    (heval : evalCall P3 k f vs = .ok v) :
    evalCall P2 k f vs = .ok v := by
  rcases h with h | h
  · rw [← h]; exact heval
  · exact PolyFunSpecialize.evalCall_polyFunSpecialize_export h hexp heval

theorem split_step {P3 P4 : Program}
    (h : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} (heval : evalCall P4 k f vs = .ok v) :
    evalCall P3 k f vs = .ok v := by
  rcases h with h | h
  · rw [← h]; exact heval
  · exact SplitFastpath.evalCall_splitFastpath h heval

/-! ### Composed backward simulation -/

/-- **Composed Fir-pass backward soundness.** A successful call of an exported, non-erased
entrypoint `f` in the final program `P4` at clock `k ≤ minFuel` is a successful call of `f`
in the original program `P0` at the same clock and on the same arguments, with the two
results related by `DeadFieldErase.ValRel isDead`. -/
theorem evalCall_firChain {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {v : Val}
    (heval : evalCall P4 k f vs = .ok v) :
    ∃ v0, evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 := by
  have h3 := split_step hc.split heval
  have hexp2 : f ∈ P2.exports := by
    rw [dead_exports hc.dead, fuel_exports hc.fuel]; exact hexp
  have h2 := poly_step hc.poly hexp2 h3
  obtain ⟨v1, h1, hrel⟩ := dead_step hc.dead h2
  exact ⟨v1, fuel_step hc.fuel hk hplan h1, hrel⟩

/-- Exact composed soundness on literal results. -/
theorem evalCall_firChain_lit {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {l : Lam.Lit}
    (heval : evalCall P4 k f vs = .ok (.lit l)) :
    evalCall P0 k f vs = .ok (.lit l) := by
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hk hplan hexp heval
  rw [hrel.eq_of_lit] at h0
  exact h0

/-- Exact composed soundness on nullary-constructor results (e.g. `Bool`). -/
theorem evalCall_firChain_nullary {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {c : Fir.CtorInfo}
    (heval : evalCall P4 k f vs = .ok (.ctor c [])) :
    evalCall P0 k f vs = .ok (.ctor c []) := by
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hk hplan hexp heval
  rw [hrel.eq_of_nullary] at h0
  exact h0

/-! ### Clock bound -/

/-- **Clock-bounded composition.** If the final program does not time out at clock
`minFuel`, then any successful run of it (at any clock) is already a successful run at
clock `minFuel`, and the original program succeeds at clock `minFuel` with a
`ValRel`-related result. -/
theorem evalCall_firChain_of_clock {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {f : FunId} (hplan : plan.get? f = none) (hexp : f ∈ P0.exports) {vs : List Val}
    (hclock : evalCall P4 minFuel f vs ≠ .timeout)
    {k : Nat} {v : Val} (heval : evalCall P4 k f vs = .ok v) :
    evalCall P4 minFuel f vs = .ok v ∧
      ∃ v0, evalCall P0 minFuel f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 := by
  have hk : evalCall P4 k f vs ≠ .timeout := by
    rw [heval]; exact fun h => nomatch h
  have heq : evalCall P4 k f vs = evalCall P4 minFuel f vs :=
    (IxCC.Fir.evalCall_mono P4 f vs).eq_of_ne_timeout (k := k) (k' := minFuel) hk hclock
  have hmin : evalCall P4 minFuel f vs = .ok v := by
    rw [← heq]; exact heval
  exact ⟨hmin, evalCall_firChain hc (Nat.le_refl _) hplan hexp hmin⟩

/-- Existential form used to post-compose any backend backward theorem that produces
`∃ k v, Fir.run P4 k f vs = .ok v ∧ Q v`. -/
theorem firChain_of_run_exists {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {f : FunId} (hplan : plan.get? f = none) (hexp : f ∈ P0.exports) {vs : List Val}
    (hclock : evalCall P4 minFuel f vs ≠ .timeout) {Q : Val → Prop}
    (h : ∃ k v, Fir.run P4 k f vs = .ok v ∧ Q v) :
    ∃ v v0, Fir.run P4 minFuel f vs = .ok v ∧ Q v ∧
      evalCall P0 minFuel f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 := by
  obtain ⟨k, v, hrun, hq⟩ := h
  rw [IxCC.Fir.run_eq] at hrun
  obtain ⟨hmin, v0, h0, hrel⟩ := evalCall_firChain_of_clock hc hplan hexp hclock hrun
  refine ⟨v, v0, ?_, hq, h0, hrel⟩
  rw [IxCC.Fir.run_eq]; exact hmin

/-! ### Run lemmas: the fail-closed runners satisfy their `FirChain` field -/

/-- `runFuelErase` (with `allowAnyExternal = false`, as in the driver) returns its input
or a program certified by `eraseProgram?` under the returned plan. -/
theorem runFuelErase_step (src : Src.Program) (P : Program)
    (sched : Schedule.CircuitSchedule) (minFuel : Nat) :
    (FuelErase.runFuelErase src P sched minFuel false).program = P ∨
      FuelErase.eraseProgram? P (FuelErase.runFuelErase src P sched minFuel false).plan
        minFuel false = some (FuelErase.runFuelErase src P sched minFuel false).program := by
  generalize hr : FuelErase.runFuelErase src P sched minFuel false = r
  simp only [FuelErase.runFuelErase] at hr
  repeat' split at hr
  all_goals subst hr
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (by assumption)

/-- `runDeadFieldErase` returns its input or a program certified by `eraseProgram?`. -/
theorem runDeadFieldErase_step (P : Program) (protectedFuns : Std.HashSet FunId) :
    ∃ isDead : CtorKey → Nat → Bool,
      (DeadFieldErase.runDeadFieldErase P protectedFuns).1 = P ∨
        DeadFieldErase.eraseProgram? P isDead =
          some (DeadFieldErase.runDeadFieldErase P protectedFuns).1 := by
  generalize hr : DeadFieldErase.runDeadFieldErase P protectedFuns = r
  simp only [DeadFieldErase.runDeadFieldErase] at hr
  repeat' split at hr
  all_goals subst hr
  all_goals first
    | exact ⟨fun _ _ => false, Or.inl rfl⟩
    | (rename_i heq; exact ⟨_, Or.inr heq⟩)

/-- `runSplitFastpath` returns its input or a program accepted by `checkSplitProgram`. -/
theorem runSplitFastpath_step (P : Program) (sched : Schedule.CircuitSchedule)
    (coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes : Nat) :
    (SplitFastpath.runSplitFastpath P sched coldMinSize autoSplitFunSize maxCaseAlts
        maxChunkNodes).1 = P ∨
      SplitFastpath.checkSplitProgram P (SplitFastpath.runSplitFastpath P sched coldMinSize
        autoSplitFunSize maxCaseAlts maxChunkNodes).1 = true := by
  generalize hr : SplitFastpath.runSplitFastpath P sched coldMinSize autoSplitFunSize
    maxCaseAlts maxChunkNodes = r
  simp only [SplitFastpath.runSplitFastpath] at hr
  repeat' split at hr
  all_goals subst hr
  all_goals first
    | exact Or.inl rfl
    | exact Or.inr (by assumption)

/-- Re-checking wrapper around `runPolyFunSpecialize`. Every return path of
`runPolyFunSpecialize` either is its input with the identity map or is accepted by
`checkCloneProgram`, so this wrapper returns the same triple; its postcondition holds
by construction. -/
def runPolyFunSpecializeChecked (P : Program) (cfg : IxCC.Fir.ShapeInfer.Config)
    (protectedFuns : Std.HashSet FunId := {})
    (maxPolyFnSize : Nat := 4000)
    (maxClones : Nat := 1024)
    (isPolyInd : IxCC.Src.CId → Bool := fun _ => true)
    (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat := fun _ _ => [])
    (isPolyFun : IxCC.Key.GKey → Bool := fun _ => true)
    (extraRoots : List FunId := []) :
    Program × Array FunId × Nat :=
  let r := PolyFunSpecialize.runPolyFunSpecialize P cfg protectedFuns maxPolyFnSize maxClones
    isPolyInd srcSelfRecFields isPolyFun extraRoots
  if PolyFunSpecialize.checkCloneProgram P r.1 r.2.1 then r else (P, r.2.1, 0)

theorem runPolyFunSpecializeChecked_step (P : Program) (cfg : IxCC.Fir.ShapeInfer.Config)
    (protectedFuns : Std.HashSet FunId) (maxPolyFnSize maxClones : Nat)
    (isPolyInd : IxCC.Src.CId → Bool) (srcSelfRecFields : IxCC.Src.CId → Nat → List Nat)
    (isPolyFun : IxCC.Key.GKey → Bool) (extraRoots : List FunId) :
    (runPolyFunSpecializeChecked P cfg protectedFuns maxPolyFnSize maxClones
        isPolyInd srcSelfRecFields isPolyFun extraRoots).1 = P ∨
      PolyFunSpecialize.checkCloneProgram P
        (runPolyFunSpecializeChecked P cfg protectedFuns maxPolyFnSize maxClones
          isPolyInd srcSelfRecFields isPolyFun extraRoots).1
        (runPolyFunSpecializeChecked P cfg protectedFuns maxPolyFnSize maxClones
          isPolyInd srcSelfRecFields isPolyFun extraRoots).2.1 = true := by
  generalize hr : runPolyFunSpecializeChecked P cfg protectedFuns maxPolyFnSize maxClones
    isPolyInd srcSelfRecFields isPolyFun extraRoots = r
  simp only [runPolyFunSpecializeChecked] at hr
  split at hr
  · subst hr; exact Or.inr (by assumption)
  · subst hr; exact Or.inl rfl

/-- **Driver-shaped chain.** Runner outputs (fuel erasure on or off, dead-field erasure on
or off, a specializer output satisfying its decidable postcondition, and fast-path
splitting under any schedule) form a `FirChain`. -/
theorem firChain_of_runs (src : Src.Program) (P0 : Program)
    (sched sched' : Schedule.CircuitSchedule) (minFuel : Nat)
    (protectedFuns : Std.HashSet FunId)
    (fuelErase deadFieldErase : Bool)
    (r1 : FuelErase.FuelEraseResult)
    (hr1 : r1 =
      if fuelErase then FuelErase.runFuelErase src P0 sched minFuel false
      else { program := P0, plan := .leaf, erasedCount := 0, peelCount := 0, passCount := 0,
             exact2Pow39 := true })
    (P2 : Program)
    (hP2 : P2 =
      if deadFieldErase then (DeadFieldErase.runDeadFieldErase r1.program protectedFuns).1
      else r1.program)
    (r3 : Program × Array FunId × Nat)
    (hpoly : r3.1 = P2 ∨ PolyFunSpecialize.checkCloneProgram P2 r3.1 r3.2.1 = true)
    (coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes : Nat) :
    ∃ isDead : CtorKey → Nat → Bool,
      FirChain P0 r1.program P2 r3.1
        (SplitFastpath.runSplitFastpath r3.1 sched' coldMinSize autoSplitFunSize maxCaseAlts
          maxChunkNodes).1
        r1.plan minFuel isDead r3.2.1 := by
  have hfuel : r1.program = P0 ∨
      FuelErase.eraseProgram? P0 r1.plan minFuel false = some r1.program := by
    subst hr1
    cases fuelErase with
    | false => exact Or.inl rfl
    | true => exact runFuelErase_step src P0 sched minFuel
  have hdead : ∃ isDead : CtorKey → Nat → Bool,
      P2 = r1.program ∨ DeadFieldErase.eraseProgram? r1.program isDead = some P2 := by
    subst hP2
    cases deadFieldErase with
    | false => exact ⟨fun _ _ => false, Or.inl rfl⟩
    | true => exact runDeadFieldErase_step r1.program protectedFuns
  obtain ⟨isDead, hdead⟩ := hdead
  exact ⟨isDead, hfuel, hdead, hpoly,
    runSplitFastpath_step r3.1 sched' coldMinSize autoSplitFunSize maxCaseAlts maxChunkNodes⟩

end Chain

/-! ### Typed backend post-composition -/

section TypedChain

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.Fir.Shape (ShapeCert ValsOk)
open IxCC.AiurBackend.Lower (qualified funName)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.TypedBackward

variable {F : Type} [Field F] [DecidableEq F]

/-- **End-to-end typed backward soundness through the Fir pass chain.** Every `EvalFn`
derivation of the typed-lowered function for `f` over the final Fir program `P4` yields,
provided `P4` finishes `f vs` within `minFuel` clock ticks, a `TVR`-related terminating run
of `P4` at clock `minFuel` and a terminating run of the original program `P0` at the same
clock whose result is `ValRel`-related (equal on literal and nullary results). -/
theorem typed_backward_sound_firChain {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hnc : natCoreProgram P4 cert = true)
    {f : FunId} {fd : IxCC.Fir.Fun} (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : plan.get? f = none) (hexp : f ∈ P0.exports)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    (htvrs : TVRs P4 cert (scanFeatures P4) h
      ((fd.params.map Prod.fst).map fun p => repOf P4 cert (scanFeatures P4) ((cert.fn f).var p))
      vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (ev : EvalFn world (qualified (funName f)) ws h r h')
    (hclock : evalCall P4 minFuel f vs ≠ .timeout) :
    ∃ v v0, Fir.run P4 minFuel f vs = .ok v ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v r ∧
      evalCall P0 minFuel f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 :=
  firChain_of_run_exists hc hplan hexp hclock
    (typed_backward_sound fc lw hnc hfun hsz htvrs hvsOk ev)

end TypedChain

/-! ### Axiom fences -/

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_lit

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_nullary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_nullary

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_of_clock' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_of_clock

/--
info: 'IxCC.AiurBackend.FirPassCompose.firChain_of_runs' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms firChain_of_runs

/--
info: 'IxCC.AiurBackend.FirPassCompose.runPolyFunSpecializeChecked_step' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms runPolyFunSpecializeChecked_step

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_backward_sound_firChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_backward_sound_firChain

end IxCC.AiurBackend.FirPassCompose
