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
statement from an unbounded typed-lowered Aiur derivation back to the original program.

When the Aiur derivation carries an explicit call-depth bound `d` (via `EvalFnN` or the
row-count-bounded depth-grouped circuit soundness theorems), `typed_backward_sound_bounded`
and `typed_entry_backward_sound_bounded` bound the Fir clock `k` directly in terms of `d`
and the `ptrEq` reflexivity budget `B` (`B = 0` when `wraps = []`), discharging the
`minFuel` clock obligation with no `hclock` hypothesis (`firChain_of_run_bounded`,
`typed_backward_sound_firChain_bounded`, `typed_circuit_sound_firChain_certified_bounded`,
and `typed_circuit_sound_firChain_bounded`).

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

/-- **Clock-discharged composition.** When a backend backward theorem already bounds the
Fir clock `k ≤ minFuel`, no `evalCall P4 minFuel f vs ≠ .timeout` hypothesis is needed:
`evalCall_firChain` transports the run directly at clock `k`, and clock monotonicity lifts
both `P4` and `P0` to clock `minFuel`. -/
theorem firChain_of_run_bounded {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {f : FunId} (hplan : plan.get? f = none) (hexp : f ∈ P0.exports) {vs : List Val}
    {Q : Val → Prop}
    (h : ∃ k v, k ≤ minFuel ∧ Fir.run P4 k f vs = .ok v ∧ Q v) :
    ∃ k v v0, k ≤ minFuel ∧ Fir.run P4 k f vs = .ok v ∧ Q v ∧
      evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f vs = .ok v ∧ evalCall P0 minFuel f vs = .ok v0 := by
  obtain ⟨k, v, hk, hrun, hq⟩ := h
  have heval4 : evalCall P4 k f vs = .ok v := by rwa [IxCC.Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hk hplan hexp heval4
  have hmin4 : evalCall P4 minFuel f vs = .ok v :=
    (IxCC.Fir.evalCall_agrees P4 hk f vs (by rw [heval4]; intro h; cases h)).trans heval4
  have hmin0 : evalCall P0 minFuel f vs = .ok v0 :=
    (IxCC.Fir.evalCall_agrees P0 hk f vs (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨k, v, v0, hk, hrun, hq, h0, hrel, by rw [IxCC.Fir.run_eq]; exact hmin4, hmin0⟩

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
open IxCC.AiurBackend.Lower (qualified funName entryName natLimit)
open IxCC.AiurBackend.Schedule (CircuitSchedule)
open IxCC.AiurBackend.World
open IxCC.AiurBackend.TypedRep
open IxCC.AiurBackend.PtrEqReflect
open IxCC.AiurBackend.TypedLower
open IxCC.AiurBackend.TypedWorld
open IxCC.AiurBackend.TypedGadgets
open IxCC.AiurBackend.Backward (EvalFnN)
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
    (typed_backward_sound fc lw (natCoreProgram_coreProgram hnc) hfun hsz htvrs hvsOk ev)

/-- Generalized `coreProgram` counterpart of `typed_backward_sound_firChain` (independent
of flat-`Nat` `exportParamsOk`, for structured entrypoints). -/
theorem typed_backward_sound_firChain_core {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true)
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
    (typed_backward_sound fc lw hcore hfun hsz htvrs hvsOk ev)

/-- **Clock-discharged typed backward soundness through `FirChain` (internal functions, general):**
Given an `EvalFnN` derivation at call depth `d`, a `PtrEqClockBudget` of `B` on `h'`, and
`d + 1 + B ≤ minFuel`, discharges the `FirChain` clock obligation with no `hclock` hypothesis. -/
theorem typed_backward_sound_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true)
    {f : FunId} {fd : IxCC.Fir.Fun} (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : plan.get? f = none) (hexp : f ∈ P0.exports)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {d B : Nat}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (htvrs : TVRs P4 cert (scanFeatures P4) h
      ((fd.params.map Prod.fst).map fun p => repOf P4 cert (scanFeatures P4) ((cert.fn f).var p))
      vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h')
    (hfuel : d + 1 + B ≤ minFuel) :
    ∃ k v v0, k ≤ d + 1 + B ∧ Fir.run P4 k f vs = .ok v ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v r ∧
      evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f vs = .ok v ∧ evalCall P0 minFuel f vs = .ok v0 := by
  obtain ⟨k, v, hk, hrun, htvr⟩ :=
    typed_backward_sound_bounded fc lw hcore hfun hsz hbud htvrs hvsOk evN
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  have heval4 : evalCall P4 k f vs = .ok v := by rwa [IxCC.Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp heval4
  have hmin4 : evalCall P4 minFuel f vs = .ok v :=
    (IxCC.Fir.evalCall_agrees P4 hkMin f vs (by rw [heval4]; intro h; cases h)).trans heval4
  have hmin0 : evalCall P0 minFuel f vs = .ok v0 :=
    (IxCC.Fir.evalCall_agrees P0 hkMin f vs (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨k, v, v0, hk, hrun, htvr, h0, hrel, by rw [IxCC.Fir.run_eq]; exact hmin4, hmin0⟩

/-- **Unconditional clock-discharged typed backward soundness through `FirChain` (`ptrEq`-free core):**
When `(discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = []` and `d + 1 ≤ minFuel`,
discharges the `FirChain` clock obligation with neither `PtrEqClockBudget` nor `hclock`. -/
theorem typed_backward_sound_firChain_bounded_noPtrEq {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hcore : coreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    {f : FunId} {fd : IxCC.Fir.Fun} (hfun : P4.fun? f = some fd) (hsz : f < P4.size)
    (hplan : plan.get? f = none) (hexp : f ∈ P0.exports)
    {vs : List Fir.Val} {ws : List (SourceValue F)} {h h' : Heap F} {r : SourceValue F}
    {d : Nat}
    (htvrs : TVRs P4 cert (scanFeatures P4) h
      ((fd.params.map Prod.fst).map fun p => repOf P4 cert (scanFeatures P4) ((cert.fn f).var p))
      vs ws)
    (hvsOk : ValsOk cert dummyEnc (cert.fn f).params vs)
    (evN : EvalFnN world d (qualified (funName f)) ws h r h')
    (hfuel : d + 1 ≤ minFuel) :
    ∃ k v v0, k ≤ d + 1 ∧ Fir.run P4 k f vs = .ok v ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v r ∧
      evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f vs = .ok v ∧ evalCall P0 minFuel f vs = .ok v0 := by
  obtain ⟨k, v, v0, hk, hrun, htvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_backward_sound_firChain_bounded hc fc lw hcore hfun hsz hplan hexp
      (ptrEqClockBudget_of_wraps_nil h' hwraps) htvrs hvsOk evN (by omega)
  exact ⟨k, v, v0, by omega, hrun, htvr, h0, hrel, hmin4, hmin0⟩

/-- **Clock-discharged typed entrypoint backward soundness through `FirChain` (`Prog::main<i>`):**
At the entry wrapper `main<i>`, calling `f<f>` consumes one `EvalFnN` depth step, yielding
`k ≤ d + B` (`k ≤ d` when `wraps = []`) with no off-by-one slack and no `hclock` hypothesis. -/
theorem typed_entry_backward_sound_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hnc : natCoreProgram P4 cert = true)
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : plan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    {d B : Nat}
    (hbud : PtrEqClockBudget P4 cert sched h' (some B))
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel : d + B ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨ns, k, v, hns, hargs, hk, hrun, hrep, htvr⟩ :=
    typed_entry_backward_sound_bounded fc lw hnc hexp4 hbud evN
  have hkMin : k ≤ minFuel := Nat.le_trans hk hfuel
  have heval4 : evalCall P4 k f (ns.map fun n => .lit (.nat n)) = .ok v := by
    rwa [IxCC.Fir.run_eq] at hrun
  obtain ⟨v0, h0, hrel⟩ := evalCall_firChain hc hkMin hplan hexp0 heval4
  have hmin4 : evalCall P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v :=
    (IxCC.Fir.evalCall_agrees P4 hkMin f _ (by rw [heval4]; intro h; cases h)).trans heval4
  have hmin0 : evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
    (IxCC.Fir.evalCall_agrees P0 hkMin f _ (by rw [h0]; intro h; cases h)).trans h0
  exact ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrep, htvr, h0, hrel,
    by rw [IxCC.Fir.run_eq]; exact hmin4, hmin0⟩

/-- **Unconditional clock-discharged typed entrypoint backward soundness (`ptrEq`-free core):**
Requires only `d ≤ minFuel` and `wraps = []`. -/
theorem typed_entry_backward_sound_firChain_bounded_noPtrEq {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hnc : natCoreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    {i : Nat} {f : FunId} (hexp4 : P4.exports[i]? = some f)
    (hplan : plan.get? f = none) (hexp0 : f ∈ P0.exports)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    {d : Nat}
    (evN : EvalFnN world d (qualified (entryName i)) args [] r h')
    (hfuel : d ≤ minFuel) :
    ∃ (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ d ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) h' (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v r ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrep, htvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_firChain_bounded hc fc lw hnc hexp4 hplan hexp0
      (ptrEqClockBudget_of_wraps_nil h' hwraps) evN (by omega)
  exact ⟨ns, k, v, v0, hns, hargs, by omega, hrun, hrep, htvr, h0, hrel, hmin4, hmin0⟩

/-- **End-to-end clock-discharged circuit soundness through `FirChain` (`Depth.Certified`):**
Connects `Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_certified_bounded`
directly to `typed_entry_backward_sound_firChain_bounded` with no `hclock` hypothesis.
When `compiled.circuit.inlined.maxExpandDepth = 0` and `B = 0`, the bound simplifies
to `rows.length ≤ minFuel`. -/
theorem typed_circuit_sound_firChain_certified_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N B : Nat} (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ cfg.bits → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalBnd⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_certified_bounded compiled physical certified
      groupPlan activated selected valid signed rooted outside hrows characteristic checked
      arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_firChain_bounded hc fc lw hnc hexp4 hplan hexp0 (hbud heap)
      (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks unconditional clock-discharged circuit soundness through `FirChain`
(`Depth.Certified`, `ptrEq`-free core):** discharges `FieldCompatible64`, the depth-pass
characteristic bound, `PtrEqClockBudget`, and the `FirChain` clock obligation. -/
theorem typed_circuit_sound_firChain_certified_noPtrEq_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Depth.Certified cfg physical.system)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ rows.length * (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, hrep, h0, hrel,
      hmin4, hmin0⟩ :=
    typed_circuit_sound_firChain_certified_bounded hc fieldCompatible64_goldilocks prepared lw hnc
      compiled physical certified groupPlan activated selected hname hexp4 hplan hexp0 valid signed
      rooted outside hrows (Aiur.Optimized.Depth.goldilocks_bound bits) checked arguments decoded
      (fun H => ptrEqClockBudget_of_wraps_nil H hwraps) (by omega)
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, by omega, hrun, hrepGet, htvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **End-to-end clock-discharged circuit soundness through `FirChain`
(`Physical.Prepared.DepthCertified`, with exempt SCCs):** connects
`Aiur.Modules.Prepared.depth_grouped_activated_heap_sound_bounded` directly to
`typed_entry_backward_sound_firChain_bounded` with no `hclock` hypothesis. -/
theorem typed_circuit_sound_firChain_bounded {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program F}
    {id : String → Except String Nat}
    (fc : FieldCompatible64 F)
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM F} (valid : rom.Valid)
    {args : List (SourceValue F)} {result : Aiur.Value F}
    {wires : List (Aiur.WireValue F)} {output : Aiur.WireValue F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow F)} {N B : Nat} (hrows : rows.length ≤ N)
    (characteristic : ∀ n : Nat, 0 < n → n ≤ N * 2 ^ 24 → (n : F) ≠ 0)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hbud : ∀ H : Heap F, PtrEqClockBudget P4 cert sched H (some B))
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth + B ≤ minFuel) :
    ∃ (value : SourceValue F) (heap : Heap F) (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      k ≤ (rows.length * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth + B ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ⟨entry', hsel', hevalBnd⟩, hrep⟩ :=
    prepared.depth_grouped_activated_heap_sound_bounded compiled physical certified bits
      groupPlan activated selected valid signed rooted outside hrows characteristic checked
      arguments decoded
  rw [selected, Option.some.injEq] at hsel'
  subst hsel'
  rw [hname] at hevalBnd
  obtain ⟨ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, h0, hrel, hmin4, hmin0⟩ :=
    typed_entry_backward_sound_firChain_bounded hc fc lw hnc hexp4 hplan hexp0 (hbud heap)
      (EvalFnN.ofEvalFnBounded hevalBnd) hfuel
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, hrep, h0, hrel,
    hmin4, hmin0⟩

/-- **Goldilocks unconditional clock-discharged circuit soundness through `FirChain`
(`Physical.Prepared.DepthCertified`, `ptrEq`-free core):** discharges `FieldCompatible64`,
the depth-pass characteristic bound, `PtrEqClockBudget`, and the `FirChain` clock obligation. -/
theorem typed_circuit_sound_firChain_noPtrEq_goldilocks {P0 P1 P2 P3 P4 : Program}
    {fuelPlan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 fuelPlan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram}
    {moduleProg : Aiur.Modules.Program Aiur.Library.U32.Goldilocks.F}
    {id : String → Except String Nat}
    (prepared : Aiur.Modules.Prepared moduleProg)
    (lw : TypedLoweredWorld P4 cert sched lp prepared.environment.source.world)
    (hnc : natCoreProgram P4 cert = true)
    (hwraps : (discoverPtrEqPlan P4 cert (scanFeatures P4) sched).wraps = [])
    (compiled : Aiur.Optimized.ModulesArtifact prepared)
    (physical : Aiur.Optimized.Physical.Prepared compiled.circuit.artifact)
    {cfg : Aiur.Optimized.Depth.Config}
    (certified : Aiur.Optimized.Physical.Prepared.DepthCertified compiled.circuit physical cfg)
    (bits : cfg.bits ≤ 24)
    (groupPlan : Aiur.Optimized.Grouping.Plan (Aiur.Optimized.Depth.system cfg physical.system) id)
    (activated : groupPlan.WellFormedActivation)
    {external : String}
    {entry : Aiur.Modules.Selection moduleProg prepared.environment.assembly.instances}
    (selected : prepared.find? external = some entry)
    {i : Nat} {f : FunId}
    (hname : entry.resolved.name = qualified (entryName i))
    (hexp4 : P4.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none) (hexp0 : f ∈ P0.exports)
    {rom : Aiur.WidthROM Aiur.Library.U32.Goldilocks.F} (valid : rom.Valid)
    {args : List (SourceValue Aiur.Library.U32.Goldilocks.F)}
    {result : Aiur.Value Aiur.Library.U32.Goldilocks.F}
    {wires : List (Aiur.WireValue Aiur.Library.U32.Goldilocks.F)}
    {output : Aiur.WireValue Aiur.Library.U32.Goldilocks.F}
    (signed : Aiur.Circuit.Erasure.Signed compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    {root : Aiur.Circuit.Message Aiur.Library.U32.Goldilocks.F}
    (rooted : Aiur.Optimized.Depth.erase cfg root =
      Aiur.Circuit.Erasure.message compiled.circuit.system ⟨entry.resolved.name, wires, output⟩)
    (outside : root.channel ∉ cfg.names)
    {rows : List (Aiur.Circuit.WeightedRow Aiur.Library.U32.Goldilocks.F)}
    (hrows : rows.length ≤ 2 ^ 39)
    (checked : groupPlan.checkMemo (Aiur.Circuit.Erasure.rawROM rom) root rows = .ok ())
    (arguments : Aiur.DecodesValues compiled.specialized.program.enums wires (Aiur.entryValues args))
    (decoded : output.decode compiled.specialized.program.enums = some result)
    (hfuel :
      (rows.length * compiled.circuit.inlined.program.functions.length) *
          (compiled.circuit.inlined.maxExpandDepth + 1) +
        compiled.circuit.inlined.maxExpandDepth ≤ minFuel) :
    ∃ (value : SourceValue Aiur.Library.U32.Goldilocks.F)
      (heap : Heap Aiur.Library.U32.Goldilocks.F)
      (ns : List Nat) (k : Nat) (v v0 : Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : Aiur.Library.U32.Goldilocks.F)) ∧
      k ≤ (rows.length * compiled.circuit.inlined.program.functions.length) *
            (compiled.circuit.inlined.maxExpandDepth + 1) +
          compiled.circuit.inlined.maxExpandDepth ∧
      Fir.run P4 k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) ∧
      TVR P4 cert (scanFeatures P4) heap (repOf P4 cert (scanFeatures P4) (cert.fn f).ret) v value ∧
      Aiur.Represents ((Aiur.Circuit.Erasure.typedROM compiled.circuit.system rom).decode
        compiled.specialized.program.enums) heap value result ∧
      evalCall P0 k f (ns.map fun n => .lit (.nat n)) = .ok v0 ∧
      DeadFieldErase.ValRel isDead v v0 ∧
      Fir.run P4 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 := by
  obtain ⟨value, heap, ns, k, v, v0, hns, hargs, hk, hrun, hrepGet, htvr, hrep, h0, hrel,
      hmin4, hmin0⟩ :=
    typed_circuit_sound_firChain_bounded hc fieldCompatible64_goldilocks prepared lw hnc
      compiled physical certified bits groupPlan activated selected hname hexp4 hplan hexp0 valid
      signed rooted outside hrows Aiur.Optimized.Depth.goldilocks_characteristic checked arguments
      decoded (fun H => ptrEqClockBudget_of_wraps_nil H hwraps) (by omega)
  exact ⟨value, heap, ns, k, v, v0, hns, hargs, by omega, hrun, hrepGet, htvr, hrep, h0, hrel,
    hmin4, hmin0⟩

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
info: 'IxCC.AiurBackend.FirPassCompose.firChain_of_run_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms firChain_of_run_bounded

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

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_backward_sound_firChain_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_backward_sound_firChain_core

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_backward_sound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_backward_sound_firChain_bounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_backward_sound_firChain_bounded_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_backward_sound_firChain_bounded_noPtrEq

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_entry_backward_sound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_entry_backward_sound_firChain_bounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_entry_backward_sound_firChain_bounded_noPtrEq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_entry_backward_sound_firChain_bounded_noPtrEq

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_certified_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_sound_firChain_certified_bounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_certified_noPtrEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_sound_firChain_certified_noPtrEq_goldilocks

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_bounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_sound_firChain_bounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_noPtrEq_goldilocks' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_sound_firChain_noPtrEq_goldilocks

end IxCC.AiurBackend.FirPassCompose
