import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.DeadJpEraseProof
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.SplitFastpath
import IxCCAiur.TypedBackward
import IxCCAiur.GuessLower
import IxCCAiur.ShapesRefine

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

The two shape-checked constant folds (`foldOversizedNatCmpPure`, `foldWord64`) can also
be chained explicitly after `SplitFastpath` via `FirChainWithFold` / `FirChainExactWithFold`,
proved sound whole-program in `evalCall_foldOversizedNatCmpPure` and `evalCall_foldWord64`.
Forward simulation of the full 4-pass chain is certified by `FirChainExact`
(`evalCall_firChain_fwd`, `evalCall_firChain_fwd_lit`, `evalCall_firChain_fwd_nullary`,
`evalCall_firChain_fwd_eq_of_deadFree`, `evalCall_firChain_ok_iff_of_deadFree`, and
unbounded-clock `evalCall_firChain_fwd_unbounded`); exact structured-return backward
soundness preserving `Fir.obsV` is proved in `evalCall_firChain_bwd_eq_of_deadFree`.
Export-list preservation (`firChain_exports_eq`, `firChain_exports_getElem?`) removes
redundant `hexp0`/`hexp4` premises (`typed_circuit_sound_firChain_certified_bounded_of_exp0`).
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

theorem poly_exports {P2 P3 : Program} {origOf : Array FunId}
    (h : P3 = P2 ∨ PolyFunSpecialize.checkCloneProgram P2 P3 origOf = true) :
    P3.exports = P2.exports := by
  rcases h with h | h
  · rw [h]
  · exact (PolyFunSpecialize.checkCloneProgram_spec h).2.2.1

theorem split_exports {P3 P4 : Program}
    (h : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true) :
    P4.exports = P3.exports := by
  rcases h with h | h
  · rw [h]
  · exact (SplitFastpath.checkSplitProgram_spec h).2.2.1

/-- **Export-list preservation across `FirChain` (`S3-8`):** all four certified
Fir-to-Fir stages preserve `.exports` verbatim, eliminating redundant `hexp0`/`hexp4`
premises at call sites. -/
theorem firChain_exports_eq {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.exports = P0.exports := by
  rw [split_exports hc.split, poly_exports hc.poly, dead_exports hc.dead, fuel_exports hc.fuel]

/-- Positional export preservation across `FirChain` (`S3-8`):
`P4.exports[idx]? = P0.exports[idx]?`. -/
theorem firChain_exports_getElem? {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) (idx : Nat) :
    P4.exports[idx]? = P0.exports[idx]? := by
  rw [firChain_exports_eq hc]

/-- Export membership preservation across `FirChain`. -/
theorem firChain_mem_exports_iff {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) {f : FunId} :
    f ∈ P4.exports ↔ f ∈ P0.exports := by
  rw [firChain_exports_eq hc]

/-- `known` preservation across `FirChain`. -/
theorem firChain_known_eq {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.known = P0.known := by
  have h1 : P1.known = P0.known := by
    rcases hc.fuel with h | h
    · rw [h]
    · exact (FuelErase.eraseProgram?_spec h).1
  have h2 : P2.known = P1.known := by
    rcases hc.dead with h | h
    · rw [h]
    · exact (DeadFieldErase.eraseProgram?_spec h).1
  have h3 : P3.known = P2.known := by
    rcases hc.poly with h | h
    · rw [h]
    · exact (PolyFunSpecialize.checkCloneProgram_spec h).1
  have h4 : P4.known = P3.known := by
    rcases hc.split with h | h
    · rw [h]
    · exact (SplitFastpath.checkSplitProgram_spec h).1
  rw [h4, h3, h2, h1]

/-- `ctors` preservation across `FirChain`. -/
theorem firChain_ctors_eq {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.ctors = P0.ctors := by
  have h1 : P1.ctors = P0.ctors := by
    rcases hc.fuel with h | h
    · rw [h]
    · exact (FuelErase.eraseProgram?_spec h).2.1
  have h2 : P2.ctors = P1.ctors := by
    rcases hc.dead with h | h
    · rw [h]
    · exact (DeadFieldErase.eraseProgram?_spec h).2.1
  have h3 : P3.ctors = P2.ctors := by
    rcases hc.poly with h | h
    · rw [h]
    · exact (PolyFunSpecialize.checkCloneProgram_spec h).2.1
  have h4 : P4.ctors = P3.ctors := by
    rcases hc.split with h | h
    · rw [h]
    · exact (SplitFastpath.checkSplitProgram_spec h).2.1
  rw [h4, h3, h2, h1]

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

/-- Certified dead join-point erasure step (`DeadJpErase.eraseProgram`): either the identity or
exact `DeadJpErase.eraseProgram`, giving exact two-way `evalCall` equality with zero clock slack
and preserving `exports`, `known`, `ctors`, and `size` verbatim. -/
def DeadJpStep (P4 P5 : Program) : Prop :=
  P5 = P4 ∨ P5 = (DeadJpErase.eraseProgram P4).1

theorem DeadJpStep.refl (P : Program) : DeadJpStep P P :=
  Or.inl rfl

theorem DeadJpStep.ofErase (P : Program) : DeadJpStep P (DeadJpErase.eraseProgram P).1 :=
  Or.inr rfl

theorem DeadJpStep.exports_eq {P4 P5 : Program} (h : DeadJpStep P4 P5) :
    P5.exports = P4.exports := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.eraseProgram_exports P4

theorem DeadJpStep.known_eq {P4 P5 : Program} (h : DeadJpStep P4 P5) :
    P5.known = P4.known := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.eraseProgram_known P4

theorem DeadJpStep.ctors_eq {P4 P5 : Program} (h : DeadJpStep P4 P5) :
    P5.ctors = P4.ctors := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.eraseProgram_ctors P4

theorem DeadJpStep.size_eq {P4 P5 : Program} (h : DeadJpStep P4 P5) :
    P5.size = P4.size := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.eraseProgram_size P4

theorem DeadJpStep.evalCall_eq {P4 P5 : Program} (h : DeadJpStep P4 P5)
    (k : Nat) (f : FunId) (vs : List Val) :
    evalCall P5 k f vs = evalCall P4 k f vs := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.evalCall_eraseProgram P4 k f vs

theorem DeadJpStep.step {P4 P5 : Program} (h : DeadJpStep P4 P5)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} (heval : evalCall P5 k f vs = .ok v) :
    evalCall P4 k f vs = .ok v := by
  rwa [h.evalCall_eq] at heval

theorem DeadJpStep.withExports {P4 P5 : Program} (h : DeadJpStep P4 P5) (es : List FunId) :
    DeadJpStep { P4 with exports := es } { P5 with exports := es } := by
  rcases h with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem DeadJpStep.run_eq {P4 P5 : Program} (h : DeadJpStep P4 P5)
    (k : Nat) (f : FunId) (vs : List Val) :
    IxCC.Fir.run P5 k f vs = IxCC.Fir.run P4 k f vs := by
  rcases h with rfl | rfl
  · rfl
  · exact DeadJpErase.run_eraseProgram P4 k f vs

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

/-- Composed 5-stage Fir-pass backward soundness (`FirChain` + `DeadJpStep`, 0 clock slack). -/
theorem evalCall_firChain_deadJp {P0 P1 P2 P3 P4 P5 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdj : DeadJpStep P4 P5)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {v : Val}
    (heval : evalCall P5 k f vs = .ok v) :
    ∃ v0, evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 :=
  evalCall_firChain hc hk hplan hexp (hdj.step heval)

/-- Exact composed 5-stage soundness on literal results (`FirChain` + `DeadJpStep`, 0 clock slack). -/
theorem evalCall_firChain_deadJp_lit {P0 P1 P2 P3 P4 P5 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdj : DeadJpStep P4 P5)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {l : Lam.Lit}
    (heval : evalCall P5 k f vs = .ok (.lit l)) :
    evalCall P0 k f vs = .ok (.lit l) :=
  evalCall_firChain_lit hc hk hplan hexp (hdj.step heval)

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

/-- **Exact backward soundness on structured returns under `exportsDeadFree` (`S3-3`):**
when dead-field erasure is either the identity (`P2 = P1`) or certified dead-free on
exports (`DeadFieldErase.exportsDeadFree P1 isDead = true`), and inputs satisfy
`NoDeadFieldsList isDead vs` (automatically discharged on `Nat` literal lists by
`DeadFieldErase.noDeadFieldsList_litArgs`), `ValRel` collapses to exact value equality
`evalCall P0 k f vs = .ok v`, preserving `Fir.obsV` identically on arbitrary structured
constructor returns. -/
theorem evalCall_firChain_bwd_eq_of_deadFree {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val}
    (heval : evalCall P4 k f vs = .ok v) :
    evalCall P0 k f vs = .ok v := by
  have h3 := split_step hc.split heval
  have hexp1 : f ∈ P1.exports := by rw [fuel_exports hc.fuel]; exact hexp
  have hexp2 : f ∈ P2.exports := by rw [dead_exports hc.dead]; exact hexp1
  have h2 := poly_step hc.poly hexp2 h3
  rcases hdf with hEq | hDF
  · rw [hEq] at h2
    exact fuel_step hc.fuel hk hplan h2
  · obtain ⟨v1, h1, hrel⟩ := dead_step hc.dead h2
    have hndV1 := DeadFieldErase.evalCall_noDeadFields_of_exportsDeadFree hDF hexp1 hnd h1
    rw [DeadFieldErase.valRel_eq_of_noDeadFields hrel hndV1]
    exact fuel_step hc.fuel hk hplan h1

/-- Explicit `Fir.obsV` preservation corollary of `evalCall_firChain_bwd_eq_of_deadFree`. -/
theorem evalCall_firChain_bwd_obsV_of_deadFree {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val}
    (heval : evalCall P4 k f vs = .ok v) :
    ∃ v0, evalCall P0 k f vs = .ok v0 ∧ v = v0 ∧ Fir.obsV v = Fir.obsV v0 :=
  ⟨v, evalCall_firChain_bwd_eq_of_deadFree hc hdf hk hplan hexp hnd heval, rfl, rfl⟩

/-- Convenience corollary when stage 2 passed `DeadFieldErase.eraseProgramDeadFree?`. -/
theorem evalCall_firChain_bwd_eq_of_eraseProgramDeadFree? {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.eraseProgramDeadFree? P1 isDead = some P2)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val}
    (heval : evalCall P4 k f vs = .ok v) :
    evalCall P0 k f vs = .ok v :=
  evalCall_firChain_bwd_eq_of_deadFree hc
    (hdf.imp id fun h => (DeadFieldErase.eraseProgramDeadFree?_spec h).1)
    hk hplan hexp hnd heval

/-! ### Forward-complete certified 4-pass chain (`FirChainExact`) & forward simulation -/

private theorem checkKnownEq_refl (k : Lam.Known) : SplitFastpath.checkKnownEq k k = true := by
  cases k
  simp [SplitFastpath.checkKnownEq]

private theorem checkCloneAlts_trans_trap {origOf : Array FunId}
    {env : PolyFunSpecialize.CtorTrackEnv} :
    ∀ {alts1 alts2 alts3 : List Fir.Alt},
      (∀ (b1 b2 b3 : Fir.Code),
        b3.size < Fir.Code.altsSize alts3 + 1 →
        PolyFunSpecialize.checkCloneCode origOf b1 b2 = true →
        PolyFunSpecialize.checkTrapDeadArmsCode env b2 b3 = true →
        PolyFunSpecialize.checkCloneCode origOf b1 b3 = true) →
      PolyFunSpecialize.checkCloneAlts origOf alts1 alts2 = true →
      PolyFunSpecialize.checkTrapDeadArmsAlts env alts2 alts3 = true →
      PolyFunSpecialize.checkCloneAlts origOf alts1 alts3 = true
  | [], [], [], _, _, _ => by simp [PolyFunSpecialize.checkCloneAlts]
  | [], [], _ :: _, _, _, ht => by simp [PolyFunSpecialize.checkTrapDeadArmsAlts] at ht
  | [], _ :: _, _, _, hc, _ => by simp [PolyFunSpecialize.checkCloneAlts] at hc
  | _ :: _, [], _, _, hc, _ => by simp [PolyFunSpecialize.checkCloneAlts] at hc
  | _ :: _, _ :: _, [], _, _, ht => by simp [PolyFunSpecialize.checkTrapDeadArmsAlts] at ht
  | .mk k1 b1 :: r1, .mk k2 b2 :: r2, .mk k3 b3 :: r3, hCode, hc, ht => by
    unfold PolyFunSpecialize.checkCloneAlts at hc ⊢
    unfold PolyFunSpecialize.checkTrapDeadArmsAlts at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ht ⊢
    obtain ⟨⟨rfl, hb12⟩, hr12⟩ := hc
    obtain ⟨⟨rfl, hb23⟩, hr23⟩ := ht
    refine ⟨⟨rfl, hCode b1 b2 b3 (by simp only [Fir.Code.altsSize]; omega) hb12 hb23⟩, ?_⟩
    exact checkCloneAlts_trans_trap
      (fun x1 x2 x3 hsz => hCode x1 x2 x3 (by simp only [Fir.Code.altsSize]; omega))
      hr12 hr23

private theorem checkCloneOpt_trans_trap {origOf : Array FunId}
    {env : PolyFunSpecialize.CtorTrackEnv} :
    ∀ {d1 d2 d3 : Option Fir.Code},
      (∀ (c1 c2 c3 : Fir.Code),
        c3.size < Fir.Code.optSize d3 + 1 →
        PolyFunSpecialize.checkCloneCode origOf c1 c2 = true →
        PolyFunSpecialize.checkTrapDeadArmsCode env c2 c3 = true →
        PolyFunSpecialize.checkCloneCode origOf c1 c3 = true) →
      PolyFunSpecialize.checkCloneOpt origOf d1 d2 = true →
      PolyFunSpecialize.checkTrapDeadArmsOpt env d2 d3 = true →
      PolyFunSpecialize.checkCloneOpt origOf d1 d3 = true
  | none, none, none, _, _, _ => by simp [PolyFunSpecialize.checkCloneOpt]
  | none, none, some _, _, _, ht => by simp [PolyFunSpecialize.checkTrapDeadArmsOpt] at ht
  | none, some _, _, _, hc, _ => by simp [PolyFunSpecialize.checkCloneOpt] at hc
  | some _, none, _, _, hc, _ => by simp [PolyFunSpecialize.checkCloneOpt] at hc
  | some _, some _, none, _, _, ht => by simp [PolyFunSpecialize.checkTrapDeadArmsOpt] at ht
  | some c1, some c2, some c3, hCode, hc, ht => by
    unfold PolyFunSpecialize.checkCloneOpt at hc ⊢
    unfold PolyFunSpecialize.checkTrapDeadArmsOpt at ht
    exact hCode c1 c2 c3 (by simp only [Fir.Code.optSize]; omega) hc ht

private theorem checkCloneCode_trap_right (origOf : Array FunId) (c1 : Fir.Code) :
    PolyFunSpecialize.checkCloneCode origOf c1 .trap = true := by
  cases c1 <;> simp [PolyFunSpecialize.checkCloneCode]

private theorem checkCloneAlts_trans_matchAlts {origOf : Array FunId}
    {env : PolyFunSpecialize.CtorTrackEnv} {ck : CtorKey} :
    ∀ {matched : Bool} {alts1 alts2 alts3 : List Fir.Alt} {d1 d2 d3 : Option Fir.Code},
      (∀ (b1 b2 b3 : Fir.Code),
        b3.size < Fir.Code.altsSize alts3 + Fir.Code.optSize d3 + 1 →
        PolyFunSpecialize.checkCloneCode origOf b1 b2 = true →
        PolyFunSpecialize.checkTrapDeadArmsCode env b2 b3 = true →
        PolyFunSpecialize.checkCloneCode origOf b1 b3 = true) →
      PolyFunSpecialize.checkCloneAlts origOf alts1 alts2 = true →
      PolyFunSpecialize.checkCloneOpt origOf d1 d2 = true →
      PolyFunSpecialize.checkTrapDeadArmsMatchAlts env ck matched alts2 alts3 d2 d3 = true →
      PolyFunSpecialize.checkCloneAlts origOf alts1 alts3 = true ∧
      PolyFunSpecialize.checkCloneOpt origOf d1 d3 = true
  | _, [], [], [], none, none, none, _, _, _, _ =>
    ⟨by simp [PolyFunSpecialize.checkCloneAlts], by simp [PolyFunSpecialize.checkCloneOpt]⟩
  | _, [], [], [], none, none, some _, _, _, _, ht => by
    simp [PolyFunSpecialize.checkTrapDeadArmsMatchAlts] at ht
  | _, [], [], [], none, some _, _, _, _, hc, _ => by
    simp [PolyFunSpecialize.checkCloneOpt] at hc
  | _, [], [], [], some _, none, _, _, _, hc, _ => by
    simp [PolyFunSpecialize.checkCloneOpt] at hc
  | _, [], [], [], some _, some _, none, _, _, _, ht => by
    simp [PolyFunSpecialize.checkTrapDeadArmsMatchAlts] at ht
  | matched, [], [], [], some c1, some c2, some c3, hCode, _, hc, ht => by
    refine ⟨by simp [PolyFunSpecialize.checkCloneAlts], ?_⟩
    unfold PolyFunSpecialize.checkCloneOpt at hc ⊢
    unfold PolyFunSpecialize.checkTrapDeadArmsMatchAlts at ht
    simp only [Bool.or_eq_true, Bool.and_eq_true] at ht
    rcases ht with ⟨_, htrap⟩ | hrec
    · cases c3 with
      | trap => exact checkCloneCode_trap_right origOf c1
      | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ => cases htrap
    · exact hCode c1 c2 c3 (by simp only [Fir.Code.altsSize, Fir.Code.optSize]; omega) hc hrec
  | _, [], [], _ :: _, _, _, _, _, _, _, ht => by
    simp [PolyFunSpecialize.checkTrapDeadArmsMatchAlts] at ht
  | _, [], _ :: _, _, _, _, _, _, hc, _, _ => by
    simp [PolyFunSpecialize.checkCloneAlts] at hc
  | _, _ :: _, [], _, _, _, _, _, hc, _, _ => by
    simp [PolyFunSpecialize.checkCloneAlts] at hc
  | _, _ :: _, _ :: _, [], _, _, _, _, _, _, ht => by
    simp [PolyFunSpecialize.checkTrapDeadArmsMatchAlts] at ht
  | matched, .mk k1 b1 :: r1, .mk k2 b2 :: r2, .mk k3 b3 :: r3, d1, d2, d3, hCode, hca, hcd, ht => by
    unfold PolyFunSpecialize.checkCloneAlts at hca ⊢
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hca ⊢
    obtain ⟨⟨rfl, hb12⟩, hr12⟩ := hca
    unfold PolyFunSpecialize.checkTrapDeadArmsMatchAlts at ht
    split at ht
    · rename_i hk23
      obtain rfl := beq_iff_eq.mp hk23
      split at ht
      · simp only [Bool.and_eq_true] at ht
        obtain ⟨hb23, hr23⟩ := ht
        have hb13 := hCode b1 b2 b3 (by simp only [Fir.Code.altsSize]; omega) hb12 hb23
        obtain ⟨hr13, hd13⟩ := checkCloneAlts_trans_matchAlts
          (fun x1 x2 x3 hsz => hCode x1 x2 x3 (by simp only [Fir.Code.altsSize]; omega))
          hr12 hcd hr23
        exact ⟨⟨⟨rfl, hb13⟩, hr13⟩, hd13⟩
      · simp only [Bool.and_eq_true, Bool.or_eq_true] at ht
        obtain ⟨hb23, hr23⟩ := ht
        have hb13 : PolyFunSpecialize.checkCloneCode origOf b1 b3 = true := by
          rcases hb23 with htrap | hrec
          · cases b3 with
            | trap => exact checkCloneCode_trap_right origOf b1
            | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ => cases htrap
          · exact hCode b1 b2 b3 (by simp only [Fir.Code.altsSize]; omega) hb12 hrec
        obtain ⟨hr13, hd13⟩ := checkCloneAlts_trans_matchAlts
          (fun x1 x2 x3 hsz => hCode x1 x2 x3 (by simp only [Fir.Code.altsSize]; omega))
          hr12 hcd hr23
        exact ⟨⟨⟨rfl, hb13⟩, hr13⟩, hd13⟩
    · cases ht

private theorem checkCloneCode_trans_trap {origOf : Array FunId} :
    ∀ (env : PolyFunSpecialize.CtorTrackEnv) (c1 c2 c3 : Fir.Code),
      PolyFunSpecialize.checkCloneCode origOf c1 c2 = true →
      PolyFunSpecialize.checkTrapDeadArmsCode env c2 c3 = true →
      PolyFunSpecialize.checkCloneCode origOf c1 c3 = true
  | env, c1, c2, .bind y3 r3 k3, hc, ht => by
    cases c2 with
    | bind y2 r2 k2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨rfl, rfl⟩, hk23⟩ := ht
      cases c1 with
      | bind y1 r1 k1 =>
        unfold PolyFunSpecialize.checkCloneCode at hc ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
        obtain ⟨⟨rfl, hr12⟩, hk12⟩ := hc
        exact ⟨⟨rfl, hr12⟩, checkCloneCode_trans_trap _ k1 k2 k3 hk12 hk23⟩
      | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
        simp [PolyFunSpecialize.checkCloneCode] at hc
    | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | env, c1, c2, .jp j3 ps3 r3 b3 k3, hc, ht => by
    cases c2 with
    | jp j2 ps2 r2 b2 k2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      obtain ⟨⟨⟨rfl, rfl, rfl⟩, hb23⟩, hk23⟩ := ht
      cases c1 with
      | jp j1 ps1 r1 b1 k1 =>
        unfold PolyFunSpecialize.checkCloneCode at hc ⊢
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
        obtain ⟨⟨⟨rfl, rfl, rfl⟩, hb12⟩, hk12⟩ := hc
        exact ⟨⟨⟨rfl, rfl, rfl⟩, checkCloneCode_trans_trap _ b1 b2 b3 hb12 hb23⟩,
          checkCloneCode_trans_trap _ k1 k2 k3 hk12 hk23⟩
      | bind _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
        simp [PolyFunSpecialize.checkCloneCode] at hc
    | bind _ _ _ | jmp _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | _, c1, c2, .jmp j3 as3, hc, ht => by
    cases c2 with
    | jmp j2 as2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      simp only [decide_eq_true_eq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact hc
    | bind _ _ _ | jp _ _ _ _ _ | case _ _ _ | ret _ | tcall _ _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | env, c1, c2, .case x3 alts3 d3, hc, ht => by
    cases c2 with
    | case x2 alts2 d2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      split at ht
      · rename_i hx23
        obtain rfl := beq_iff_eq.mp hx23
        cases c1 with
        | case x1 alts1 d1 =>
          unfold PolyFunSpecialize.checkCloneCode at hc ⊢
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc ⊢
          obtain ⟨⟨rfl, hca12⟩, hcd12⟩ := hc
          cases htr : PolyFunSpecialize.trackGet env x1 with
          | none =>
            simp only [htr, Bool.and_eq_true] at ht
            obtain ⟨hta, htd⟩ := ht
            refine ⟨⟨rfl, ?_⟩, ?_⟩
            · exact checkCloneAlts_trans_trap
                (fun b1 b2 b3 hsz => checkCloneCode_trans_trap env b1 b2 b3) hca12 hta
            · exact checkCloneOpt_trans_trap
                (fun b1 b2 b3 hsz => checkCloneCode_trans_trap env b1 b2 b3) hcd12 htd
          | some ck =>
            simp only [htr] at ht
            obtain ⟨ha13, hd13⟩ := checkCloneAlts_trans_matchAlts
              (fun b1 b2 b3 hsz => checkCloneCode_trans_trap env b1 b2 b3) hca12 hcd12 ht
            exact ⟨⟨rfl, ha13⟩, hd13⟩
        | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
          simp [PolyFunSpecialize.checkCloneCode] at hc
      · cases ht
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | ret _ | tcall _ _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | _, c1, c2, .ret a3, hc, ht => by
    cases c2 with
    | ret a2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      simp only [decide_eq_true_eq] at ht
      subst ht
      exact hc
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | tcall _ _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | _, c1, c2, .tcall f3 as3, hc, ht => by
    cases c2 with
    | tcall f2 as2 =>
      unfold PolyFunSpecialize.checkTrapDeadArmsCode at ht
      simp only [decide_eq_true_eq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      exact hc
    | bind _ _ _ | jp _ _ _ _ _ | jmp _ _ | case _ _ _ | ret _ | trap =>
      simp [PolyFunSpecialize.checkTrapDeadArmsCode] at ht
  | _, c1, _, .trap, _, _ => checkCloneCode_trap_right origOf c1
termination_by _ _ _ c3 _ _ => c3.size
decreasing_by
  all_goals simp only [Fir.Code.size]; omega

/-- Composing a strict cloning certificate `checkCloneProgramExact P2 P2b origOf = true`
with a certified dead-arm trapping certificate `checkTrapDeadArmsProgram P2b P3 sum = true`
produces a valid backward clone certificate `checkCloneProgram P2 P3 origOf = true`. -/
theorem checkCloneProgram_of_exact_trapDeadArms {P2 P2b P3 : Program} {origOf : Array FunId}
    {sum : PolyFunSpecialize.ConstCtorSummary}
    (hClone : PolyFunSpecialize.checkCloneProgramExact P2 P2b origOf = true)
    (hTrap : PolyFunSpecialize.checkTrapDeadArmsProgram P2b P3 sum = true) :
    PolyFunSpecialize.checkCloneProgram P2 P3 origOf = true := by
  have hCloneBwd := PolyFunSpecialize.checkCloneProgramExact_implies_checkCloneProgram hClone
  obtain ⟨hK1, hC1, hE1, hExp1, hFuns1⟩ := PolyFunSpecialize.checkCloneProgram_spec hCloneBwd
  obtain ⟨hK2, hC2, hE2, _, _, _⟩ := PolyFunSpecialize.checkTrapDeadArmsProgram_spec hTrap
  have hall3 : ∀ pair ∈ P3.funs.toList,
      (match P2b.fun? pair.1 with
       | some fd => PolyFunSpecialize.checkTrapDeadArmsFun sum pair.1 fd pair.2
       | none => false) = true := by
    unfold PolyFunSpecialize.checkTrapDeadArmsProgram at hTrap
    simp only [Bool.and_eq_true, List.all_eq_true] at hTrap
    exact hTrap.1.2
  unfold PolyFunSpecialize.checkCloneProgram
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  refine ⟨⟨⟨?_, hC2.trans hC1, hE2.trans hE1⟩, hExp1⟩, fun pair hmem => ?_⟩
  · rw [hK2, hK1]; exact checkKnownEq_refl P2.known
  · rcases pair with ⟨f', fd3⟩
    have hTrapPair := hall3 (f', fd3) hmem
    cases hPf2b : P2b.fun? f' with
    | none => simp [hPf2b] at hTrapPair
    | some fd2b =>
      simp only [hPf2b] at hTrapPair
      obtain ⟨f, fd2, hOrig, hPf2, hCloneFun⟩ := hFuns1 f' fd2b hPf2b
      simp only [hOrig, hPf2]
      unfold PolyFunSpecialize.checkTrapDeadArmsFun at hTrapPair
      unfold PolyFunSpecialize.checkCloneFun at hCloneFun ⊢
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hTrapPair hCloneFun ⊢
      exact ⟨hCloneFun.1.trans hTrapPair.1,
        checkCloneCode_trans_trap _ fd2.body fd2b.body fd3.body hCloneFun.2 hTrapPair.2⟩

/-- Fuel erasure preserves the function-domain upper bound `∀ f fd, P.fun? f = some fd → f < P.size`. -/
theorem fuel_dom {P0 P1 : Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    (hdom0 : ∀ f fd, P0.fun? f = some fd → f < P0.size)
    (h : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1) :
    ∀ f fd, P1.fun? f = some fd → f < P1.size := by
  rcases h with rfl | h
  · exact hdom0
  · obtain ⟨_, _, _, hsz, hfun⟩ := FuelErase.eraseProgram?_spec h
    intro f fd1 hP1
    obtain ⟨fd0, hP0, _⟩ := hfun f fd1 hP1
    rw [hsz]
    exact hdom0 f fd0 hP0

/-- **Forward-complete certified 4-pass Fir chain (`FirChainExact`)**:
each stage is either the identity or accepted by its forward-complete certified checker:
1. Fuel erasure (`FuelErase.eraseProgram? ... false`), with original domain bound `dom0`;
2. Dead-field erasure (`DeadFieldErase.eraseProgram?`);
3. Polyvariant specialization: identity, strict cloning (`checkCloneProgramExact`), or
   strict cloning followed by certified dead-arm trapping (`checkTrapDeadArmsProgram`);
4. Fast-path/cold-path outlining (`SplitFastpath.checkSplitProgram`). -/
structure FirChainExact (P0 P1 P2 P3 P4 : Program) (plan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId) : Prop where
  dom0 : ∀ f fd, P0.fun? f = some fd → f < P0.size
  fuel : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1
  dead : P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2
  poly : P3 = P2 ∨
    PolyFunSpecialize.checkCloneProgramExact P2 P3 origOf = true ∨
    (∃ P2b sum, PolyFunSpecialize.checkCloneProgramExact P2 P2b origOf = true ∧
      PolyFunSpecialize.checkTrapDeadArmsProgram P2b P3 sum = true)
  split : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true

/-- Every forward-complete `FirChainExact` induces a backward `FirChain`. -/
theorem FirChainExact.toFirChain {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf where
  fuel := hc.fuel
  dead := hc.dead
  poly := by
    rcases hc.poly with h | h | ⟨P2b, sum, hClone, hTrap⟩
    · exact Or.inl h
    · exact Or.inr (PolyFunSpecialize.checkCloneProgramExact_implies_checkCloneProgram h)
    · exact Or.inr (checkCloneProgram_of_exact_trapDeadArms hClone hTrap)
  split := hc.split

/-- Export-list preservation across `FirChainExact`. -/
theorem FirChainExact.exports_eq {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf) :
    P4.exports = P0.exports :=
  firChain_exports_eq hc.toFirChain

/-- Construct a `FirChainExact` directly when stage 2 passed `DeadFieldErase.eraseProgramDeadFree?`. -/
theorem FirChainExact.of_deadFree {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hdom0 : ∀ f fd, P0.fun? f = some fd → f < P0.size)
    (hfuel : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1)
    (hdead : P2 = P1 ∨ DeadFieldErase.eraseProgramDeadFree? P1 isDead = some P2)
    (hpoly : P3 = P2 ∨
      PolyFunSpecialize.checkCloneProgramExact P2 P3 origOf = true ∨
      (∃ P2b sum, PolyFunSpecialize.checkCloneProgramExact P2 P2b origOf = true ∧
        PolyFunSpecialize.checkTrapDeadArmsProgram P2b P3 sum = true))
    (hsplit : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true) :
    FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf where
  dom0 := hdom0
  fuel := hfuel
  dead := hdead.imp id fun h => (DeadFieldErase.eraseProgramDeadFree?_spec h).2
  poly := hpoly
  split := hsplit

/-! #### Per-stage forward steps -/

theorem fuel_step_fwd {P0 P1 : Program} {plan : FuelErase.FuelPlan} {minFuel : Nat}
    (hdom0 : ∀ f fd, P0.fun? f = some fd → f < P0.size)
    (h : P1 = P0 ∨ FuelErase.eraseProgram? P0 plan minFuel false = some P1)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    {vs : List Val} {v : Val} (heval : evalCall P0 k f vs = .ok v) :
    evalCall P1 k f vs = .ok v := by
  rcases h with h | h
  · rw [h]; exact heval
  · exact FuelErase.evalCall_fuelErase_exact_fwd h hdom0 hk hplan heval

theorem dead_step_fwd {P1 P2 : Program} {isDead : CtorKey → Nat → Bool}
    (hdom1 : ∀ f fd, P1.fun? f = some fd → f < P1.size)
    (h : P2 = P1 ∨ DeadFieldErase.eraseProgram? P1 isDead = some P2)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} (heval : evalCall P1 k f vs = .ok v) :
    ∃ v2, evalCall P2 k f vs = .ok v2 ∧ DeadFieldErase.ValRel isDead v2 v := by
  rcases h with h | h
  · rw [h]
    exact ⟨v, heval, DeadFieldErase.ValRel.refl isDead v⟩
  · exact DeadFieldErase.evalCall_deadFieldErase_fwd h hdom1 (DeadFieldErase.ValListRel.refl isDead vs) heval

theorem poly_step_exact_fwd {P2 P3 : Program} {origOf : Array FunId}
    (h : P3 = P2 ∨
      PolyFunSpecialize.checkCloneProgramExact P2 P3 origOf = true ∨
      (∃ P2b sum, PolyFunSpecialize.checkCloneProgramExact P2 P2b origOf = true ∧
        PolyFunSpecialize.checkTrapDeadArmsProgram P2b P3 sum = true))
    {k : Nat} {f : FunId} (hexp : f ∈ P2.exports) {vs : List Val} {v : Val}
    (heval : evalCall P2 k f vs = .ok v) :
    evalCall P3 k f vs = .ok v := by
  rcases h with h | h | ⟨P2b, sum, hClone, hTrap⟩
  · rw [h]; exact heval
  · exact (PolyFunSpecialize.evalCall_polyFunSpecialize_export_iff h hexp).mpr heval
  · have h2b := (PolyFunSpecialize.evalCall_polyFunSpecialize_export_iff hClone hexp).mpr heval
    have hexp2b : f ∈ P2b.exports := by
      rw [(PolyFunSpecialize.checkCloneProgramExact_spec hClone).2.2.1]; exact hexp
    exact PolyFunSpecialize.evalCall_trapDeadArms_export_fwd hTrap hexp2b h2b

theorem split_step_fwd {P3 P4 : Program}
    (h : P4 = P3 ∨ SplitFastpath.checkSplitProgram P3 P4 = true)
    {k : Nat} {f : FunId} {vs : List Val} {v : Val} (heval : evalCall P3 k f vs = .ok v) :
    evalCall P4 k f vs = .ok v := by
  rcases h with h | h
  · rw [h]; exact heval
  · exact SplitFastpath.evalCall_splitFastpath_fwd h heval

/-! #### Composed whole-chain forward simulation -/

/-- **Composed Fir-pass forward simulation (`S3-2`/`S3-3`/`S3-6`/`S3-9`):**
for any `FirChainExact` chain, clock `k ≤ minFuel`, non-erased export `f ∈ P0.exports`,
and any successful evaluation `evalCall P0 k f vs = .ok v` of the original program `P0`,
the final program `P4` evaluates `f vs` at the same clock `k` to a `ValRel`-related value `v'`. -/
theorem evalCall_firChain_fwd {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {v : Val}
    (heval : evalCall P0 k f vs = .ok v) :
    ∃ v', evalCall P4 k f vs = .ok v' ∧ DeadFieldErase.ValRel isDead v' v := by
  have h1 := fuel_step_fwd hc.dom0 hc.fuel hk hplan heval
  obtain ⟨v2, h2, hrel⟩ := dead_step_fwd (fuel_dom hc.dom0 hc.fuel) hc.dead h1
  have hexp2 : f ∈ P2.exports := by
    rw [dead_exports hc.dead, fuel_exports hc.fuel]; exact hexp
  have h3 := poly_step_exact_fwd hc.poly hexp2 h2
  exact ⟨v2, split_step_fwd hc.split h3, hrel⟩

/-- Exact whole-chain forward simulation on literal results. -/
theorem evalCall_firChain_fwd_lit {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {l : Lam.Lit}
    (heval : evalCall P0 k f vs = .ok (.lit l)) :
    evalCall P4 k f vs = .ok (.lit l) := by
  obtain ⟨v', hv', hrel⟩ := evalCall_firChain_fwd hc hk hplan hexp heval
  rwa [hrel.eq_of_lit_right] at hv'

/-- Exact whole-chain forward simulation on nullary-constructor results (e.g. `Bool`). -/
theorem evalCall_firChain_fwd_nullary {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {c : Fir.CtorInfo}
    (heval : evalCall P0 k f vs = .ok (.ctor c [])) :
    evalCall P4 k f vs = .ok (.ctor c []) := by
  obtain ⟨v', hv', hrel⟩ := evalCall_firChain_fwd hc hk hplan hexp heval
  rwa [hrel.eq_of_nullary_right] at hv'

/-- **Exact whole-chain forward simulation on structured returns under `exportsDeadFree`:**
gives exact equality `evalCall P4 k f vs = .ok v` (preserving `Fir.obsV` identically on
arbitrary structured constructor returns). -/
theorem evalCall_firChain_fwd_eq_of_deadFree {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val}
    (heval : evalCall P0 k f vs = .ok v) :
    evalCall P4 k f vs = .ok v := by
  have h1 := fuel_step_fwd hc.dom0 hc.fuel hk hplan heval
  have hexp1 : f ∈ P1.exports := by rw [fuel_exports hc.fuel]; exact hexp
  have h2 : evalCall P2 k f vs = .ok v := by
    rcases hdf with hEq | hDF
    · rw [hEq]; exact h1
    · have hndV := DeadFieldErase.evalCall_noDeadFields_of_exportsDeadFree hDF hexp1 hnd h1
      obtain ⟨v2, hv2, hrel⟩ := dead_step_fwd (fuel_dom hc.dom0 hc.fuel) hc.dead h1
      rwa [DeadFieldErase.valRel_eq_of_noDeadFields hrel hndV] at hv2
  have hexp2 : f ∈ P2.exports := by rw [dead_exports hc.dead]; exact hexp1
  have h3 := poly_step_exact_fwd hc.poly hexp2 h2
  exact split_step_fwd hc.split h3

/-- **Whole-chain exact bidirectional operational equivalence on structured returns:**
for any `FirChainExact` chain with dead-free exports, clock `k ≤ minFuel`, non-erased export
`f ∈ P0.exports`, and dead-free arguments `vs`, `P4` and `P0` agree identically on all
successful evaluations `evalCall P4 k f vs = .ok v ↔ evalCall P0 k f vs = .ok v`. -/
theorem evalCall_firChain_ok_iff_of_deadFree {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val} :
    evalCall P4 k f vs = .ok v ↔ evalCall P0 k f vs = .ok v :=
  ⟨evalCall_firChain_bwd_eq_of_deadFree hc.toFirChain hdf hk hplan hexp hnd,
   evalCall_firChain_fwd_eq_of_deadFree hc hdf hk hplan hexp hnd⟩

/-- **Unbounded-clock whole-chain forward simulation (`S3-2` trap-only fuel erasure):**
when fuel erasure is identity or certified by `FuelErase.eraseProgramTrapOnly?`, forward
simulation holds at **arbitrary** clocks `k : Nat` (no `k ≤ minFuel` bound). -/
theorem evalCall_firChain_fwd_unbounded {P0 P1 P2 P3 P4 : Program} {plan : FuelErase.FuelPlan}
    {minFuel : Nat} {isDead : CtorKey → Nat → Bool} {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (htrap : P1 = P0 ∨ FuelErase.eraseProgramTrapOnly? P0 plan minFuel = some P1)
    {k : Nat} {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val} {v : Val}
    (heval : evalCall P0 k f vs = .ok v) :
    ∃ v', evalCall P4 k f vs = .ok v' ∧ DeadFieldErase.ValRel isDead v' v := by
  have h1 : evalCall P1 k f vs = .ok v := by
    rcases htrap with hEq | hT
    · rw [hEq]; exact heval
    · exact FuelErase.evalCall_fuelErase_fwd_unbounded hT hc.dom0 hplan heval
  obtain ⟨v2, h2, hrel⟩ := dead_step_fwd (fuel_dom hc.dom0 hc.fuel) hc.dead h1
  have hexp2 : f ∈ P2.exports := by
    rw [dead_exports hc.dead, fuel_exports hc.fuel]; exact hexp
  have h3 := poly_step_exact_fwd hc.poly hexp2 h2
  exact ⟨v2, split_step_fwd hc.split h3, hrel⟩

/-- Unbounded-clock exact structured forward simulation under `eraseProgramTrapOnly?` and
`exportsDeadFree`. -/
theorem evalCall_firChain_fwd_unbounded_eq_of_deadFree {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    (htrap : P1 = P0 ∨ FuelErase.eraseProgramTrapOnly? P0 plan minFuel = some P1)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs) {v : Val}
    (heval : evalCall P0 k f vs = .ok v) :
    evalCall P4 k f vs = .ok v := by
  have h1 : evalCall P1 k f vs = .ok v := by
    rcases htrap with hEq | hT
    · rw [hEq]; exact heval
    · exact FuelErase.evalCall_fuelErase_fwd_unbounded hT hc.dom0 hplan heval
  have hexp1 : f ∈ P1.exports := by rw [fuel_exports hc.fuel]; exact hexp
  have h2 : evalCall P2 k f vs = .ok v := by
    rcases hdf with hEq | hDF
    · rw [hEq]; exact h1
    · have hndV := DeadFieldErase.evalCall_noDeadFields_of_exportsDeadFree hDF hexp1 hnd h1
      obtain ⟨v2, hv2, hrel⟩ := dead_step_fwd (fuel_dom hc.dom0 hc.fuel) hc.dead h1
      rwa [DeadFieldErase.valRel_eq_of_noDeadFields hrel hndV] at hv2
  have hexp2 : f ∈ P2.exports := by rw [dead_exports hc.dead]; exact hexp1
  have h3 := poly_step_exact_fwd hc.poly hexp2 h2
  exact split_step_fwd hc.split h3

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

/-! ### Certified Fold Pre-Passes (`GuessLower.foldOversizedNatCmpPure` & `foldWord64`) & `FirChainWithFold` -/

section FoldStages

open IxCC.Fir (Arg Rhs Code Alt Env JEntry eval evalAlts evalArgs evalRhs lookupJ jumpTo jweight)
open IxCC.Fir.Shape (ShapeCert FunShapes ValOk ValsOk EnvOk CodeOk Checked arrEnc)
open IxCC.AiurBackend.Lower (natLimit)

/-- Decidable check that argument `a` references only variables in `bound`. -/
def argVarsScoped (bound : List Fir.Var) : Arg → Bool
  | .var x => bound.contains x
  | .lit _ | .erased => true

/-- Decidable check that RHS `r` references only variables in `bound`. -/
def rhsVarsScoped (bound : List Fir.Var) : Rhs → Bool
  | .arg a => argVarsScoped bound a
  | .ctor _ as | .prim _ as | .call _ as => as.all (argVarsScoped bound)
  | .proj x _ _ => bound.contains x

mutual

/-- Decidable check that `c` references only variables in `bound`. -/
def codeVarsScoped (bound : List Fir.Var) : Code → Bool
  | .bind x r k => rhsVarsScoped bound r && codeVarsScoped (x :: bound) k
  | .jp _ ps _ b k => codeVarsScoped (ps ++ bound) b && codeVarsScoped bound k
  | .jmp _ as | .tcall _ as => as.all (argVarsScoped bound)
  | .case x alts d => bound.contains x && altsVarsScoped bound alts && optVarsScoped bound d
  | .ret a => argVarsScoped bound a
  | .trap => true
termination_by c => c.size
decreasing_by
  all_goals simp only [Code.size]; omega

def altsVarsScoped (bound : List Fir.Var) : List Alt → Bool
  | [] => true
  | .mk _ b :: rest => codeVarsScoped bound b && altsVarsScoped bound rest
termination_by alts => Code.altsSize alts + 1
decreasing_by
  all_goals simp only [Code.altsSize]
  all_goals have := Code.size_pos b; omega

def optVarsScoped (bound : List Fir.Var) : Option Code → Bool
  | none => true
  | some c => codeVarsScoped bound c
termination_by d => Code.optSize d + 1
decreasing_by
  simp only [Code.optSize]; omega

end

/-- Decidable whole-program variable-scoping check: every variable read in any function
body is bound by a parameter, `bind`, or enclosing `jp`. -/
def progVarsScoped (P : Program) : Bool :=
  P.funs.toList.all fun (_, fd) => codeVarsScoped (fd.params.map Prod.fst) fd.body

theorem foldOversizedNatCmpPure_exports (P : Program) (cert : ShapeCert) :
    (GuessLower.foldOversizedNatCmpPure P cert).exports = P.exports := rfl

theorem foldOversizedNatCmpPure_known (P : Program) (cert : ShapeCert) :
    (GuessLower.foldOversizedNatCmpPure P cert).known = P.known := rfl

theorem foldOversizedNatCmpPure_ctors (P : Program) (cert : ShapeCert) :
    (GuessLower.foldOversizedNatCmpPure P cert).ctors = P.ctors := rfl

theorem foldWord64_exports (P : Program) (cert : ShapeCert) :
    (GuessLower.foldWord64 P cert).exports = P.exports := rfl

theorem foldWord64_known (P : Program) (cert : ShapeCert) :
    (GuessLower.foldWord64 P cert).known = P.known := rfl

theorem foldWord64_ctors (P : Program) (cert : ShapeCert) :
    (GuessLower.foldWord64 P cert).ctors = P.ctors := rfl

private theorem mem_funList_fun? {P : Program} {g : FunId} {gd : Fir.Fun}
    (h : (g, gd) ∈ P.funList) : P.fun? g = some gd := by
  simp only [Fir.Program.funList, List.mem_filterMap, List.mem_range] at h
  obtain ⟨i, _, hi⟩ := h
  cases hPi : P.fun? i with
  | none => simp [hPi] at hi
  | some fd =>
    simp only [hPi, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hi
    obtain ⟨rfl, rfl⟩ := hi
    exact hPi

private theorem foldl_insert_get? (P : Program) (tr : FunId → Code → Code) :
    ∀ (xs : List (FunId × Fir.Fun)) (acc : Src.NatMap Fir.Fun),
      (∀ g gd, (g, gd) ∈ xs → P.fun? g = some gd) →
      (∀ g, acc.get? g = P.fun? g ∨
        ∃ gd, P.fun? g = some gd ∧ acc.get? g = some { gd with body := tr g gd.body }) →
      ∀ f,
        (xs.foldl (init := acc) fun a (fid, fd) =>
          a.insert fid { fd with body := tr fid fd.body }).get? f = P.fun? f ∨
        ∃ fd, P.fun? f = some fd ∧
          (xs.foldl (init := acc) fun a (fid, fd) =>
            a.insert fid { fd with body := tr fid fd.body }).get? f =
            some { fd with body := tr f fd.body }
  | [], acc, _, hacc, f => hacc f
  | (g, gd) :: rest, acc, hxs, hacc, f => by
    simp only [List.foldl_cons]
    apply foldl_insert_get? P tr rest _ (fun h hd hmem => hxs h hd (List.mem_cons_of_mem _ hmem))
    intro h
    rw [Src.NatMap.get?_insert]
    by_cases hhg : h = g
    · subst hhg
      simp only [↓reduceIte]
      exact Or.inr ⟨gd, hxs h gd List.mem_cons_self, rfl⟩
    · simp only [hhg, ↓reduceIte]
      exact hacc h

private theorem foldOversizedNatCmpPure_fun? (P : Program) (cert : ShapeCert) (f : FunId) :
    (GuessLower.foldOversizedNatCmpPure P cert).fun? f = P.fun? f ∨
    ∃ fd, P.fun? f = some fd ∧
      (GuessLower.foldOversizedNatCmpPure P cert).fun? f =
        some { fd with body := GuessLower.foldOversizedNatCmpPureCode P (cert.fn f) fd.body } := by
  unfold GuessLower.foldOversizedNatCmpPure GuessLower.foldOversizedNatCmp
  simp only [Bool.false_eq_true, ↓reduceIte, Fir.Program.fun?]
  exact foldl_insert_get? P (fun fid => GuessLower.foldOversizedNatCmpPureCode P (cert.fn fid))
    P.funList P.funs (fun _ _ h => mem_funList_fun? h) (fun _ => Or.inl rfl) f

private theorem foldWord64_fun? (P : Program) (cert : ShapeCert) (f : FunId) :
    (GuessLower.foldWord64 P cert).fun? f = P.fun? f ∨
    ∃ fd, P.fun? f = some fd ∧
      (GuessLower.foldWord64 P cert).fun? f =
        some { fd with body := GuessLower.foldWord64Code (cert.fn f) fd.body } := by
  unfold GuessLower.foldWord64
  simp only [Fir.Program.fun?]
  exact foldl_insert_get? P (fun fid => GuessLower.foldWord64Code (cert.fn fid))
    P.funList P.funs (fun _ _ h => mem_funList_fun? h) (fun _ => Or.inl rfl) f

private theorem evalCall_shapeSound {P : Program} {cert : ShapeCert}
    (hchk : Checked P cert) {k : Nat} {g : FunId} {vs : List Val} {rv : Val}
    (hvs : ValsOk cert arrEnc (cert.fn g).params vs)
    (hcall : evalCall P k g vs = .ok rv) :
    ValOk cert arrEnc (cert.fn g).ret rv :=
  Fir.Proof.Shape.callSound hchk
    (fun _ _ _ _ _ _ hρ hc he => Fir.Proof.Shape.evalSound hchk hρ .nil hc he) hvs hcall

private def EnvBound (bound : List Fir.Var) (ρ : Env) : Prop :=
  ∀ x ∈ bound, ∃ v, ρ.get? x = some v

private theorem EnvBound.insert {bound : List Fir.Var} {ρ : Env}
    (h : EnvBound bound ρ) (x : Fir.Var) (v : Val) :
    EnvBound (x :: bound) (ρ.insert x v) := by
  intro y hy
  rw [Src.NatMap.get?_insert]
  by_cases hyx : y = x
  · subst hyx; exact ⟨v, by simp⟩
  · simp only [hyx, ↓reduceIte]
    rcases List.mem_cons.mp hy with rfl | hmem
    · exact absurd rfl hyx
    · exact h y hmem

private theorem EnvBound.bindAll :
    ∀ {bound ps : List Fir.Var} {vs : List Val} {ρ : Env},
      EnvBound bound ρ → vs.length = ps.length →
      EnvBound (ps ++ bound) (Fir.bindAll ρ ps vs)
  | _, [], [], _, h, _ => h
  | _, [], _ :: _, _, _, hlen => by simp at hlen
  | _, _ :: _, [], _, _, hlen => by simp at hlen
  | bound, p :: ps, v :: vs, ρ, h, hlen => by
    have h1 := EnvBound.bindAll (h.insert p v) (by simpa using hlen)
    intro x hx
    apply h1 x
    simp only [List.mem_append, List.mem_cons] at hx ⊢
    rcases hx with (rfl | hps) | hb
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl hps
    · exact Or.inr (Or.inr hb)

private theorem boolCtorInfo?_spec {P : Program} {b : Bool} {cInfo : Fir.CtorInfo}
    (h : GuessLower.boolCtorInfo? P b = some cInfo) :
    Fir.boolVal P b = some (.ctor cInfo []) ∧ cInfo.arity = 0 := by
  unfold GuessLower.boolCtorInfo? at h
  cases b with
  | true =>
    simp only [↓reduceIte, bind, Option.bind] at h
    cases hk : P.known.boolTrue with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases hi : P.ctorInfo? k with
      | none => simp [hi] at h
      | some info =>
        simp only [hi] at h
        split at h
        · rename_i har
          simp only [Option.some.injEq] at h; subst h
          exact ⟨by simp [Fir.boolVal, hk, hi], beq_iff_eq.mp har⟩
        · cases h
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, bind, Option.bind] at h
    cases hk : P.known.boolFalse with
    | none => simp [hk] at h
    | some k =>
      simp only [hk] at h
      cases hi : P.ctorInfo? k with
      | none => simp [hi] at h
      | some info =>
        simp only [hi] at h
        split at h
        · rename_i har
          simp only [Option.some.injEq] at h; subst h
          exact ⟨by simp [Fir.boolVal, hk, hi], beq_iff_eq.mp har⟩
        · cases h

private theorem smallNatArg_eval_scoped {cert : ShapeCert} {fsh : FunShapes}
    {bound : List Fir.Var} {ρ : Env} {a : Arg}
    (hEnv : EnvOk cert arrEnc fsh ρ) (hBnd : EnvBound bound ρ)
    (hSc : argVarsScoped bound a = true)
    (hSmall : GuessLower.isSmallNatArg fsh a = true) :
    ∃ n : Nat, n < natLimit ∧ a.eval ρ = some (.lit (.nat n)) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [GuessLower.isSmallNatArg, decide_eq_true_eq] at hSmall
      exact ⟨n, hSmall, rfl⟩
    | str _ => simp [GuessLower.isSmallNatArg] at hSmall
  | var x =>
    simp only [argVarsScoped, List.contains_iff_mem] at hSc
    simp only [GuessLower.isSmallNatArg] at hSmall
    obtain ⟨v, hget⟩ := hBnd x hSc
    obtain ⟨n, hlt, rfl⟩ := GuessLower.envOk_isSmallNatShape hEnv hSmall hget
    exact ⟨n, hlt, hget⟩
  | erased => simp [GuessLower.isSmallNatArg] at hSmall

private theorem evalRhs_foldOversizedNatCmpRhs_scoped {P : Program} {cert : ShapeCert}
    {fsh : FunShapes} {bound : List Fir.Var} {ρ : Env} {r : Rhs}
    (hEnv : EnvOk cert arrEnc fsh ρ) (hBnd : EnvBound bound ρ)
    (hSc : rhsVarsScoped bound r = true) :
    evalRhs P ρ (GuessLower.foldOversizedNatCmpRhs P fsh r) = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | prim op as =>
    rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
    · rfl
    · rfl
    · simp only [rhsVarsScoped, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at hSc
      obtain ⟨hScA, hScB⟩ := hSc
      unfold GuessLower.foldOversizedNatCmpRhs
      dsimp only
      split
      · rename_i cInfo hBind
        obtain ⟨bval, hFold, hci⟩ := Option.bind_eq_some_iff.mp hBind
        obtain ⟨hbv, har⟩ := boolCtorInfo?_spec hci
        have hLit : ∀ m : Nat, (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := fun _ => rfl
        have hFinish : ∀ (op0 : Lam.Prim) (a0 b0 : Arg) (n1 n2 : Nat),
            a0.eval ρ = some (.lit (.nat n1)) →
            b0.eval ρ = some (.lit (.nat n2)) →
            Lam.Prim.sem op0 [n1, n2] = some (Src.PrimResult.bool bval) →
            evalRhs P ρ (.ctor cInfo []) = evalRhs P ρ (.prim op0 [a0, b0]) := by
          intro op0 a0 b0 n1 n2 ha hb hsem
          simp only [evalRhs, evalArgs, ha, hb, har, List.length_nil, ↓reduceIte, Fir.primResult,
            Fir.natArgs, Option.map_some, hsem, hbv, Sem.Result.ofOption]
        split at hFold
        · rename_i m
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, ha⟩ := smallNatArg_eval_scoped hEnv hBnd hScA hc.2
            exact hFinish .natBlt a (.lit (.nat m)) n m ha (hLit m) (by
              show some (Src.PrimResult.bool (decide (n < m))) = some (Src.PrimResult.bool true)
              rw [decide_eq_true (by omega)])
          · cases hFold
        · rename_i m
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, ha⟩ := smallNatArg_eval_scoped hEnv hBnd hScA hc.2
            exact hFinish .natBle a (.lit (.nat m)) n m ha (hLit m) (by
              show some (Src.PrimResult.bool (decide (n ≤ m))) = some (Src.PrimResult.bool true)
              rw [decide_eq_true (by omega)])
          · cases hFold
        · rename_i m _
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, hb⟩ := smallNatArg_eval_scoped hEnv hBnd hScB hc.2
            exact hFinish .natBlt (.lit (.nat m)) b m n (hLit m) hb (by
              show some (Src.PrimResult.bool (decide (m < n))) = some (Src.PrimResult.bool false)
              rw [decide_eq_false (by omega)])
          · cases hFold
        · rename_i m _
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, hb⟩ := smallNatArg_eval_scoped hEnv hBnd hScB hc.2
            exact hFinish .natBle (.lit (.nat m)) b m n (hLit m) hb (by
              show some (Src.PrimResult.bool (decide (m ≤ n))) = some (Src.PrimResult.bool false)
              rw [decide_eq_false (by omega)])
          · cases hFold
        · rename_i m
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, ha⟩ := smallNatArg_eval_scoped hEnv hBnd hScA hc.2
            exact hFinish .natBeq a (.lit (.nat m)) n m ha (hLit m) (by
              show some (Src.PrimResult.bool (n == m)) = some (Src.PrimResult.bool false)
              rw [beq_false_of_ne (by omega)])
          · cases hFold
        · rename_i m _
          split at hFold
          · rename_i hc
            simp only [Option.some.injEq] at hFold; subst hFold
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
            obtain ⟨n, hn, hb⟩ := smallNatArg_eval_scoped hEnv hBnd hScB hc.2
            exact hFinish .natBeq (.lit (.nat m)) b m n (hLit m) hb (by
              show some (Src.PrimResult.bool (m == n)) = some (Src.PrimResult.bool false)
              rw [beq_false_of_ne (by omega)])
          · cases hFold
        · cases hFold
      · rfl
    · rfl

private inductive JStackFoldPure (P : Program) (fsh : FunShapes) :
    List JEntry → List JEntry → Prop where
  | nil : JStackFoldPure P fsh [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {bnd : List Fir.Var} {doFold : Bool}
      (hid : e'.id = e.id) (hch : e'.charged = e.charged) (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec) (henv : e'.env = e.env)
      (hbnd : EnvBound bnd e.env) (hsc : codeVarsScoped (e.params ++ bnd) e.body = true)
      (hbody : e'.body = if doFold = true then GuessLower.foldOversizedNatCmpPureCode P fsh e.body else e.body)
      (hrest : JStackFoldPure P fsh J' J) :
      JStackFoldPure P fsh (e' :: J') (e :: J)

private theorem lookupJ_foldPure {P : Program} {fsh : FunShapes} {j : Fir.JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackFoldPure P fsh J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest' bnd doFold,
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        EnvBound bnd e.env ∧ codeVarsScoped (e.params ++ bnd) e.body = true ∧
        e'.body = (if doFold = true then GuessLower.foldOversizedNatCmpPureCode P fsh e.body else e.body) ∧
        JStackFoldPure P fsh rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbnd hsc hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', _, _, rfl, hid, hch, hps, hrec, henv, hbnd, hsc, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_foldPure hrest h

private theorem lookupJ_foldPure_none {P : Program} {fsh : FunShapes} {j : Fir.JoinId} :
    ∀ {J' J : List JEntry},
      JStackFoldPure P fsh J' J →
      lookupJ j J = none → lookupJ j J' = none
  | [], [], .nil, _ => rfl
  | e' :: J', e :: J, .cons hid _ _ _ _ _ _ _ hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_foldPure_none hrest h

private theorem foldOversizedNatCmpPure_aux (P : Program) (cert : ShapeCert)
    (hchk : Checked P cert) (hscoped : progVarsScoped P = true) :
    let P' := GuessLower.foldOversizedNatCmpPure P cert
    ∀ k,
      (∀ f vs, ValsOk cert arrEnc (cert.fn f).params vs → evalCall P' k f vs = evalCall P k f vs) ∧
      (∀ (w : Nat) (fsh fsc : FunShapes) (bnd : List Fir.Var) (doFold : Bool)
         (ρ : Env) (J' J : List JEntry) (c : Code),
        c.size + jweight J ≤ w →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ → EnvBound bnd ρ →
        JStackRefines P cert arrEnc fsh J → JStackFoldPure P fsh J' J →
        CodeOk P cert fsc c → codeVarsScoped bnd c = true →
        eval P' k ρ J' (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh c else c) =
          eval P k ρ J c) := by
  intro P' k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCall : ∀ f vs, ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall P' k f vs = evalCall P k f vs := by
      intro f vs hvs
      rw [Fir.evalCall_eq, Fir.evalCall_eq]
      rcases foldOversizedNatCmpPure_fun? P cert f with hSame | ⟨fd, hPf, hPf'⟩
      · rw [hSame]
        cases hPf : P.fun? f with
        | none => rfl
        | some fd =>
          simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun]
          split
          · rename_i hlen
            cases k with
            | zero => rfl
            | succ k' =>
              simp only [Sem.later]
              obtain ⟨hParamsOk, hBodyOk⟩ := hchk.funs f fd hPf
              have hSc : codeVarsScoped (fd.params.map Prod.fst) fd.body = true :=
                List.all_eq_true.mp hscoped (f, fd) (IxCC.Src.NatMap.mem_toList hPf)
              have hEnvOk := Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
                (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hParamsOk hvs
              have hEnvBnd : EnvBound (fd.params.map Prod.fst)
                  (Fir.bindAll .leaf (fd.params.map Prod.fst) vs) := by
                have := EnvBound.bindAll (bound := []) (ps := fd.params.map Prod.fst)
                  (vs := vs) (ρ := .leaf) (fun _ h => by cases h) (by simpa using hlen)
                simpa using this
              exact (ihk k' (Nat.lt_succ_self k')).2 _ (cert.fn f) (cert.fn f) (fd.params.map Prod.fst) false
                _ [] [] fd.body (Nat.le_refl _) (ShapesRefine.refl _) hEnvOk hEnvBnd .nil .nil hBodyOk hSc
          · rfl
      · rw [hPf, hPf']
        simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun]
        split
        · rename_i hlen
          cases k with
          | zero => rfl
          | succ k' =>
            simp only [Sem.later]
            obtain ⟨hParamsOk, hBodyOk⟩ := hchk.funs f fd hPf
            have hSc : codeVarsScoped (fd.params.map Prod.fst) fd.body = true :=
              List.all_eq_true.mp hscoped (f, fd) (IxCC.Src.NatMap.mem_toList hPf)
            have hEnvOk := Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
              (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hParamsOk hvs
            have hEnvBnd : EnvBound (fd.params.map Prod.fst)
                (Fir.bindAll .leaf (fd.params.map Prod.fst) vs) := by
              have := EnvBound.bindAll (bound := []) (ps := fd.params.map Prod.fst)
                (vs := vs) (ρ := .leaf) (fun _ h => by cases h) (by simpa using hlen)
              simpa using this
            exact (ihk k' (Nat.lt_succ_self k')).2 _ (cert.fn f) (cert.fn f) (fd.params.map Prod.fst) true
              _ [] [] fd.body (Nat.le_refl _) (ShapesRefine.refl _) hEnvOk hEnvBnd .nil .nil hBodyOk hSc
        · rfl
    refine ⟨hCall, ?_⟩
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro fsh fsc bnd doFold ρ J' J c hle hR hEnv hBnd hJOk hJF hc hSc
      cases c with
      | trap =>
        cases doFold <;> simp [GuessLower.foldOversizedNatCmpPureCode, Fir.eval_trap]
      | ret a =>
        cases doFold <;> simp [GuessLower.foldOversizedNatCmpPureCode, Fir.eval_ret]
      | tcall g as =>
        cases hc with
        | tcall hargs _ =>
          have hT : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh (.tcall g as)
              else .tcall g as) = .tcall g as := by
            cases doFold <;> rfl
          rw [hT, Fir.eval_tcall, Fir.eval_tcall]
          cases has : evalArgs ρ as with
          | none => rfl
          | some vs =>
            simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
            exact hCall g vs (Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has)
      | bind x r rest =>
        cases hc with
        | bind hRhsOk hRestOk =>
          unfold codeVarsScoped at hSc
          simp only [Bool.and_eq_true] at hSc
          obtain ⟨hScR, hScRest⟩ := hSc
          have hlt : rest.size + jweight J < w := by simp only [Code.size] at hle; omega
          have hStep : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh (.bind x r rest)
              else .bind x r rest) =
              .bind x (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh r else r)
                (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh rest else rest) := by
            cases doFold <;> rfl
          rw [hStep]
          by_cases hcall : ∃ g as, r = .call g as
          · obtain ⟨g, as, rfl⟩ := hcall
            have hrCall : (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh (.call g as)
                else .call g as) = .call g as := by cases doFold <;> rfl
            rw [hrCall, Fir.eval_bindCall, Fir.eval_bindCall]
            cases has : evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hRhsOk
              have hVsOk := Fir.Proof.Shape.argsSound hEnv _ _ _ hArgsOk has
              rw [hCall g vs hVsOk]
              cases hRes : evalCall P k g vs with
              | ok val =>
                simp only [Sem.Result.bind_ok]
                have hValOk := hRetImp val (evalCall_shapeSound hchk hVsOk hRes)
                exact ihw _ hlt fsh fsc (x :: bnd) doFold (ρ.insert x val) J' J rest (Nat.le_refl _) hR
                  (Fir.Proof.Shape.envOk_insert hEnv hValOk) (hBnd.insert x val)
                  hJOk hJF hRestOk hScRest
              | timeout | resource _ | trap | stuck => rfl
          · have hnc : ∀ g as, r ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
            have hNotCall' : ∀ g as,
                (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh r else r) ≠ .call g as := by
              cases doFold with
              | false => exact hnc
              | true =>
                intro g as h
                unfold GuessLower.foldOversizedNatCmpRhs at h
                cases r with
                | call g' as' => exact hnc g' as' rfl
                | arg _ | ctor _ _ | proj _ _ _ => cases h
                | prim op ps =>
                  rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
                  · cases h
                  · cases h
                  · dsimp only at h
                    have hneCall : ∀ o : Option Fir.CtorInfo,
                        (match o with | some cInfo => Rhs.ctor cInfo [] | none => Rhs.prim op [a, b]) ≠
                          .call g as := by
                      intro o; cases o <;> intro h0 <;> cases h0
                    exact hneCall _ h
                  · cases h
            rw [Fir.eval_bindRhs P' k ρ J' x _ _ hNotCall',
                Fir.eval_bindRhs P k ρ J x r rest hnc]
            have hRhsEq : evalRhs P' ρ (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh r else r) =
                evalRhs P ρ r := by
              have hP' : ∀ r0, evalRhs P' ρ r0 = evalRhs P ρ r0 := fun r0 => by
                cases r0 <;> rfl
              rw [hP']
              cases doFold with
              | false => rfl
              | true => exact evalRhs_foldOversizedNatCmpRhs_scoped (hR.envOk hEnv) hBnd hScR
            rw [hRhsEq]
            cases hRes : evalRhs P ρ r with
            | ok val =>
              simp only [Sem.Result.bind_ok]
              have hValOk := Fir.Proof.Shape.rhsSound hchk.wf hEnv hRhsOk hRes
              exact ihw _ hlt fsh fsc (x :: bnd) doFold (ρ.insert x val) J' J rest (Nat.le_refl _) hR
                (Fir.Proof.Shape.envOk_insert hEnv hValOk) (hBnd.insert x val)
                hJOk hJF hRestOk hScRest
            | timeout | resource _ | trap | stuck => rfl
        | caseNatBound hfact hne hboolNe hRhsOk haltsB hdOk =>
          rename_i op args fact alts d
          unfold codeVarsScoped at hSc
          simp only [Bool.and_eq_true] at hSc
          obtain ⟨hScR, hScRest⟩ := hSc
          unfold codeVarsScoped at hScRest
          simp only [Bool.and_eq_true] at hScRest
          obtain ⟨⟨_, hScAlts⟩, hScD⟩ := hScRest
          have hStep : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh
                (.bind x (.prim op args) (.case x alts d))
              else .bind x (.prim op args) (.case x alts d)) =
              .bind x (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh (.prim op args)
                  else .prim op args)
                (.case x (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh alts else alts)
                  (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh d else d)) := by
            cases doFold <;> rfl
          have hNotCall' : ∀ g as,
              (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh (.prim op args)
                else .prim op args) ≠ .call g as := by
            cases doFold with
            | false => intro g as h; cases h
            | true =>
              intro g as h
              unfold GuessLower.foldOversizedNatCmpRhs at h
              rcases args with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
              · cases h
              · cases h
              · dsimp only at h
                have hneCall : ∀ o : Option Fir.CtorInfo,
                    (match o with | some cInfo => Rhs.ctor cInfo [] | none => Rhs.prim op [a, b]) ≠
                      .call g as := by
                  intro o; cases o <;> intro h0 <;> cases h0
                exact hneCall _ h
              · cases h
          rw [hStep, Fir.eval_bindRhs P' k ρ J' x _ _ hNotCall',
              Fir.eval_bindRhs P k ρ J x (.prim op args) _ (fun _ _ h => by cases h)]
          have hRhsEq : evalRhs P' ρ (if doFold then GuessLower.foldOversizedNatCmpRhs P fsh (.prim op args)
              else .prim op args) = evalRhs P ρ (.prim op args) := by
            have hP' : ∀ r0, evalRhs P' ρ r0 = evalRhs P ρ r0 := fun r0 => by
              cases r0 <;> rfl
            rw [hP']
            cases doFold with
            | false => rfl
            | true => exact evalRhs_foldOversizedNatCmpRhs_scoped (hR.envOk hEnv) hBnd hScR
          rw [hRhsEq]
          cases hRes : evalRhs P ρ (.prim op args) with
          | ok val =>
            simp only [Sem.Result.bind_ok]
            have hEnv' : EnvOk cert arrEnc fsc (ρ.insert x val) :=
              Fir.Proof.Shape.envOk_insert hEnv (Fir.Proof.Shape.rhsSound hchk.wf hEnv hRhsOk hRes)
            have hBnd' := hBnd.insert x val
            rw [Fir.eval_case, Fir.eval_case]
            simp only [Src.NatMap.get?_insert, ↓reduceIte, Sem.Result.ofOption, Sem.Result.bind_ok]
            have hK : P'.known = P.known := rfl
            rw [hK]
            cases hct : val.asCtor P.known with
            | none => rfl
            | some pair =>
              rcases pair with ⟨key, _⟩
              simp only
              have hWalk : ∀ (as' : List Alt),
                  Fir.Shape.AltsOkBound P cert fsc fact as' →
                  altsVarsScoped (x :: bnd) as' = true →
                  Code.altsSize as' + Code.optSize d + 3 + jweight J ≤ w →
                  evalAlts P' k (ρ.insert x val) J' key
                    (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh as' else as')
                    (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh d else d) =
                  evalAlts P k (ρ.insert x val) J key as' d := by
                intro as'
                induction as' with
                | nil =>
                  intro _ _ hsz
                  have hN : (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh [] else []) = [] := by
                    cases doFold <;> rfl
                  rw [hN, Fir.evalAlts_nil, Fir.evalAlts_nil]
                  cases d with
                  | none =>
                    have hD : (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh none else none) = none := by
                      cases doFold <;> rfl
                    rw [hD]
                  | some dc =>
                    cases hdOk with
                    | present hdc =>
                      have hD : (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh (some dc) else some dc) =
                          some (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh dc else dc) := by
                        cases doFold <;> rfl
                      rw [hD]
                      unfold optVarsScoped at hScD
                      exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                        fsh fsc (x :: bnd) doFold (ρ.insert x val) J' J dc (Nat.le_refl _) hR hEnv' hBnd'
                        hJOk hJF hdc hScD
                | cons a rest ihA =>
                  intro hca hScA hsz
                  cases a with
                  | mk akey abody =>
                    cases hca with
                    | cons hb hr =>
                      unfold altsVarsScoped at hScA
                      simp only [Bool.and_eq_true] at hScA
                      have hC : (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh (.mk akey abody :: rest)
                          else .mk akey abody :: rest) =
                          .mk akey (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh abody else abody) ::
                            (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh rest else rest) := by
                        cases doFold <;> rfl
                      rw [hC, Fir.evalAlts_cons, Fir.evalAlts_cons]
                      by_cases hkey : akey = key
                      · simp only [hkey, ↓reduceIte]
                        have hlt : abody.size + jweight J < w := by
                          simp only [Code.altsSize] at hsz; omega
                        subst hkey
                        cases hmatch : fact.matchesKey P.known akey with
                        | false =>
                          simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
                          exact ihw _ hlt fsh fsc (x :: bnd) doFold (ρ.insert x val) J' J abody
                            (Nat.le_refl _) hR hEnv' hBnd' hJOk hJF hb hScA.1
                        | true =>
                          simp only [hmatch, ↓reduceIte] at hb
                          obtain ⟨n, hget, hltN⟩ :=
                            Fir.Proof.Shape.natBound_sound hfact hboolNe hRes hct hmatch
                          have hget' : (ρ.insert x val).get? fact.var = some (.lit (.nat n)) := by
                            rw [Src.NatMap.get?_insert, ite_eq_right hne]
                            exact hget
                          exact ihw _ hlt fsh (fsc.refineVar fact.var fact.bound) (x :: bnd) doFold
                            (ρ.insert x val) J' J abody (Nat.le_refl _) (hR.refineVar _ _)
                            (Fir.Proof.Shape.envOk_refineVar hEnv' hget' hltN) hBnd' hJOk hJF hb hScA.1
                      · simp only [hkey, ↓reduceIte]
                        exact ihA hr hScA.2 (by simp only [Code.altsSize] at hsz ⊢; omega)
              exact hWalk alts haltsB hScAlts (by simp only [Code.size] at hle; omega)
          | timeout | resource _ | trap | stuck => rfl
      | jp j ps isRec b rest =>
        cases hc with
        | jp hpsOk hbOk hrestOk =>
          unfold codeVarsScoped at hSc
          simp only [Bool.and_eq_true] at hSc
          obtain ⟨hScB, hScRest⟩ := hSc
          have hStep : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh (.jp j ps isRec b rest)
              else .jp j ps isRec b rest) =
              .jp j ps isRec
                (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh b else b)
                (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh rest else rest) := by
            cases doFold <;> rfl
          rw [hStep, Fir.eval_jp, Fir.eval_jp]
          have hlt : rest.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) < w := by
            simp only [Code.size, jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
            omega
          exact ihw _ hlt fsh fsc bnd doFold ρ _ _ rest (Nat.le_refl _) hR hEnv hBnd
            (.cons hR hEnv hpsOk hbOk hJOk)
            (.cons rfl rfl rfl rfl rfl hBnd hScB rfl hJF)
            hrestOk hScRest
      | jmp j as =>
        cases hc with
        | jmp hargs =>
          have hStep : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh (.jmp j as)
              else .jmp j as) = .jmp j as := by cases doFold <;> rfl
          rw [hStep, Fir.eval_jmp, Fir.eval_jmp]
          cases hlu : lookupJ j J with
          | none =>
            rw [lookupJ_foldPure_none hJF hlu]; rfl
          | some pair =>
            rcases pair with ⟨e, rest⟩
            obtain ⟨e', rest', bndE, dfE, hlu', hid, hch, hps, hrec, henv, hbndE, hscE, hbodyE, hrestF⟩ :=
              lookupJ_foldPure hJF hlu
            obtain ⟨fsE, hRE, hjEq, hEnvE, hParamsE, hBodyOkE, hRestOkE⟩ := JStackRefines.lookupJ hJOk hlu
            rw [hlu']
            dsimp only [Sem.Result.ofOption, Sem.Result.bind]
            cases has : evalArgs ρ as with
            | none => rfl
            | some vs =>
              dsimp only [Sem.Result.ofOption, Sem.Result.bind]
              unfold jumpTo
              rw [hps, hch, henv]
              split
              · rename_i hlen
                have hVsOk := Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has
                have hVsOkE : ValsOk cert arrEnc (fsE.join j) vs := by
                  rw [hRE.join j, ← hR.join j]; exact hVsOk
                have hEnvBind := Fir.Proof.Shape.envOk_bindAll _ _ _ e.env hEnvE hParamsE hVsOkE
                have hBndBind := EnvBound.bindAll hbndE hlen
                have hAfterOk : JStackRefines P cert arrEnc fsh (e.after rest) := by
                  unfold Fir.JEntry.after
                  split
                  · exact .cons hRE hEnvE (hjEq.symm ▸ hParamsE) hBodyOkE hRestOkE
                  · exact hRestOkE
                have hAfterF : JStackFoldPure P fsh (e'.after rest') (e.after rest) := by
                  unfold Fir.JEntry.after
                  rw [hrec]
                  split
                  · exact .cons hid rfl hps rfl henv hbndE hscE hbodyE hrestF
                  · exact hrestF
                cases hce : e.charged with
                | true =>
                  simp only [↓reduceIte]
                  cases k with
                  | zero => rfl
                  | succ k' =>
                    simp only [Sem.later]
                    rw [hbodyE]
                    exact (ihk k' (Nat.lt_succ_self k')).2 _ fsh fsE (e.params ++ bndE) dfE
                      _ _ _ e.body (Nat.le_refl _) hRE hEnvBind hBndBind hAfterOk hAfterF hBodyOkE hscE
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlw := Fir.lookupJ_weight j hlu
                  have hw : e.body.size + jweight (e.after rest) < w := by
                    rw [Fir.JEntry.jweight_after]
                    simp only [Code.size, Fir.JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hle hlw ⊢
                    omega
                  rw [hbodyE]
                  exact ihw _ hw fsh fsE (e.params ++ bndE) dfE
                    _ _ _ e.body (Nat.le_refl _) hRE hEnvBind hBndBind hAfterOk hAfterF hBodyOkE hscE
              · rfl
      | case x alts d =>
        cases hc with
        | case haltsOk hdOk =>
          unfold codeVarsScoped at hSc
          simp only [Bool.and_eq_true] at hSc
          obtain ⟨⟨_, hScAlts⟩, hScD⟩ := hSc
          have hStep : (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh (.case x alts d)
              else .case x alts d) =
              .case x
                (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh alts else alts)
                (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh d else d) := by
            cases doFold <;> rfl
          rw [hStep, Fir.eval_case, Fir.eval_case]
          cases hx : ρ.get? x with
          | none => rfl
          | some xv =>
            simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
            have hK : P'.known = P.known := rfl
            rw [hK]
            cases hct : xv.asCtor P.known with
            | none => rfl
            | some pair =>
              rcases pair with ⟨key, _⟩
              simp only
              have hWalk : ∀ (as' : List Alt),
                  Fir.Shape.AltsOk P cert fsc as' →
                  altsVarsScoped bnd as' = true →
                  Code.altsSize as' + Code.optSize d + 2 + jweight J ≤ w →
                  evalAlts P' k ρ J' key
                    (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh as' else as')
                    (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh d else d) =
                  evalAlts P k ρ J key as' d := by
                intro as'
                induction as' with
                | nil =>
                  intro _ _ hsz
                  have hN : (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh [] else []) = [] := by
                    cases doFold <;> rfl
                  rw [hN, Fir.evalAlts_nil, Fir.evalAlts_nil]
                  cases d with
                  | none =>
                    have hD : (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh none else none) = none := by
                      cases doFold <;> rfl
                    rw [hD]
                  | some dc =>
                    cases hdOk with
                    | present hdc =>
                      have hD : (if doFold then GuessLower.foldOversizedNatCmpPureOpt P fsh (some dc) else some dc) =
                          some (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh dc else dc) := by
                        cases doFold <;> rfl
                      rw [hD]
                      unfold optVarsScoped at hScD
                      exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                        fsh fsc bnd doFold ρ J' J dc (Nat.le_refl _) hR hEnv hBnd hJOk hJF hdc hScD
                | cons a rest ihA =>
                  intro hca hScA hsz
                  cases a with
                  | mk akey abody =>
                    cases hca with
                    | cons hb hr =>
                      unfold altsVarsScoped at hScA
                      simp only [Bool.and_eq_true] at hScA
                      have hC : (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh (.mk akey abody :: rest)
                          else .mk akey abody :: rest) =
                          .mk akey (if doFold then GuessLower.foldOversizedNatCmpPureCode P fsh abody else abody) ::
                            (if doFold then GuessLower.foldOversizedNatCmpPureAlts P fsh rest else rest) := by
                        cases doFold <;> rfl
                      rw [hC, Fir.evalAlts_cons, Fir.evalAlts_cons]
                      by_cases hkey : akey = key
                      · simp only [hkey, ↓reduceIte]
                        exact ihw _ (by simp only [Code.altsSize] at hsz; omega)
                          fsh fsc bnd doFold ρ J' J abody (Nat.le_refl _) hR hEnv hBnd hJOk hJF hb hScA.1
                      · simp only [hkey, ↓reduceIte]
                        exact ihA hr hScA.2 (by simp only [Code.altsSize] at hsz ⊢; omega)
              exact hWalk alts haltsOk hScAlts (by simpa only [Code.size] using hle)

/-- **Whole-program exact operational equivalence of `GuessLower.foldOversizedNatCmpPure`**:
under a valid shape certificate (`Fir.Shape.Checked P cert`) and `progVarsScoped P = true`,
every call on shape-valid arguments evaluates to the exact same `Sem.Result` at the exact
same clock `k` (both backward and forward). -/
theorem evalCall_foldOversizedNatCmpPure {P : Program} {cert : ShapeCert}
    (hchk : Checked P cert) (hscoped : progVarsScoped P = true)
    {k : Nat} {f : FunId} {vs : List Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs) :
    evalCall (GuessLower.foldOversizedNatCmpPure P cert) k f vs = evalCall P k f vs :=
  (foldOversizedNatCmpPure_aux P cert hchk hscoped k).1 f vs hvs

/-! #### Whole-program exact soundness of `GuessLower.foldWord64` -/

private theorem arg_eval_congr_unused {ρ₁ ρ₂ : Env} {x : Fir.Var} {a : Arg}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u)
    (hNo : GuessLower.argReadsVar x a = false) :
    a.eval ρ₁ = a.eval ρ₂ := by
  cases a with
  | var v =>
    simp only [GuessLower.argReadsVar, beq_eq_false_iff_ne] at hNo
    exact hEq v hNo
  | lit _ | erased => rfl

private theorem evalArgs_congr_unused {ρ₁ ρ₂ : Env} {x : Fir.Var} :
    ∀ {as : List Arg},
      (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
      as.any (GuessLower.argReadsVar x) = false →
      evalArgs ρ₁ as = evalArgs ρ₂ as
  | [], _, _ => rfl
  | a :: rest, hEq, hNo => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hNo
    simp only [Fir.evalArgs_cons, arg_eval_congr_unused hEq hNo.1,
      evalArgs_congr_unused hEq hNo.2]

private theorem evalRhs_congr_unused {P : Program} {ρ₁ ρ₂ : Env} {x : Fir.Var} {r : Rhs}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u)
    (hNo : GuessLower.rhsReadsVar x r = false) :
    evalRhs P ρ₁ r = evalRhs P ρ₂ r := by
  cases r with
  | arg a => simp only [evalRhs, arg_eval_congr_unused hEq hNo]
  | ctor c as => simp only [evalRhs, evalArgs_congr_unused hEq hNo]
  | prim op as => simp only [evalRhs, evalArgs_congr_unused hEq hNo]
  | proj v c i =>
    simp only [GuessLower.rhsReadsVar, beq_eq_false_iff_ne] at hNo
    simp only [evalRhs, hEq v hNo]
  | call _ _ => rfl

private theorem env_congr_insert_unused {ρ₁ ρ₂ : Env} {x y : Fir.Var} {v : Val}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) :
    ∀ u, u ≠ x → (ρ₁.insert y v).get? u = (ρ₂.insert y v).get? u := by
  intro u hux
  rw [Src.NatMap.get?_insert, Src.NatMap.get?_insert]
  split
  · rfl
  · exact hEq u hux

private theorem env_congr_bindAll_unused {x : Fir.Var} :
    ∀ {ps : List Fir.Var} {vs : List Val} {ρ₁ ρ₂ : Env},
      (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
      ∀ u, u ≠ x → (Fir.bindAll ρ₁ ps vs).get? u = (Fir.bindAll ρ₂ ps vs).get? u
  | [], _, _, _, hEq => hEq
  | _ :: _, [], _, _, hEq => hEq
  | p :: ps, v :: vs, _, _, hEq => by
    simp only [Fir.bindAll]
    exact env_congr_bindAll_unused (env_congr_insert_unused (y := p) (v := v) hEq)

private inductive JRelUnused (x : Fir.Var) : List JEntry → List JEntry → Prop where
  | same (J : List JEntry) : JRelUnused x J J
  | cons {e₁ e₂ : JEntry} {J₁ J₂ : List JEntry}
      (hid : e₁.id = e₂.id) (hch : e₁.charged = e₂.charged)
      (hps : e₁.params = e₂.params) (hrec : e₁.isRec = e₂.isRec)
      (hbody : e₁.body = e₂.body)
      (hno : GuessLower.codeReadsVar x e₁.body = false)
      (henv : ∀ u, u ≠ x → e₁.env.get? u = e₂.env.get? u)
      (hrest : JRelUnused x J₁ J₂) :
      JRelUnused x (e₁ :: J₁) (e₂ :: J₂)

private theorem lookupJ_unused {x : Fir.Var} {j : Fir.JoinId} :
    ∀ {J₁ J₂ : List JEntry}, JRelUnused x J₁ J₂ →
      (lookupJ j J₁ = none ∧ lookupJ j J₂ = none) ∨
      ∃ e₁ e₂ r₁ r₂, lookupJ j J₁ = some (e₁, r₁) ∧ lookupJ j J₂ = some (e₂, r₂) ∧
        e₁.id = e₂.id ∧ e₁.charged = e₂.charged ∧ e₁.params = e₂.params ∧
        e₁.isRec = e₂.isRec ∧ e₁.body = e₂.body ∧
        ((e₁.env = e₂.env ∧ r₁ = r₂) ∨
          (GuessLower.codeReadsVar x e₁.body = false ∧
           (∀ u, u ≠ x → e₁.env.get? u = e₂.env.get? u) ∧
           JRelUnused x r₁ r₂))
  | J, _, .same _ => by
    cases h : lookupJ j J with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some p => exact Or.inr ⟨p.1, p.1, p.2, p.2, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl ⟨rfl, rfl⟩⟩
  | e₁ :: J₁, e₂ :: J₂, .cons hid hch hps hrec hbody hno henv hrest => by
    simp only [lookupJ, hid]
    by_cases heq : e₂.id = j
    · simp only [heq, ↓reduceIte]
      exact Or.inr ⟨e₁, e₂, J₁, J₂, rfl, rfl, hid, hch, hps, hrec, hbody, Or.inr ⟨hno, henv, hrest⟩⟩
    · simp only [heq, ↓reduceIte]
      exact lookupJ_unused hrest

private theorem eval_congr_unused_aux (P : Program) (x : Fir.Var) :
    ∀ k w (ρ₁ ρ₂ : Env) (J₁ J₂ : List JEntry) (c : Code),
      c.size + jweight J₁ ≤ w →
      JRelUnused x J₁ J₂ →
      (∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u) →
      GuessLower.codeReadsVar x c = false →
      eval P k ρ₁ J₁ c = eval P k ρ₂ J₂ c := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro ρ₁ ρ₂ J₁ J₂ c hle hJ hEq hNo
      cases c with
      | trap => simp [Fir.eval_trap]
      | ret a => simp only [Fir.eval_ret, arg_eval_congr_unused hEq hNo]
      | tcall g as => simp only [Fir.eval_tcall, evalArgs_congr_unused hEq hNo]
      | bind y r rest =>
        simp only [GuessLower.codeReadsVar, Bool.or_eq_false_iff] at hNo
        have hlt : rest.size + jweight J₁ < w := by simp only [Code.size] at hle; omega
        cases r with
        | call g as =>
          rw [Fir.eval_bindCall, Fir.eval_bindCall, evalArgs_congr_unused hEq hNo.1]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only [Sem.Result.ofOption, Sem.Result.bind]
            cases evalCall P k g vs with
            | ok v =>
              exact ihw _ hlt _ _ J₁ J₂ rest (Nat.le_refl _) hJ
                (env_congr_insert_unused hEq) hNo.2
            | timeout | resource _ | trap | stuck => rfl
        | arg _ | ctor _ _ | proj _ _ _ | prim _ _ =>
          rw [Fir.eval_bindRhs P k ρ₁ J₁ y _ rest (fun _ _ h => by cases h),
              Fir.eval_bindRhs P k ρ₂ J₂ y _ rest (fun _ _ h => by cases h),
              evalRhs_congr_unused hEq hNo.1]
          cases evalRhs P ρ₂ _ with
          | ok v =>
            simp only [Sem.Result.bind_ok]
            exact ihw _ hlt _ _ J₁ J₂ rest (Nat.le_refl _) hJ
              (env_congr_insert_unused hEq) hNo.2
          | timeout | resource _ | trap | stuck => rfl
      | jp j ps isRec b rest =>
        simp only [GuessLower.codeReadsVar, Bool.or_eq_false_iff] at hNo
        rw [Fir.eval_jp, Fir.eval_jp]
        have hlt : rest.size + jweight ({ id := j, charged := false, env := ρ₁, params := ps, body := b, isRec } :: J₁) < w := by
          simp only [Code.size, jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
          omega
        exact ihw _ hlt ρ₁ ρ₂ _ _ rest (Nat.le_refl _)
          (.cons rfl rfl rfl rfl rfl hNo.1 hEq hJ) hEq hNo.2
      | jmp j as =>
        rw [Fir.eval_jmp, Fir.eval_jmp]
        rcases lookupJ_unused (j := j) hJ with ⟨h1, h2⟩ |
          ⟨e₁, e₂, r₁, r₂, hlu₁, hlu₂, hid, hch, hps, hrec, hbody, hCase⟩
        · rw [h1, h2]; rfl
        · rw [hlu₁, hlu₂, evalArgs_congr_unused hEq hNo]
          dsimp only [Sem.Result.ofOption, Sem.Result.bind]
          cases evalArgs ρ₂ as with
          | none => rfl
          | some vs =>
            dsimp only [Sem.Result.ofOption, Sem.Result.bind]
            unfold jumpTo
            rw [hps, hch, hbody]
            split
            · rcases hCase with ⟨henvEq, hrEq⟩ | ⟨hnoB, henvEq, hrestJ⟩
              · rw [henvEq, hrEq]
                have hAfter : e₁.after r₂ = e₂.after r₂ := by
                  unfold Fir.JEntry.after
                  rw [hrec]
                  split
                  · cases e₁; cases e₂; simp only at hid hps hrec hbody henvEq; subst_vars; rfl
                  · rfl
                rw [hAfter]
              · have hAfterJ : JRelUnused x (e₁.after r₁) (e₂.after r₂) := by
                  unfold Fir.JEntry.after
                  rw [hrec]
                  split
                  · exact .cons hid rfl hps rfl hbody hnoB henvEq hrestJ
                  · exact hrestJ
                have hnoB2 : GuessLower.codeReadsVar x e₂.body = false := hbody ▸ hnoB
                cases hce : e₂.charged with
                | true =>
                  simp only [↓reduceIte]
                  cases k with
                  | zero => rfl
                  | succ k' =>
                    simp only [Sem.later]
                    exact ihk k' (Nat.lt_succ_self k') _ _ _ _ _ e₂.body (Nat.le_refl _)
                      hAfterJ (env_congr_bindAll_unused henvEq) hnoB2
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  have hlw := Fir.lookupJ_weight j hlu₁
                  have hw : e₂.body.size + jweight (e₁.after r₁) < w := by
                    rw [Fir.JEntry.jweight_after]
                    simp only [Code.size, Fir.JEntry.weight, hch, hce, hbody, Bool.false_eq_true,
                      ↓reduceIte] at hle hlw ⊢
                    omega
                  exact ihw _ hw _ _ _ _ e₂.body (Nat.le_refl _)
                    hAfterJ (env_congr_bindAll_unused henvEq) hnoB2
            · rfl
      | case v alts d =>
        simp only [GuessLower.codeReadsVar, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hNo
        obtain ⟨⟨hvne, hNoAlts⟩, hNoD⟩ := hNo
        rw [Fir.eval_case, Fir.eval_case, hEq v hvne]
        cases ρ₂.get? v with
        | none => rfl
        | some xv =>
          simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
          cases hct : xv.asCtor P.known with
          | none => rfl
          | some pair =>
            rcases pair with ⟨key, _⟩
            simp only
            have hWalk : ∀ (as' : List Alt),
                GuessLower.altsReadsVar x as' = false →
                Code.altsSize as' + Code.optSize d + 2 + jweight J₁ ≤ w →
                evalAlts P k ρ₁ J₁ key as' d = evalAlts P k ρ₂ J₂ key as' d := by
              intro as'
              induction as' with
              | nil =>
                intro _ hsz
                rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                cases d with
                | none => rfl
                | some dc =>
                  exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                    ρ₁ ρ₂ J₁ J₂ dc (Nat.le_refl _) hJ hEq hNoD
              | cons a rest ihA =>
                intro hna hsz
                cases a with
                | mk akey abody =>
                  simp only [GuessLower.altsReadsVar, Bool.or_eq_false_iff] at hna
                  rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                  by_cases hkey : akey = key
                  · simp only [hkey, ↓reduceIte]
                    exact ihw _ (by simp only [Code.altsSize] at hsz; omega)
                      ρ₁ ρ₂ J₁ J₂ abody (Nat.le_refl _) hJ hEq hna.1
                  · simp only [hkey, ↓reduceIte]
                    exact ihA hna.2 (by simp only [Code.altsSize] at hsz ⊢; omega)
            exact hWalk alts hNoAlts (by simpa only [Code.size] using hle)

private theorem eval_congr_unused {P : Program} {k : Nat} {x : Fir.Var}
    {ρ₁ ρ₂ : Env} {J : List JEntry} {c : Code}
    (hEq : ∀ u, u ≠ x → ρ₁.get? u = ρ₂.get? u)
    (hNo : GuessLower.codeReadsVar x c = false) :
    eval P k ρ₁ J c = eval P k ρ₂ J c :=
  eval_congr_unused_aux P x k (c.size + jweight J) ρ₁ ρ₂ J J c (Nat.le_refl _) (.same J) hEq hNo

private theorem word64Arg_val_of_envOk {cert : ShapeCert} {fsh : FunShapes} {ρ : Env}
    {a : Arg} {v : Val}
    (hEnv : EnvOk cert arrEnc fsh ρ)
    (hW : GuessLower.isWord64Arg fsh a = true)
    (ha : a.eval ρ = some v) :
    ∃ n : Nat, n < 2 ^ 64 ∧ v = .lit (.nat n) := by
  cases a with
  | lit l =>
    cases l with
    | nat n =>
      simp only [GuessLower.isWord64Arg, decide_eq_true_eq] at hW
      simp only [Arg.eval, Option.some.injEq] at ha
      subst ha
      exact ⟨n, hW, rfl⟩
    | str _ => simp [GuessLower.isWord64Arg] at hW
  | var x =>
    simp only [GuessLower.isWord64Arg] at hW
    exact GuessLower.valOk_isWord64Shape hW (hEnv x v ha)
  | erased => simp [GuessLower.isWord64Arg] at hW

private theorem evalRhs_foldWord64Rhs_of_envOk {P : Program} {cert : ShapeCert}
    {fsh : FunShapes} {ρ : Env} {y : Fir.Var} {r : Rhs}
    (hEnv : EnvOk cert arrEnc fsh ρ) :
    evalRhs P ρ (GuessLower.foldWord64Rhs fsh y r) = evalRhs P ρ r := by
  cases r with
  | arg _ | ctor _ _ | proj _ _ _ | call _ _ => rfl
  | prim op as =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => rfl
      | w64 =>
        cases wop with
        | toNat =>
          rcases as with _ | ⟨a, _ | _⟩
          · rfl
          · unfold GuessLower.foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true] at hc
              cases ha : a.eval ρ with
              | none => simp [evalRhs, evalArgs, ha, Sem.Result.ofOption]
              | some v =>
                obtain ⟨n, hn, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1 ha
                have hsem : Lam.Prim.sem (.word .w64 .toNat) [n] = some (Src.PrimResult.nat n) := by
                  have h1 : decide (n < 2 ^ 64) = true := decide_eq_true hn
                  show (if false then none
                        else if false || decide (n < 2 ^ 64) then some (Src.PrimResult.nat n) else none) =
                    some (Src.PrimResult.nat n)
                  rw [h1]; rfl
                simp only [evalRhs, evalArgs, ha, Fir.primResult, Fir.natArgs, Option.map_some,
                  hsem, Sem.Result.ofOption]
            · rfl
          · rfl
        | _ => rfl
    | natMod =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · cases b with
        | lit l =>
          cases l with
          | nat m =>
            unfold GuessLower.foldWord64Rhs; dsimp only
            split
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              cases ha : a.eval ρ with
              | none => simp [evalRhs, evalArgs, ha, Sem.Result.ofOption]
              | some v =>
                obtain ⟨n, hn, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.2 ha
                have hmod : n % m = n := Nat.mod_eq_of_lt (by omega)
                have hlit : (Arg.lit (.nat m)).eval ρ = some (.lit (.nat m)) := rfl
                have hsem : Lam.Prim.sem .natMod [n, m] = some (Src.PrimResult.nat n) := by
                  show some (Src.PrimResult.nat (if (m == 0) = true then n else n % m)) = some (Src.PrimResult.nat n)
                  rw [hmod]; cases (m == 0) <;> rfl
                simp only [evalRhs, evalArgs, ha, hlit, Fir.primResult, Fir.natArgs, Option.map_some,
                  hsem, Sem.Result.ofOption]
            · split
              · rename_i hc
                simp only [Bool.and_eq_true, beq_iff_eq] at hc
                obtain ⟨rfl, _⟩ := hc
                have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
                cases ha : a.eval ρ with
                | none => simp only [evalRhs, evalArgs, ha]
                | some v =>
                  cases v with
                  | lit l =>
                    cases l with
                    | nat n =>
                      have hsemW : Lam.Prim.sem (.word .w64 .ofNat) [n] = some (Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      have hsemM : Lam.Prim.sem .natMod [n, 2 ^ 64] = some (Src.PrimResult.nat (n % 2 ^ 64)) := rfl
                      simp only [evalRhs, evalArgs, ha, hlit, Fir.primResult, Fir.natArgs,
                        Option.map_some, hsemW, hsemM]
                    | str _ =>
                      simp only [evalRhs, evalArgs, ha, hlit, Fir.primResult, Fir.natArgs, Fir.arrResult]
                  | ctor _ _ | erased =>
                    simp only [evalRhs, evalArgs, ha, hlit, Fir.primResult, Fir.natArgs, Fir.arrResult]
              · rfl
          | str _ => rfl
        | var _ | erased => rfl
      · cases b with
        | lit l => cases l <;> rfl
        | var _ | erased => rfl
    | natLand =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold GuessLower.foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.2 hb
              have hsemW : Lam.Prim.sem (.word .w64 .land) [na, nb] = some (Src.PrimResult.nat (na &&& nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (Src.PrimResult.nat (na &&& nb))
                      else none) = some (Src.PrimResult.nat (na &&& nb))
                rw [h1, h2]; rfl
              have hsemN : Lam.Prim.sem .natLand [na, nb] = some (Src.PrimResult.nat (na &&& nb)) := rfl
              simp only [evalRhs, evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
                hsemW, hsemN]
        · rfl
      · rfl
    | natLor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold GuessLower.foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.2 hb
              have hsemW : Lam.Prim.sem (.word .w64 .lor) [na, nb] = some (Src.PrimResult.nat (na ||| nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (Src.PrimResult.nat (na ||| nb))
                      else none) = some (Src.PrimResult.nat (na ||| nb))
                rw [h1, h2]; rfl
              have hsemN : Lam.Prim.sem .natLor [na, nb] = some (Src.PrimResult.nat (na ||| nb)) := rfl
              simp only [evalRhs, evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
                hsemW, hsemN]
        · rfl
      · rfl
    | natXor =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · rfl
      · unfold GuessLower.foldWord64Rhs; dsimp only
        split
        · rename_i hc
          simp only [Bool.and_eq_true] at hc
          cases ha : a.eval ρ with
          | none => simp [evalRhs, evalArgs, ha]
          | some va =>
            cases hb : b.eval ρ with
            | none => simp [evalRhs, evalArgs, ha, hb]
            | some vb =>
              obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.1 ha
              obtain ⟨nb, hnb, rfl⟩ := word64Arg_val_of_envOk hEnv hc.1.1.2 hb
              have hsemW : Lam.Prim.sem (.word .w64 .xor) [na, nb] = some (Src.PrimResult.nat (na ^^^ nb)) := by
                have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
                have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
                show (if false then none
                      else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                        some (Src.PrimResult.nat (na ^^^ nb))
                      else none) = some (Src.PrimResult.nat (na ^^^ nb))
                rw [h1, h2]; rfl
              have hsemN : Lam.Prim.sem .natXor [na, nb] = some (Src.PrimResult.nat (na ^^^ nb)) := rfl
              simp only [evalRhs, evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
                hsemW, hsemN]
        · rfl
      · rfl
    | natPow =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · simp [GuessLower.foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold GuessLower.foldWord64Rhs; dsimp only
                split
                · have hsem : Lam.Prim.sem .natPow [na, nb] =
                      some (Src.PrimResult.nat (na ^ nb)) := rfl
                  simp only [evalRhs, evalArgs, Arg.eval, Fir.primResult, Fir.natArgs,
                    Option.map_some, hsem]
                  rfl
                · rfl
              | str _ => rfl
            | var _ | erased => rfl
          | str _ => rfl
        | var _ | erased => rfl
      · simp [GuessLower.foldWord64Rhs]
    | natShl =>
      rcases as with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · rfl
      · simp [GuessLower.foldWord64Rhs]
      · cases a with
        | lit la =>
          cases la with
          | nat na =>
            cases b with
            | lit lb =>
              cases lb with
              | nat nb =>
                unfold GuessLower.foldWord64Rhs; dsimp only
                split
                · have hsem : Lam.Prim.sem .natShl [na, nb] =
                      some (Src.PrimResult.nat (Nat.shiftLeft na nb)) := by
                    show some (Src.PrimResult.nat (na * 2 ^ nb)) =
                      some (Src.PrimResult.nat (na <<< nb))
                    rw [Nat.shiftLeft_eq]
                  simp only [evalRhs, evalArgs, Arg.eval, Fir.primResult, Fir.natArgs,
                    Option.map_some, hsem]
                  rfl
                · rfl
              | str _ => rfl
            | var _ | erased => rfl
          | str _ => rfl
        | var _ | erased => rfl
      · simp [GuessLower.foldWord64Rhs]
    | _ => rfl

private theorem foldWord64SubArgs?_spec_envOk {fsh : FunShapes} {c1 c2 a : Arg} {kLit : Nat}
    (h : GuessLower.foldWord64SubArgs? fsh c1 c2 = some (a, kLit)) :
    ∃ c : Nat,
      kLit < 2 ^ 64 ∧ c + kLit = 2 ^ 64 ∧ GuessLower.isWord64Arg fsh a = true ∧
      ((c1 = .lit (.nat c) ∧ c2 = a) ∨ (c1 = a ∧ c2 = .lit (.nat c))) := by
  cases c1 with
  | lit l1 =>
    cases l1 with
    | nat c =>
      unfold GuessLower.foldWord64SubArgs? at h; dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨c, by omega, by omega, hc.2, Or.inl ⟨rfl, rfl⟩⟩
      · cases c2 with
        | lit l2 =>
          cases l2 with
          | nat c' =>
            dsimp only at h
            split at h
            · rename_i hc
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact ⟨c', by omega, by omega,
                by simp only [GuessLower.isWord64Arg, decide_eq_true_eq]; exact hc.2, Or.inr ⟨rfl, rfl⟩⟩
            · cases h
          | str _ => cases h
        | var _ | erased => cases h
    | str _ =>
      cases c2 with
      | lit l2 =>
        cases l2 with
        | nat c =>
          unfold GuessLower.foldWord64SubArgs? at h; dsimp only at h
          split at h
          · rename_i hc
            simp [GuessLower.isWord64Arg] at hc
          · cases h
        | str _ => cases h
      | var _ | erased => cases h
  | var _ | erased =>
    cases c2 with
    | lit l2 =>
      cases l2 with
      | nat c =>
        unfold GuessLower.foldWord64SubArgs? at h; dsimp only at h
        split at h
        · rename_i hc
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨c, by omega, by omega, hc.2, Or.inr ⟨rfl, rfl⟩⟩
        · cases h
      | str _ => cases h
    | var _ | erased => cases h

private theorem foldWord64SubStep_eval_eq {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {u y u' m kLit k : Nat} {c1 c2 a : Arg} {k' : Code} {ρ : Env} {J : List JEntry}
    (hEnv : EnvOk cert arrEnc fsh ρ)
    (hStep : GuessLower.foldWord64SubStep? fsh u c1 c2 y u' m k' = some (a, kLit)) :
    eval P k ρ J (.bind u (.prim .natAdd [c1, c2])
      (.bind y (.prim .natMod [.var u', .lit (.nat m)]) k')) =
    eval P k ρ J (.bind y (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) k') ∧
    (∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) = .ok val →
      ValOk cert arrEnc (fsh.var y) val) ∧
    (∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) = .ok val →
      ∃ v1, evalRhs P ρ (.prim .natAdd [c1, c2]) = .ok v1 ∧
        evalRhs P (ρ.insert u v1) (.prim .natMod [.var u', .lit (.nat m)]) = .ok val) := by
  unfold GuessLower.foldWord64SubStep? at hStep
  split at hStep
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨rfl, hu'⟩, huy⟩, hNoU⟩, hLeY⟩ := hc
    subst u'
    obtain ⟨c, hkLt, hck, haW, hOrder⟩ := foldWord64SubArgs?_spec_envOk hStep
    have hValOk : ∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) = .ok val →
        ValOk cert arrEnc (fsh.var y) val := by
      intro val hval
      cases ha : a.eval ρ with
      | none => simp [evalRhs, evalArgs, ha] at hval
      | some va =>
        obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv haW ha
        have hsemW : Lam.Prim.sem (.word .w64 .sub) [na, kLit] =
            some (Src.PrimResult.nat ((2 ^ 64 - kLit + na) % 2 ^ 64)) := by
          have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
          have h2 : decide (kLit < 2 ^ 64) = true := decide_eq_true hkLt
          show (if false then none
                else if decide (na < 2 ^ 64) && decide (kLit < 2 ^ 64) then
                  some (Src.PrimResult.nat ((2 ^ 64 - kLit + na) % 2 ^ 64))
                else none) = some (Src.PrimResult.nat ((2 ^ 64 - kLit + na) % 2 ^ 64))
          rw [h1, h2]; rfl
        have hlitK : (Arg.lit (.nat kLit)).eval ρ = some (.lit (.nat kLit)) := rfl
        simp only [evalRhs, evalArgs, ha, hlitK, Fir.primResult, Fir.natArgs, Option.map_some,
          hsemW, Sem.Result.ok.injEq] at hval
        subst hval
        exact Fir.Proof.Shape.leSound arrEnc cert _ _ _ hLeY
          (.natLt (Nat.mod_lt _ (by decide)))
    suffices H : _ ∧ _ from ⟨H.1, hValOk, H.2⟩
    cases ha : a.eval ρ with
    | none =>
      have hAddStuck : evalRhs P ρ (.prim .natAdd [c1, c2]) = .stuck := by
        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [evalRhs, evalArgs, ha]
      have hSubStuck : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) = .stuck := by
        simp [evalRhs, evalArgs, ha]
      refine ⟨?_, fun val hval => by rw [hSubStuck] at hval; cases hval⟩
      rw [Fir.eval_bindRhs P k ρ J u _ _ (fun _ _ h => by cases h),
          Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h), hAddStuck, hSubStuck]
      rfl
    | some va =>
      obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv haW ha
      have hlitC : (Arg.lit (.nat c)).eval ρ = some (.lit (.nat c)) := rfl
      have hlitK : (Arg.lit (.nat kLit)).eval ρ = some (.lit (.nat kLit)) := rfl
      have hlit264 : (Arg.lit (.nat (2 ^ 64))).eval (ρ.insert u (.lit (.nat (c + na)))) =
          some (.lit (.nat (2 ^ 64))) := rfl
      have hAdd : evalRhs P ρ (.prim .natAdd [c1, c2]) = .ok (.lit (.nat (c + na))) := by
        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hsem : Lam.Prim.sem .natAdd [c, na] = some (Src.PrimResult.nat (c + na)) := rfl
          simp only [evalRhs, evalArgs, hlitC, ha, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
        · have hsem : Lam.Prim.sem .natAdd [na, c] = some (Src.PrimResult.nat (c + na)) := by
            show some (Src.PrimResult.nat (na + c)) = some (Src.PrimResult.nat (c + na)); rw [Nat.add_comm]
          simp only [evalRhs, evalArgs, hlitC, ha, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      have hMod : evalRhs P (ρ.insert u (.lit (.nat (c + na))))
          (.prim .natMod [.var u, .lit (.nat (2 ^ 64))]) =
          .ok (.lit (.nat ((c + na) % 2 ^ 64))) := by
        have hu : (Arg.var u).eval (ρ.insert u (.lit (.nat (c + na)))) =
            some (.lit (.nat (c + na))) := by simp [Arg.eval, Src.NatMap.get?_insert_self]
        have hsem : Lam.Prim.sem .natMod [c + na, 2 ^ 64] = some (Src.PrimResult.nat ((c + na) % 2 ^ 64)) := rfl
        simp only [evalRhs, evalArgs, hu, hlit264, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      have hSub : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) =
          .ok (.lit (.nat ((c + na) % 2 ^ 64))) := by
        have hsem : Lam.Prim.sem (.word .w64 .sub) [na, kLit] =
            some (Src.PrimResult.nat ((c + na) % 2 ^ 64)) := by
          have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
          have h2 : decide (kLit < 2 ^ 64) = true := decide_eq_true hkLt
          have hcEq : 2 ^ 64 - kLit = c := by omega
          show (if false then none
                else if decide (na < 2 ^ 64) && decide (kLit < 2 ^ 64) then
                  some (Src.PrimResult.nat ((2 ^ 64 - kLit + na) % 2 ^ 64))
                else none) = some (Src.PrimResult.nat ((c + na) % 2 ^ 64))
          rw [h1, h2, hcEq]; rfl
        simp only [evalRhs, evalArgs, ha, hlitK, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      refine ⟨?_, fun val hval => by
        rw [hSub] at hval; cases hval; exact ⟨_, hAdd, hMod⟩⟩
      rw [Fir.eval_bindRhs P k ρ J u _ _ (fun _ _ h => by cases h), hAdd]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k _ J y _ _ (fun _ _ h => by cases h), hMod]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h), hSub]
      simp only [Sem.Result.bind_ok]
      apply eval_congr_unused _ hNoU
      intro v hvu
      by_cases hvy : v = y
      · subst hvy; simp [Src.NatMap.get?_insert_self]
      · rw [Src.NatMap.get?_insert_ne _ _ hvy, Src.NatMap.get?_insert_ne _ _ hvy,
            Src.NatMap.get?_insert_ne _ _ hvu]
  · cases hStep

private theorem foldWord64VarSubStep?_spec_envOk {fsh : FunShapes}
    {w m1 u y u' m2 : Nat} {b c1 c2 a : Arg} {k' : Code}
    (hStep : GuessLower.foldWord64VarSubStep? fsh w m1 b u c1 c2 y u' m2 k' = some a) :
    m1 = 2 ^ 64 ∧ m2 = 2 ^ 64 ∧ u' = u ∧ w ≠ u ∧ w ≠ y ∧ u ≠ y ∧
    GuessLower.codeReadsVar w k' = false ∧ GuessLower.codeReadsVar u k' = false ∧
    GuessLower.isWord64Arg fsh b = true ∧ GuessLower.isWord64Arg fsh a = true ∧
    GuessLower.argReadsVar w a = false ∧ (IxCC.Shape.Shape.natLt (2 ^ 64)).le (fsh.var y) = true ∧
    ((c1 = .var w ∧ c2 = a) ∨ (c1 = a ∧ c2 = .var w)) := by
  unfold GuessLower.foldWord64VarSubStep? at hStep
  split at hStep
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne, Bool.not_eq_true'] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, hwu⟩, hwy⟩, huy⟩, hNoW⟩, hNoU⟩, hbW⟩, hLeY⟩ := hc
    split at hStep
    · rename_i hc1
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc1
      simp only [Option.some.injEq] at hStep; subst hStep
      exact ⟨rfl, rfl, rfl, hwu, hwy, huy, hNoW, hNoU, hbW, hc1.2, hc1.1.2, hLeY,
        Or.inl ⟨hc1.1.1, rfl⟩⟩
    · split at hStep
      · rename_i hc2
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc2
        simp only [Option.some.injEq] at hStep; subst hStep
        exact ⟨rfl, rfl, rfl, hwu, hwy, huy, hNoW, hNoU, hbW, hc2.2, hc2.1.2, hLeY,
          Or.inr ⟨rfl, hc2.1.1⟩⟩
      · cases hStep
  · cases hStep

private theorem foldWord64VarSubStep_eval_eq {P : Program} {cert : ShapeCert} {fsh : FunShapes}
    {w m1 u y u' m2 k : Nat} {b c1 c2 a : Arg} {k' : Code} {ρ : Env} {J : List JEntry}
    (useOfNat : Bool)
    (hEnv : EnvOk cert arrEnc fsh ρ)
    (hStep : GuessLower.foldWord64VarSubStep? fsh w m1 b u c1 c2 y u'
      (if useOfNat then 2 ^ 64 else m2) k' = some a) :
    eval P k ρ J (.bind w (.prim .natSub [.lit (.nat m1), b])
      (.bind u (.prim .natAdd [c1, c2])
        (.bind y (if useOfNat then .prim (.word .w64 .ofNat) [.var u']
                  else .prim .natMod [.var u', .lit (.nat m2)]) k'))) =
    eval P k ρ J (.bind y (.prim (.word .w64 .sub) [a, b]) k') ∧
    (∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .ok val →
      ValOk cert arrEnc (fsh.var y) val) ∧
    (∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .ok val →
      ∃ v1 v2, evalRhs P ρ (.prim .natSub [.lit (.nat m1), b]) = .ok v1 ∧
        evalRhs P (ρ.insert w v1) (.prim .natAdd [c1, c2]) = .ok v2 ∧
        evalRhs P ((ρ.insert w v1).insert u v2)
          (if useOfNat then .prim (.word .w64 .ofNat) [.var u']
           else .prim .natMod [.var u', .lit (.nat m2)]) = .ok val) := by
  obtain ⟨rfl, hm2, hu', _, hwy, huy, hNoW, hNoU, hbW, haW, hNoA, hLeY, hOrder⟩ :=
    foldWord64VarSubStep?_spec_envOk hStep
  subst u'
  have hValOk : ∀ val, evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .ok val →
      ValOk cert arrEnc (fsh.var y) val := by
    intro val hval
    cases ha : a.eval ρ with
    | none => simp [evalRhs, evalArgs, ha] at hval
    | some va =>
      cases hb : b.eval ρ with
      | none => simp [evalRhs, evalArgs, ha, hb] at hval
      | some vb =>
        obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv haW ha
        obtain ⟨nb, hnb, rfl⟩ := word64Arg_val_of_envOk hEnv hbW hb
        have hsemW : Lam.Prim.sem (.word .w64 .sub) [na, nb] =
            some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := by
          have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
          have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
          show (if false then none
                else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                  some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
                else none) = some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
          rw [h1, h2]; rfl
        simp only [evalRhs, evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some,
          hsemW, Sem.Result.ok.injEq] at hval
        subst hval
        exact Fir.Proof.Shape.leSound arrEnc cert _ _ _ hLeY
          (.natLt (Nat.mod_lt _ (by decide)))
  suffices H : _ ∧ _ from ⟨H.1, hValOk, H.2⟩
  cases hb : b.eval ρ with
  | none =>
    have h1 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) = .stuck := by
      have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
      simp only [evalRhs, Fir.evalArgs_cons, hlit, hb, Option.bind_some, Option.bind_none,
        Option.map_none]
    have h2 : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .stuck := by
      cases ha : a.eval ρ with
      | none => simp only [evalRhs, Fir.evalArgs_cons, ha, Option.bind_none]
      | some _ => simp only [evalRhs, Fir.evalArgs_cons, ha, hb, Option.bind_some, Option.bind_none,
          Option.map_none]
    refine ⟨?_, fun val hval => by rw [h2] at hval; cases hval⟩
    rw [Fir.eval_bindRhs P k ρ J w _ _ (fun _ _ h => by cases h),
        Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h), h1, h2]
    rfl
  | some vb =>
    obtain ⟨nb, hnb, rfl⟩ := word64Arg_val_of_envOk hEnv hbW hb
    have hSub264 : evalRhs P ρ (.prim .natSub [.lit (.nat (2 ^ 64)), b]) =
        .ok (.lit (.nat (2 ^ 64 - nb))) := by
      have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ = some (.lit (.nat (2 ^ 64))) := rfl
      have hsem : Lam.Prim.sem .natSub [2 ^ 64, nb] = some (Src.PrimResult.nat (2 ^ 64 - nb)) := rfl
      simp only [evalRhs, evalArgs, hlit, hb, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
    set ρ₁ : Env := ρ.insert w (.lit (.nat (2 ^ 64 - nb)))
    have haEq1 : a.eval ρ₁ = a.eval ρ :=
      arg_eval_congr_unused (fun v hne => Src.NatMap.get?_insert_ne _ _ hne) hNoA
    cases ha : a.eval ρ with
    | none =>
      have ha1 : a.eval ρ₁ = none := haEq1.trans ha
      have hAddStuck : evalRhs P ρ₁ (.prim .natAdd [c1, c2]) = .stuck := by
        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hw1 : (Arg.var w).eval ρ₁ = some (.lit (.nat (2 ^ 64 - nb))) := by
            simp [Arg.eval, ρ₁, Src.NatMap.get?_insert_self]
          simp only [evalRhs, Fir.evalArgs_cons, hw1, ha1, Option.bind_none, Option.bind_some,
            Option.map_none]
        · simp only [evalRhs, Fir.evalArgs_cons, ha1, Option.bind_none]
      have hSubStuck : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) = .stuck := by
        simp only [evalRhs, Fir.evalArgs_cons, ha, Option.bind_none]
      refine ⟨?_, fun val hval => by rw [hSubStuck] at hval; cases hval⟩
      rw [Fir.eval_bindRhs P k ρ J w _ _ (fun _ _ h => by cases h), hSub264]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k ρ₁ J u _ _ (fun _ _ h => by cases h), hAddStuck,
          Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h), hSubStuck]
      rfl
    | some va =>
      obtain ⟨na, hna, rfl⟩ := word64Arg_val_of_envOk hEnv haW ha
      have ha1 : a.eval ρ₁ = some (.lit (.nat na)) := haEq1.trans ha
      have hw1 : (Arg.var w).eval ρ₁ = some (.lit (.nat (2 ^ 64 - nb))) := by
        simp [Arg.eval, ρ₁, Src.NatMap.get?_insert_self]
      have hAdd : evalRhs P ρ₁ (.prim .natAdd [c1, c2]) =
          .ok (.lit (.nat (2 ^ 64 - nb + na))) := by
        rcases hOrder with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · have hsem : Lam.Prim.sem .natAdd [2 ^ 64 - nb, na] =
              some (Src.PrimResult.nat (2 ^ 64 - nb + na)) := rfl
          simp only [evalRhs, evalArgs, hw1, ha1, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
        · have hsem : Lam.Prim.sem .natAdd [na, 2 ^ 64 - nb] =
              some (Src.PrimResult.nat (2 ^ 64 - nb + na)) := by
            show some (Src.PrimResult.nat (na + (2 ^ 64 - nb))) =
              some (Src.PrimResult.nat (2 ^ 64 - nb + na))
            rw [Nat.add_comm]
          simp only [evalRhs, evalArgs, hw1, ha1, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      set ρ₂ : Env := ρ₁.insert u (.lit (.nat (2 ^ 64 - nb + na)))
      have hu2 : (Arg.var u).eval ρ₂ = some (.lit (.nat (2 ^ 64 - nb + na))) := by
        simp [Arg.eval, ρ₂, Src.NatMap.get?_insert_self]
      have hThird : evalRhs P ρ₂
          (if useOfNat then .prim (.word .w64 .ofNat) [.var u]
           else .prim .natMod [.var u, .lit (.nat m2)]) =
          .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
        cases useOfNat with
        | true =>
          simp only [↓reduceIte]
          have hsem : Lam.Prim.sem (.word .w64 .ofNat) [2 ^ 64 - nb + na] =
              some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
          simp only [evalRhs, evalArgs, hu2, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hm2 ⊢
          subst hm2
          have hlit : (Arg.lit (.nat (2 ^ 64))).eval ρ₂ = some (.lit (.nat (2 ^ 64))) := rfl
          have hsem : Lam.Prim.sem .natMod [2 ^ 64 - nb + na, 2 ^ 64] =
              some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := rfl
          simp only [evalRhs, evalArgs, hu2, hlit, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      have hWSub : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) =
          .ok (.lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))) := by
        have hsem : Lam.Prim.sem (.word .w64 .sub) [na, nb] =
            some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64)) := by
          have h1 : decide (na < 2 ^ 64) = true := decide_eq_true hna
          have h2 : decide (nb < 2 ^ 64) = true := decide_eq_true hnb
          show (if false then none
                else if decide (na < 2 ^ 64) && decide (nb < 2 ^ 64) then
                  some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
                else none) = some (Src.PrimResult.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
          rw [h1, h2]; rfl
        simp only [evalRhs, evalArgs, ha, hb, Fir.primResult, Fir.natArgs, Option.map_some, hsem]
      have hNotCall3 : ∀ g as,
          (if useOfNat then Rhs.prim (.word .w64 .ofNat) [.var u]
           else Rhs.prim .natMod [.var u, .lit (.nat m2)]) ≠ .call g as := by
        cases useOfNat <;> intro g as h <;> cases h
      refine ⟨?_, fun val hval => by
        rw [hWSub] at hval; cases hval; exact ⟨_, _, hSub264, hAdd, hThird⟩⟩
      rw [Fir.eval_bindRhs P k ρ J w _ _ (fun _ _ h => by cases h), hSub264]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k ρ₁ J u _ _ (fun _ _ h => by cases h), hAdd]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k ρ₂ J y _ _ hNotCall3, hThird]
      simp only [Sem.Result.bind_ok]
      rw [Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h), hWSub]
      simp only [Sem.Result.bind_ok]
      set val : Val := .lit (.nat ((2 ^ 64 - nb + na) % 2 ^ 64))
      trans eval P k (ρ₁.insert y val) J k'
      · apply eval_congr_unused _ hNoU
        intro v hvu
        by_cases hvy : v = y
        · subst hvy; simp [Src.NatMap.get?_insert_self]
        · rw [Src.NatMap.get?_insert_ne _ _ hvy, Src.NatMap.get?_insert_ne _ _ hvy,
              Src.NatMap.get?_insert_ne _ _ hvu]
      · apply eval_congr_unused _ hNoW
        intro v hvw
        by_cases hvy : v = y
        · subst hvy; simp [Src.NatMap.get?_insert_self]
        · rw [Src.NatMap.get?_insert_ne _ _ hvy, Src.NatMap.get?_insert_ne _ _ hvy,
              Src.NatMap.get?_insert_ne _ _ hvw]

private inductive JStackFoldW64 (fsh : FunShapes) : List JEntry → List JEntry → Prop where
  | nil : JStackFoldW64 fsh [] []
  | cons {e' e : JEntry} {J' J : List JEntry} {doFold : Bool}
      (hid : e'.id = e.id) (hch : e'.charged = e.charged) (hps : e'.params = e.params)
      (hrec : e'.isRec = e.isRec) (henv : e'.env = e.env)
      (hbody : e'.body = if doFold = true then GuessLower.foldWord64Code fsh e.body else e.body)
      (hrest : JStackFoldW64 fsh J' J) :
      JStackFoldW64 fsh (e' :: J') (e :: J)

private theorem lookupJ_foldW64 {fsh : FunShapes} {j : Fir.JoinId} :
    ∀ {J' J : List JEntry} {e : JEntry} {rest : List JEntry},
      JStackFoldW64 fsh J' J →
      lookupJ j J = some (e, rest) →
      ∃ e' rest' doFold,
        lookupJ j J' = some (e', rest') ∧
        e'.id = e.id ∧ e'.charged = e.charged ∧ e'.params = e.params ∧
        e'.isRec = e.isRec ∧ e'.env = e.env ∧
        e'.body = (if doFold = true then GuessLower.foldWord64Code fsh e.body else e.body) ∧
        JStackFoldW64 fsh rest' rest
  | [], [], _, _, .nil, h => by simp [lookupJ] at h
  | e' :: J', e :: J, _, _, .cons hid hch hps hrec henv hbody hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp only [heq, ↓reduceIte] at h ⊢
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨e', J', _, rfl, hid, hch, hps, hrec, henv, hbody, hrest⟩
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_foldW64 hrest h

private theorem lookupJ_foldW64_none {fsh : FunShapes} {j : Fir.JoinId} :
    ∀ {J' J : List JEntry},
      JStackFoldW64 fsh J' J →
      lookupJ j J = none → lookupJ j J' = none
  | [], [], .nil, _ => rfl
  | e' :: J', e :: J, .cons hid _ _ _ _ _ hrest, h => by
    simp only [lookupJ, hid] at h ⊢
    by_cases heq : e.id = j
    · simp [heq] at h
    · simp only [heq, ↓reduceIte] at h ⊢
      exact lookupJ_foldW64_none hrest h

private theorem foldWord64Rhs_ne_call (fsh : FunShapes) (y : Fir.Var) (r : Rhs)
    (hnc : ∀ g as, r ≠ .call g as) :
    ∀ g as, GuessLower.foldWord64Rhs fsh y r ≠ .call g as := by
  intro g as h
  unfold GuessLower.foldWord64Rhs at h
  cases r with
  | call g' as' => exact hnc g' as' rfl
  | arg _ | ctor _ _ | proj _ _ _ => cases h
  | prim op ps =>
    cases op with
    | word w wop =>
      cases w with
      | w8 | w16 | w32 => cases h
      | w64 =>
        cases wop with
        | toNat =>
          rcases ps with _ | ⟨a, _ | _⟩
          · cases h
          · dsimp only at h; split at h <;> cases h
          · cases h
        | _ => cases h
    | natMod =>
      rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases h
      · cases h
      · cases b with
        | lit l =>
          cases l with
          | nat m => dsimp only at h; split at h <;> (try split at h) <;> cases h
          | str _ => cases h
        | var _ | erased => cases h
      · cases b with
        | lit l => cases l <;> cases h
        | var _ | erased => cases h
    | natLand | natLor | natXor =>
      rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases h
      · cases h
      · dsimp only at h; split at h <;> cases h
      · cases h
    | natPow | natShl =>
      rcases ps with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases h
      · simp at h
      · cases a with
        | lit la =>
          cases la with
          | nat _ =>
            cases b with
            | lit lb =>
              cases lb with
              | nat _ => dsimp only at h; split at h <;> cases h
              | str _ => cases h
            | var _ | erased => cases h
          | str _ => cases h
        | var _ | erased => cases h
      · simp at h
    | _ => cases h

private theorem foldWord64_aux (P : Program) (cert : ShapeCert)
    (hchk : Checked P cert) :
    let P' := GuessLower.foldWord64 P cert
    ∀ k,
      (∀ f vs, ValsOk cert arrEnc (cert.fn f).params vs → evalCall P' k f vs = evalCall P k f vs) ∧
      (∀ (w : Nat) (fsh fsc : FunShapes) (doFold : Bool)
         (ρ : Env) (J' J : List JEntry) (c : Code),
        c.size + jweight J ≤ w →
        ShapesRefine cert arrEnc fsc fsh →
        EnvOk cert arrEnc fsc ρ →
        JStackRefines P cert arrEnc fsh J → JStackFoldW64 fsh J' J →
        CodeOk P cert fsc c →
        eval P' k ρ J' (if doFold then GuessLower.foldWord64Code fsh c else c) =
          eval P k ρ J c) := by
  intro P' k
  induction k using Nat.strongRecOn with
  | ind k ihk =>
    have hCall : ∀ f vs, ValsOk cert arrEnc (cert.fn f).params vs →
        evalCall P' k f vs = evalCall P k f vs := by
      intro f vs hvs
      rw [Fir.evalCall_eq, Fir.evalCall_eq]
      rcases foldWord64_fun? P cert f with hSame | ⟨fd, hPf, hPf'⟩
      · rw [hSame]
        cases hPf : P.fun? f with
        | none => rfl
        | some fd =>
          simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun]
          split
          · cases k with
            | zero => rfl
            | succ k' =>
              simp only [Sem.later]
              obtain ⟨hParamsOk, hBodyOk⟩ := hchk.funs f fd hPf
              have hEnvOk := Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
                (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hParamsOk hvs
              exact (ihk k' (Nat.lt_succ_self k')).2 _ (cert.fn f) (cert.fn f) false
                _ [] [] fd.body (Nat.le_refl _) (ShapesRefine.refl _) hEnvOk .nil .nil hBodyOk
          · rfl
      · rw [hPf, hPf']
        simp only [Sem.Result.ofOption, Sem.Result.bind_ok, Fir.callFun]
        split
        · cases k with
          | zero => rfl
          | succ k' =>
            simp only [Sem.later]
            obtain ⟨hParamsOk, hBodyOk⟩ := hchk.funs f fd hPf
            have hEnvOk := Fir.Proof.Shape.envOk_bindAll _ _ _ .leaf
              (Fir.Proof.Shape.envOk_leaf cert arrEnc _) hParamsOk hvs
            exact (ihk k' (Nat.lt_succ_self k')).2 _ (cert.fn f) (cert.fn f) true
              _ [] [] fd.body (Nat.le_refl _) (ShapesRefine.refl _) hEnvOk .nil .nil hBodyOk
        · rfl
    refine ⟨hCall, ?_⟩
    intro w
    induction w using Nat.strongRecOn with
    | ind w ihw =>
      intro fsh fsc doFold ρ J' J c hle hR hEnv hJOk hJF hc
      have hP'Rhs : ∀ ρ0 r0, evalRhs P' ρ0 r0 = evalRhs P ρ0 r0 := fun ρ0 r0 => by
        cases r0 <;> rfl
      have hBind1 : ∀ (x : Fir.Var) (r : Rhs) (rest : Code) (df : Bool) (r' : Rhs),
          Code.size (.bind x r rest) + jweight J ≤ w →
          (r' = r ∨ r' = GuessLower.foldWord64Rhs fsh x r) →
          CodeOk P cert fsc (.bind x r rest) →
          eval P' k ρ J' (.bind x r' (if df then GuessLower.foldWord64Code fsh rest else rest)) =
            eval P k ρ J (.bind x r rest) := by
        intro x r rest df r' hleB hr' hcB
        cases hcB with
        | bind hRhsOk hRestOk =>
          have hlt : rest.size + jweight J < w := by simp only [Code.size] at hleB; omega
          by_cases hcall : ∃ g as, r = .call g as
          · obtain ⟨g, as, rfl⟩ := hcall
            have hrEq : r' = .call g as := by
              rcases hr' with rfl | rfl <;> rfl
            rw [hrEq, Fir.eval_bindCall, Fir.eval_bindCall]
            cases has : evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              obtain ⟨hArgsOk, hRetImp⟩ := Fir.Proof.Shape.rhsOk_call_inv arrEnc hRhsOk
              have hVsOk := Fir.Proof.Shape.argsSound hEnv _ _ _ hArgsOk has
              rw [hCall g vs hVsOk]
              cases hRes : evalCall P k g vs with
              | ok val =>
                simp only [Sem.Result.bind_ok]
                have hValOk := hRetImp val (evalCall_shapeSound hchk hVsOk hRes)
                exact ihw _ hlt fsh fsc df (ρ.insert x val) J' J rest (Nat.le_refl _) hR
                  (Fir.Proof.Shape.envOk_insert hEnv hValOk) hJOk hJF hRestOk
              | timeout | resource _ | trap | stuck => rfl
          · have hnc : ∀ g as, r ≠ .call g as := fun g as heq => hcall ⟨g, as, heq⟩
            have hnc' : ∀ g as, r' ≠ .call g as := by
              rcases hr' with rfl | rfl
              · exact hnc
              · exact foldWord64Rhs_ne_call fsh x r hnc
            rw [Fir.eval_bindRhs P' k ρ J' x r' _ hnc',
                Fir.eval_bindRhs P k ρ J x r rest hnc,
                hP'Rhs]
            have hEqR : evalRhs P ρ r' = evalRhs P ρ r := by
              rcases hr' with rfl | rfl
              · rfl
              · exact evalRhs_foldWord64Rhs_of_envOk (hR.envOk hEnv)
            rw [hEqR]
            cases hRes : evalRhs P ρ r with
            | ok val =>
              simp only [Sem.Result.bind_ok]
              have hValOk := Fir.Proof.Shape.rhsSound hchk.wf hEnv hRhsOk hRes
              exact ihw _ hlt fsh fsc df (ρ.insert x val) J' J rest (Nat.le_refl _) hR
                (Fir.Proof.Shape.envOk_insert hEnv hValOk) hJOk hJF hRestOk
            | timeout | resource _ | trap | stuck => rfl
        | caseNatBound hfact hne hboolNe hRhsOk haltsB hdOk =>
          rename_i op args fact alts d
          have hnc' : ∀ g as, r' ≠ .call g as := by
            rcases hr' with rfl | rfl
            · intro g as h; cases h
            · exact foldWord64Rhs_ne_call fsh x _ (fun _ _ h => by cases h)
          have hStep : (if df then GuessLower.foldWord64Code fsh (.case x alts d) else .case x alts d) =
              .case x (if df then GuessLower.foldWord64Alts fsh alts else alts)
                (if df then GuessLower.foldWord64Opt fsh d else d) := by
            cases df with
            | false => rfl
            | true => simp only [↓reduceIte, GuessLower.foldWord64Code]
          rw [hStep, Fir.eval_bindRhs P' k ρ J' x r' _ hnc',
              Fir.eval_bindRhs P k ρ J x (.prim op args) _ (fun _ _ h => by cases h), hP'Rhs]
          have hEqR : evalRhs P ρ r' = evalRhs P ρ (.prim op args) := by
            rcases hr' with rfl | rfl
            · rfl
            · exact evalRhs_foldWord64Rhs_of_envOk (hR.envOk hEnv)
          rw [hEqR]
          cases hRes : evalRhs P ρ (.prim op args) with
          | ok val =>
            simp only [Sem.Result.bind_ok]
            have hEnv' : EnvOk cert arrEnc fsc (ρ.insert x val) :=
              Fir.Proof.Shape.envOk_insert hEnv (Fir.Proof.Shape.rhsSound hchk.wf hEnv hRhsOk hRes)
            rw [Fir.eval_case, Fir.eval_case]
            simp only [Src.NatMap.get?_insert, ↓reduceIte, Sem.Result.ofOption, Sem.Result.bind_ok]
            have hK : P'.known = P.known := rfl
            rw [hK]
            cases hct : val.asCtor P.known with
            | none => rfl
            | some pair =>
              rcases pair with ⟨key, _⟩
              simp only
              have hWalk : ∀ (as' : List Alt),
                  Fir.Shape.AltsOkBound P cert fsc fact as' →
                  Code.altsSize as' + Code.optSize d + 3 + jweight J ≤ w →
                  evalAlts P' k (ρ.insert x val) J' key
                    (if df then GuessLower.foldWord64Alts fsh as' else as')
                    (if df then GuessLower.foldWord64Opt fsh d else d) =
                  evalAlts P k (ρ.insert x val) J key as' d := by
                intro as'
                induction as' with
                | nil =>
                  intro _ hsz
                  have hN : (if df then GuessLower.foldWord64Alts fsh [] else []) = [] := by
                    cases df with
                    | false => rfl
                    | true => simp only [↓reduceIte, GuessLower.foldWord64Alts]
                  rw [hN, Fir.evalAlts_nil, Fir.evalAlts_nil]
                  cases d with
                  | none =>
                    have hD : (if df then GuessLower.foldWord64Opt fsh none else none) = none := by
                      cases df with
                      | false => rfl
                      | true => simp only [↓reduceIte, GuessLower.foldWord64Opt]
                    rw [hD]
                  | some dc =>
                    cases hdOk with
                    | present hdc =>
                      have hD : (if df then GuessLower.foldWord64Opt fsh (some dc) else some dc) =
                          some (if df then GuessLower.foldWord64Code fsh dc else dc) := by
                        cases df with
                        | false => rfl
                        | true => simp only [↓reduceIte, GuessLower.foldWord64Opt]
                      rw [hD]
                      exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                        fsh fsc df (ρ.insert x val) J' J dc (Nat.le_refl _) hR hEnv' hJOk hJF hdc
                | cons a rest ihA =>
                  intro hca hsz
                  cases a with
                  | mk akey abody =>
                    cases hca with
                    | cons hb hr =>
                      have hC : (if df then GuessLower.foldWord64Alts fsh (.mk akey abody :: rest)
                          else .mk akey abody :: rest) =
                          .mk akey (if df then GuessLower.foldWord64Code fsh abody else abody) ::
                            (if df then GuessLower.foldWord64Alts fsh rest else rest) := by
                        cases df with
                        | false => rfl
                        | true => simp only [↓reduceIte, GuessLower.foldWord64Alts]
                      rw [hC, Fir.evalAlts_cons, Fir.evalAlts_cons]
                      by_cases hkey : akey = key
                      · simp only [hkey, ↓reduceIte]
                        have hlt : abody.size + jweight J < w := by
                          simp only [Code.altsSize] at hsz; omega
                        subst hkey
                        cases hmatch : fact.matchesKey P.known akey with
                        | false =>
                          simp only [hmatch, Bool.false_eq_true, ↓reduceIte] at hb
                          exact ihw _ hlt fsh fsc df (ρ.insert x val) J' J abody
                            (Nat.le_refl _) hR hEnv' hJOk hJF hb
                        | true =>
                          simp only [hmatch, ↓reduceIte] at hb
                          obtain ⟨n, hget, hltN⟩ :=
                            Fir.Proof.Shape.natBound_sound hfact hboolNe hRes hct hmatch
                          have hget' : (ρ.insert x val).get? fact.var = some (.lit (.nat n)) := by
                            rw [Src.NatMap.get?_insert, ite_eq_right hne]
                            exact hget
                          exact ihw _ hlt fsh (fsc.refineVar fact.var fact.bound) df
                            (ρ.insert x val) J' J abody (Nat.le_refl _) (hR.refineVar _ _)
                            (Fir.Proof.Shape.envOk_refineVar hEnv' hget' hltN) hJOk hJF hb
                      · simp only [hkey, ↓reduceIte]
                        exact ihA hr (by simp only [Code.altsSize] at hsz ⊢; omega)
              exact hWalk alts haltsB (by simp only [Code.size] at hleB; omega)
          | timeout | resource _ | trap | stuck => rfl
      cases doFold with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases c with
        | trap => simp [Fir.eval_trap]
        | ret a => simp only [Fir.eval_ret]
        | tcall g as =>
          cases hc with
          | tcall hargs _ =>
            rw [Fir.eval_tcall, Fir.eval_tcall]
            cases has : evalArgs ρ as with
            | none => rfl
            | some vs =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              exact hCall g vs (Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has)
        | bind x r rest =>
          exact hBind1 x r rest false r hle (Or.inl rfl) hc
        | jp j ps isRec b rest =>
          cases hc with
          | jp hpsOk hbOk hrestOk =>
            rw [Fir.eval_jp, Fir.eval_jp]
            have hlt : rest.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) < w := by
              simp only [Code.size, jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihw _ hlt fsh fsc false ρ _ _ rest (Nat.le_refl _) hR hEnv
              (.cons hR hEnv hpsOk hbOk hJOk)
              (.cons rfl rfl rfl rfl rfl (doFold := false) rfl hJF)
              hrestOk
        | jmp j as =>
          cases hc with
          | jmp hargs =>
            rw [Fir.eval_jmp, Fir.eval_jmp]
            cases hlu : lookupJ j J with
            | none => rw [lookupJ_foldW64_none hJF hlu]; rfl
            | some pair =>
              rcases pair with ⟨e, rest⟩
              obtain ⟨e', rest', dfE, hlu', hid, hch, hps, hrec, henv, hbodyE, hrestF⟩ :=
                lookupJ_foldW64 hJF hlu
              obtain ⟨fsE, hRE, hjEq, hEnvE, hParamsE, hBodyOkE, hRestOkE⟩ := JStackRefines.lookupJ hJOk hlu
              rw [hlu']
              dsimp only [Sem.Result.ofOption, Sem.Result.bind]
              cases has : evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only [Sem.Result.ofOption, Sem.Result.bind]
                unfold jumpTo
                rw [hps, hch, henv]
                split
                · have hVsOk := Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has
                  have hVsOkE : ValsOk cert arrEnc (fsE.join j) vs := by
                    rw [hRE.join j, ← hR.join j]; exact hVsOk
                  have hEnvBind := Fir.Proof.Shape.envOk_bindAll _ _ _ e.env hEnvE hParamsE hVsOkE
                  have hAfterOk : JStackRefines P cert arrEnc fsh (e.after rest) := by
                    unfold Fir.JEntry.after; split
                    · exact .cons hRE hEnvE (hjEq.symm ▸ hParamsE) hBodyOkE hRestOkE
                    · exact hRestOkE
                  have hAfterF : JStackFoldW64 fsh (e'.after rest') (e.after rest) := by
                    unfold Fir.JEntry.after; rw [hrec]; split
                    · exact .cons hid rfl hps rfl henv hbodyE hrestF
                    · exact hrestF
                  cases hce : e.charged with
                  | true =>
                    simp only [↓reduceIte]
                    cases k with
                    | zero => rfl
                    | succ k' =>
                      simp only [Sem.later]; rw [hbodyE]
                      exact (ihk k' (Nat.lt_succ_self k')).2 _ fsh fsE dfE _ _ _ e.body
                        (Nat.le_refl _) hRE hEnvBind hAfterOk hAfterF hBodyOkE
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte]
                    have hlw := Fir.lookupJ_weight j hlu
                    have hw : e.body.size + jweight (e.after rest) < w := by
                      rw [Fir.JEntry.jweight_after]
                      simp only [Code.size, Fir.JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hle hlw ⊢
                      omega
                    rw [hbodyE]
                    exact ihw _ hw fsh fsE dfE _ _ _ e.body (Nat.le_refl _) hRE
                      hEnvBind hAfterOk hAfterF hBodyOkE
                · rfl
        | case x alts d =>
          cases hc with
          | case haltsOk hdOk =>
            rw [Fir.eval_case, Fir.eval_case]
            cases hx : ρ.get? x with
            | none => rfl
            | some xv =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              have hK : P'.known = P.known := rfl
              rw [hK]
              cases hct : xv.asCtor P.known with
              | none => rfl
              | some pair =>
                rcases pair with ⟨key, _⟩
                simp only
                have hWalk : ∀ (as' : List Alt),
                    Fir.Shape.AltsOk P cert fsc as' →
                    Code.altsSize as' + Code.optSize d + 2 + jweight J ≤ w →
                    evalAlts P' k ρ J' key as' d = evalAlts P k ρ J key as' d := by
                  intro as'
                  induction as' with
                  | nil =>
                    intro _ hsz
                    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                    cases d with
                    | none => rfl
                    | some dc =>
                      cases hdOk with
                      | present hdc =>
                        exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                          fsh fsc false ρ J' J dc (Nat.le_refl _) hR hEnv hJOk hJF hdc
                  | cons a rest ihA =>
                    intro hca hsz
                    cases a with
                    | mk akey abody =>
                      cases hca with
                      | cons hb hr =>
                        rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                        by_cases hkey : akey = key
                        · simp only [hkey, ↓reduceIte]
                          exact ihw _ (by simp only [Code.altsSize] at hsz; omega)
                            fsh fsc false ρ J' J abody (Nat.le_refl _) hR hEnv hJOk hJF hb
                        · simp only [hkey, ↓reduceIte]
                          exact ihA hr (by simp only [Code.altsSize] at hsz ⊢; omega)
                exact hWalk alts haltsOk (by simpa only [Code.size] using hle)
      | true =>
        simp only [↓reduceIte]
        revert hle hc
        unfold GuessLower.foldWord64Code
        split <;> intro hle hc
        · rename_i wv m1 b u c1 c2 y u' m2 k'
          cases hStep : GuessLower.foldWord64VarSubStep? fsh wv m1 b u c1 c2 y u' m2 k' with
          | none =>
            exact hBind1 wv (.prim .natSub [.lit (.nat m1), b]) _ true _ hle (Or.inr rfl) hc
          | some a =>
            obtain ⟨hEqStep, -, hChain⟩ := foldWord64VarSubStep_eval_eq false (hR.envOk hEnv) hStep
            simp only [Bool.false_eq_true, ↓reduceIte] at hEqStep hChain
            rw [hEqStep]
            cases hc with
            | bind hSubOk hc2 =>
              cases hc2 with
              | bind hAddOk hc3 =>
                cases hc3 with
                | bind hThirdOk hK'Ok =>
                  have hlt : k'.size + jweight J < w := by simp only [Code.size] at hle; omega
                  rw [Fir.eval_bindRhs P' k ρ J' y _ _ (fun _ _ h => by cases h),
                      Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h),
                      hP'Rhs]
                  cases hRes : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) with
                  | ok val =>
                    simp only [Sem.Result.bind_ok]
                    obtain ⟨v1, v2, h1, h2, h3⟩ := hChain val hRes
                    have hE1 := Fir.Proof.Shape.envOk_insert hEnv
                      (Fir.Proof.Shape.rhsSound hchk.wf hEnv hSubOk h1)
                    have hE2 := Fir.Proof.Shape.envOk_insert hE1
                      (Fir.Proof.Shape.rhsSound hchk.wf hE1 hAddOk h2)
                    exact ihw _ hlt fsh fsc true (ρ.insert y val) J' J k' (Nat.le_refl _) hR
                      (Fir.Proof.Shape.envOk_insert hEnv
                        (Fir.Proof.Shape.rhsSound hchk.wf hE2 hThirdOk h3)) hJOk hJF hK'Ok
                  | timeout | resource _ | trap | stuck => rfl
                | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
        · rename_i wv m1 b u c1 c2 y u' k'
          cases hStep : GuessLower.foldWord64VarSubStep? fsh wv m1 b u c1 c2 y u' (2 ^ 64) k' with
          | none =>
            exact hBind1 wv (.prim .natSub [.lit (.nat m1), b]) _ true _ hle (Or.inr rfl) hc
          | some a =>
            obtain ⟨hEqStep, -, hChain⟩ := foldWord64VarSubStep_eval_eq (m2 := 2 ^ 64) true (hR.envOk hEnv) hStep
            simp only [↓reduceIte] at hEqStep hChain
            rw [hEqStep]
            cases hc with
            | bind hSubOk hc2 =>
              cases hc2 with
              | bind hAddOk hc3 =>
                cases hc3 with
                | bind hThirdOk hK'Ok =>
                  have hlt : k'.size + jweight J < w := by simp only [Code.size] at hle; omega
                  rw [Fir.eval_bindRhs P' k ρ J' y _ _ (fun _ _ h => by cases h),
                      Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h),
                      hP'Rhs]
                  cases hRes : evalRhs P ρ (.prim (.word .w64 .sub) [a, b]) with
                  | ok val =>
                    simp only [Sem.Result.bind_ok]
                    obtain ⟨v1, v2, h1, h2, h3⟩ := hChain val hRes
                    have hE1 := Fir.Proof.Shape.envOk_insert hEnv
                      (Fir.Proof.Shape.rhsSound hchk.wf hEnv hSubOk h1)
                    have hE2 := Fir.Proof.Shape.envOk_insert hE1
                      (Fir.Proof.Shape.rhsSound hchk.wf hE1 hAddOk h2)
                    exact ihw _ hlt fsh fsc true (ρ.insert y val) J' J k' (Nat.le_refl _) hR
                      (Fir.Proof.Shape.envOk_insert hEnv
                        (Fir.Proof.Shape.rhsSound hchk.wf hE2 hThirdOk h3)) hJOk hJF hK'Ok
                  | timeout | resource _ | trap | stuck => rfl
                | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
        · rename_i u c1 c2 y u' m k'
          cases hStep : GuessLower.foldWord64SubStep? fsh u c1 c2 y u' m k' with
          | none =>
            cases hc with
            | bind hAddOk hc2 =>
              cases hc2 with
              | bind hModOk hK'Ok =>
                rw [Fir.eval_bindRhs P' k ρ J' u _ _ (fun _ _ h => by cases h),
                    Fir.eval_bindRhs P k ρ J u _ _ (fun _ _ h => by cases h),
                    hP'Rhs]
                cases hRes1 : evalRhs P ρ (.prim .natAdd [c1, c2]) with
                | ok v1 =>
                  simp only [Sem.Result.bind_ok]
                  have hEnv1 := Fir.Proof.Shape.envOk_insert hEnv
                    (Fir.Proof.Shape.rhsSound hchk.wf hEnv hAddOk hRes1)
                  have hnc2 := foldWord64Rhs_ne_call fsh y (.prim .natMod [.var u', .lit (.nat m)])
                    (fun _ _ h => by cases h)
                  rw [Fir.eval_bindRhs P' k (ρ.insert u v1) J' y _ _ hnc2,
                      Fir.eval_bindRhs P k (ρ.insert u v1) J y _ _ (fun _ _ h => by cases h),
                      hP'Rhs, evalRhs_foldWord64Rhs_of_envOk (hR.envOk hEnv1)]
                  cases hRes2 : evalRhs P (ρ.insert u v1) (.prim .natMod [.var u', .lit (.nat m)]) with
                  | ok v2 =>
                    simp only [Sem.Result.bind_ok]
                    have hEnv2 := Fir.Proof.Shape.envOk_insert hEnv1
                      (Fir.Proof.Shape.rhsSound hchk.wf hEnv1 hModOk hRes2)
                    have hlt : k'.size + jweight J < w := by simp only [Code.size] at hle; omega
                    exact ihw _ hlt fsh fsc true ((ρ.insert u v1).insert y v2) J' J k' (Nat.le_refl _) hR
                      hEnv2 hJOk hJF hK'Ok
                  | timeout | resource _ | trap | stuck => rfl
                | timeout | resource _ | trap | stuck => rfl
              | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
          | some pair =>
            rcases pair with ⟨a, kLit⟩
            obtain ⟨hEqStep, -, hChain⟩ := foldWord64SubStep_eval_eq (hR.envOk hEnv) hStep
            rw [hEqStep]
            cases hc with
            | bind hAddOk hc2 =>
              cases hc2 with
              | bind hModOk hK'Ok =>
                have hlt : k'.size + jweight J < w := by simp only [Code.size] at hle; omega
                rw [Fir.eval_bindRhs P' k ρ J' y _ _ (fun _ _ h => by cases h),
                    Fir.eval_bindRhs P k ρ J y _ _ (fun _ _ h => by cases h),
                    hP'Rhs]
                cases hRes : evalRhs P ρ (.prim (.word .w64 .sub) [a, .lit (.nat kLit)]) with
                | ok val =>
                  simp only [Sem.Result.bind_ok]
                  obtain ⟨v1, h1, h2⟩ := hChain val hRes
                  have hE1 := Fir.Proof.Shape.envOk_insert hEnv
                    (Fir.Proof.Shape.rhsSound hchk.wf hEnv hAddOk h1)
                  exact ihw _ hlt fsh fsc true (ρ.insert y val) J' J k' (Nat.le_refl _) hR
                    (Fir.Proof.Shape.envOk_insert hEnv
                      (Fir.Proof.Shape.rhsSound hchk.wf hE1 hModOk h2)) hJOk hJF hK'Ok
                | timeout | resource _ | trap | stuck => rfl
              | caseNatBound hfact => simp [Fir.Shape.natBoundOfPrim] at hfact
        · rename_i x r rest _ _ _
          exact hBind1 x r rest true _ hle (Or.inr rfl) hc
        · rename_i j ps isRec b rest
          cases hc with
          | jp hpsOk hbOk hrestOk =>
            rw [Fir.eval_jp, Fir.eval_jp]
            have hlt : rest.size + jweight ({ id := j, charged := false, env := ρ, params := ps, body := b, isRec } :: J) < w := by
              simp only [Code.size, jweight, Fir.JEntry.weight, Bool.false_eq_true, ↓reduceIte] at hle ⊢
              omega
            exact ihw _ hlt fsh fsc true ρ _ _ rest (Nat.le_refl _) hR hEnv
              (.cons hR hEnv hpsOk hbOk hJOk)
              (.cons rfl rfl rfl rfl rfl (doFold := true) rfl hJF)
              hrestOk
        · rename_i x alts d
          cases hc with
          | case haltsOk hdOk =>
            rw [Fir.eval_case, Fir.eval_case]
            cases hx : ρ.get? x with
            | none => rfl
            | some xv =>
              simp only [Sem.Result.ofOption, Sem.Result.bind_ok]
              have hK : P'.known = P.known := rfl
              rw [hK]
              cases hct : xv.asCtor P.known with
              | none => rfl
              | some pair =>
                rcases pair with ⟨key, _⟩
                simp only
                have hWalk : ∀ (as' : List Alt),
                    Fir.Shape.AltsOk P cert fsc as' →
                    Code.altsSize as' + Code.optSize d + 2 + jweight J ≤ w →
                    evalAlts P' k ρ J' key (GuessLower.foldWord64Alts fsh as')
                      (GuessLower.foldWord64Opt fsh d) =
                    evalAlts P k ρ J key as' d := by
                  intro as'
                  induction as' with
                  | nil =>
                    intro _ hsz
                    unfold GuessLower.foldWord64Alts
                    rw [Fir.evalAlts_nil, Fir.evalAlts_nil]
                    cases d with
                    | none => unfold GuessLower.foldWord64Opt; rfl
                    | some dc =>
                      unfold GuessLower.foldWord64Opt
                      cases hdOk with
                      | present hdc =>
                        exact ihw _ (by simp only [Code.altsSize, Code.optSize] at hsz; omega)
                          fsh fsc true ρ J' J dc (Nat.le_refl _) hR hEnv hJOk hJF hdc
                  | cons a rest ihA =>
                    intro hca hsz
                    cases a with
                    | mk akey abody =>
                      cases hca with
                      | cons hb hr =>
                        unfold GuessLower.foldWord64Alts
                        rw [Fir.evalAlts_cons, Fir.evalAlts_cons]
                        by_cases hkey : akey = key
                        · simp only [hkey, ↓reduceIte]
                          exact ihw _ (by simp only [Code.altsSize] at hsz; omega)
                            fsh fsc true ρ J' J abody (Nat.le_refl _) hR hEnv hJOk hJF hb
                        · simp only [hkey, ↓reduceIte]
                          exact ihA hr (by simp only [Code.altsSize] at hsz ⊢; omega)
                exact hWalk alts haltsOk (by simpa only [Code.size] using hle)
        · rename_i _ _ _ hne4 hne5 hne6
          cases c with
          | bind _ _ _ => exact absurd rfl (hne4 _ _ _)
          | jp _ _ _ _ _ => exact absurd rfl (hne5 _ _ _ _ _)
          | case _ _ _ => exact absurd rfl (hne6 _ _ _)
          | jmp j as =>
            cases hc with
            | jmp hargs =>
              rw [Fir.eval_jmp, Fir.eval_jmp]
              cases hlu : lookupJ j J with
              | none => rw [lookupJ_foldW64_none hJF hlu]; rfl
              | some pair =>
                rcases pair with ⟨e, rest⟩
                obtain ⟨e', rest', dfE, hlu', hid, hch, hps, hrec, henv, hbodyE, hrestF⟩ :=
                  lookupJ_foldW64 hJF hlu
                obtain ⟨fsE, hRE, hjEq, hEnvE, hParamsE, hBodyOkE, hRestOkE⟩ := JStackRefines.lookupJ hJOk hlu
                rw [hlu']
                dsimp only [Sem.Result.ofOption, Sem.Result.bind]
                cases has : evalArgs ρ as with
                | none => rfl
                | some vs =>
                  dsimp only [Sem.Result.ofOption, Sem.Result.bind]
                  unfold jumpTo
                  rw [hps, hch, henv]
                  split
                  · have hVsOk := Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has
                    have hVsOkE : ValsOk cert arrEnc (fsE.join j) vs := by
                      rw [hRE.join j, ← hR.join j]; exact hVsOk
                    have hEnvBind := Fir.Proof.Shape.envOk_bindAll _ _ _ e.env hEnvE hParamsE hVsOkE
                    have hAfterOk : JStackRefines P cert arrEnc fsh (e.after rest) := by
                      unfold Fir.JEntry.after; split
                      · exact .cons hRE hEnvE (hjEq.symm ▸ hParamsE) hBodyOkE hRestOkE
                      · exact hRestOkE
                    have hAfterF : JStackFoldW64 fsh (e'.after rest') (e.after rest) := by
                      unfold Fir.JEntry.after; rw [hrec]; split
                      · exact .cons hid rfl hps rfl henv hbodyE hrestF
                      · exact hrestF
                    cases hce : e.charged with
                    | true =>
                      simp only [↓reduceIte]
                      cases k with
                      | zero => rfl
                      | succ k' =>
                        simp only [Sem.later]; rw [hbodyE]
                        exact (ihk k' (Nat.lt_succ_self k')).2 _ fsh fsE dfE _ _ _ e.body
                          (Nat.le_refl _) hRE hEnvBind hAfterOk hAfterF hBodyOkE
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      have hlw := Fir.lookupJ_weight j hlu
                      have hw : e.body.size + jweight (e.after rest) < w := by
                        rw [Fir.JEntry.jweight_after]
                        simp only [Code.size, Fir.JEntry.weight, hce, Bool.false_eq_true, ↓reduceIte] at hle hlw ⊢
                        omega
                      rw [hbodyE]
                      exact ihw _ hw fsh fsE dfE _ _ _ e.body (Nat.le_refl _) hRE
                        hEnvBind hAfterOk hAfterF hBodyOkE
                  · rfl
          | ret a => simp only [Fir.eval_ret]
          | tcall g as =>
            cases hc with
            | tcall hargs _ =>
              rw [Fir.eval_tcall, Fir.eval_tcall]
              cases has : evalArgs ρ as with
              | none => rfl
              | some vs =>
                dsimp only [Sem.Result.ofOption, Sem.Result.bind]
                exact hCall g vs (Fir.Proof.Shape.argsSound hEnv _ _ _ hargs has)
          | trap => simp [Fir.eval_trap]

/-- **Whole-program exact operational equivalence of `GuessLower.foldWord64`**:
under a valid shape certificate (`Fir.Shape.Checked P cert`), every call on shape-valid
arguments evaluates to the exact same `Sem.Result` at the exact same clock `k` (both
backward and forward, with zero clock shift and zero scoping side conditions). -/
theorem evalCall_foldWord64 {P : Program} {cert : ShapeCert}
    (hchk : Checked P cert)
    {k : Nat} {f : FunId} {vs : List Val}
    (hvs : ValsOk cert arrEnc (cert.fn f).params vs) :
    evalCall (GuessLower.foldWord64 P cert) k f vs = evalCall P k f vs :=
  (foldWord64_aux P cert hchk k).1 f vs hvs

/-! #### `FirChainWithFold` and `FirChainExactWithFold` -/

/-- **Extended certified 6-stage Fir chain (`FirChainWithFold`)**:
chains the 4 core Fir-to-Fir passes (`FirChain`) with optional certified local constant folds:
5. `GuessLower.foldOversizedNatCmpPure` (gated by `Fir.Shape.check` and `progVarsScoped`);
6. `GuessLower.foldWord64` (gated by `Fir.Shape.check`). -/
structure FirChainWithFold (P0 P1 P2 P3 P4 P5 P6 : Program)
    (plan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId)
    (cert4 cert5 : ShapeCert) : Prop where
  base : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf
  oversized : P5 = P4 ∨
    (Fir.Shape.check P4 cert4 = true ∧ progVarsScoped P4 = true ∧
      P5 = GuessLower.foldOversizedNatCmpPure P4 cert4)
  word64 : P6 = P5 ∨
    (Fir.Shape.check P5 cert5 = true ∧ P6 = GuessLower.foldWord64 P5 cert5)

/-- Forward-complete counterpart of `FirChainWithFold`. -/
structure FirChainExactWithFold (P0 P1 P2 P3 P4 P5 P6 : Program)
    (plan : FuelErase.FuelPlan) (minFuel : Nat)
    (isDead : CtorKey → Nat → Bool) (origOf : Array FunId)
    (cert4 cert5 : ShapeCert) : Prop where
  base : FirChainExact P0 P1 P2 P3 P4 plan minFuel isDead origOf
  oversized : P5 = P4 ∨
    (Fir.Shape.check P4 cert4 = true ∧ progVarsScoped P4 = true ∧
      P5 = GuessLower.foldOversizedNatCmpPure P4 cert4)
  word64 : P6 = P5 ∨
    (Fir.Shape.check P5 cert5 = true ∧ P6 = GuessLower.foldWord64 P5 cert5)

theorem FirChainExactWithFold.toFirChainWithFold {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainExactWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5) :
    FirChainWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5 where
  base := hc.base.toFirChain
  oversized := hc.oversized
  word64 := hc.word64

theorem firChainWithFold_exports_eq {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5) :
    P6.exports = P0.exports := by
  have h5 : P5.exports = P4.exports := by
    rcases hc.oversized with h | ⟨_, _, h⟩
    · rw [h]
    · rw [h]; rfl
  have h6 : P6.exports = P5.exports := by
    rcases hc.word64 with h | ⟨_, h⟩
    · rw [h]
    · rw [h]; rfl
  rw [h6, h5, firChain_exports_eq hc.base]

theorem firChainWithFold_exports_getElem? {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    (idx : Nat) :
    P6.exports[idx]? = P0.exports[idx]? := by
  rw [firChainWithFold_exports_eq hc]

private theorem fold_stages_evalCall_eq {P4 P5 P6 : Program} {cert4 cert5 : ShapeCert}
    (hOver : P5 = P4 ∨
      (Fir.Shape.check P4 cert4 = true ∧ progVarsScoped P4 = true ∧
        P5 = GuessLower.foldOversizedNatCmpPure P4 cert4))
    (hW64 : P6 = P5 ∨
      (Fir.Shape.check P5 cert5 = true ∧ P6 = GuessLower.foldWord64 P5 cert5))
    {k : Nat} {f : FunId} {vs : List Val}
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs) :
    evalCall P6 k f vs = evalCall P4 k f vs := by
  have h65 : evalCall P6 k f vs = evalCall P5 k f vs := by
    rcases hvs5 with hEq | hOk5
    · rw [hEq]
    · rcases hW64 with hEq | ⟨hchk5, hEq⟩
      · rw [hEq]
      · rw [hEq]
        exact evalCall_foldWord64 (Fir.Proof.Shape.check_checked hchk5) hOk5
  have h54 : evalCall P5 k f vs = evalCall P4 k f vs := by
    rcases hvs4 with hEq | hOk4
    · rw [hEq]
    · rcases hOver with hEq | ⟨hchk4, hsc4, hEq⟩
      · rw [hEq]
      · rw [hEq]
        exact evalCall_foldOversizedNatCmpPure (Fir.Proof.Shape.check_checked hchk4) hsc4 hOk4
  exact h65.trans h54

/-- **Composed backward soundness through `FirChainWithFold`.** -/
theorem evalCall_firChainWithFold {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs)
    {v : Val} (heval : evalCall P6 k f vs = .ok v) :
    ∃ v0, evalCall P0 k f vs = .ok v0 ∧ DeadFieldErase.ValRel isDead v v0 := by
  rw [fold_stages_evalCall_eq hc.oversized hc.word64 hvs4 hvs5] at heval
  exact evalCall_firChain hc.base hk hplan hexp heval

/-- Exact backward soundness through `FirChainWithFold` on dead-free structured returns. -/
theorem evalCall_firChainWithFold_bwd_eq_of_deadFree {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs)
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs)
    {v : Val} (heval : evalCall P6 k f vs = .ok v) :
    evalCall P0 k f vs = .ok v := by
  rw [fold_stages_evalCall_eq hc.oversized hc.word64 hvs4 hvs5] at heval
  exact evalCall_firChain_bwd_eq_of_deadFree hc.base hdf hk hplan hexp hnd heval

/-- **Composed forward simulation through `FirChainExactWithFold`.** -/
theorem evalCall_firChainWithFold_fwd {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainExactWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs)
    {v : Val} (heval : evalCall P0 k f vs = .ok v) :
    ∃ v', evalCall P6 k f vs = .ok v' ∧ DeadFieldErase.ValRel isDead v' v := by
  obtain ⟨v', hv', hrel⟩ := evalCall_firChain_fwd hc.base hk hplan hexp heval
  rw [← fold_stages_evalCall_eq hc.oversized hc.word64 hvs4 hvs5] at hv'
  exact ⟨v', hv', hrel⟩

/-- Exact forward simulation through `FirChainExactWithFold` on dead-free structured returns. -/
theorem evalCall_firChainWithFold_fwd_eq_of_deadFree {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainExactWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs)
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs)
    {v : Val} (heval : evalCall P0 k f vs = .ok v) :
    evalCall P6 k f vs = .ok v := by
  have h4 := evalCall_firChain_fwd_eq_of_deadFree hc.base hdf hk hplan hexp hnd heval
  rwa [← fold_stages_evalCall_eq hc.oversized hc.word64 hvs4 hvs5] at h4

/-- Exact bidirectional operational equivalence through `FirChainExactWithFold` on dead-free
structured returns. -/
theorem evalCall_firChainWithFold_ok_iff_of_deadFree {P0 P1 P2 P3 P4 P5 P6 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId} {cert4 cert5 : ShapeCert}
    (hc : FirChainExactWithFold P0 P1 P2 P3 P4 P5 P6 plan minFuel isDead origOf cert4 cert5)
    (hdf : P2 = P1 ∨ DeadFieldErase.exportsDeadFree P1 isDead = true)
    {k : Nat} (hk : k ≤ minFuel) {f : FunId} (hplan : plan.get? f = none)
    (hexp : f ∈ P0.exports) {vs : List Val}
    (hnd : DeadFieldErase.NoDeadFieldsList isDead vs)
    (hvs4 : P5 = P4 ∨ ValsOk cert4 arrEnc (cert4.fn f).params vs)
    (hvs5 : P6 = P5 ∨ ValsOk cert5 arrEnc (cert5.fn f).params vs) {v : Val} :
    evalCall P6 k f vs = .ok v ↔ evalCall P0 k f vs = .ok v :=
  ⟨evalCall_firChainWithFold_bwd_eq_of_deadFree hc.toFirChainWithFold hdf hk hplan hexp hnd hvs4 hvs5,
   evalCall_firChainWithFold_fwd_eq_of_deadFree hc hdf hk hplan hexp hnd hvs4 hvs5⟩

end FoldStages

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

/-- **Streamlined clock-discharged typed entrypoint backward soundness (`S3-8`):**
takes only `hexp0 : P0.exports[i]? = some f` and discharges both `P4.exports[i]? = some f`
and `f ∈ P0.exports` automatically via `firChain_exports_getElem?`. -/
theorem typed_entry_backward_sound_firChain_bounded_of_exp0 {P0 P1 P2 P3 P4 : Program}
    {plan : FuelErase.FuelPlan} {minFuel : Nat} {isDead : CtorKey → Nat → Bool}
    {origOf : Array FunId}
    (hc : FirChain P0 P1 P2 P3 P4 plan minFuel isDead origOf)
    {cert : ShapeCert} {sched : CircuitSchedule} {lp : LoweredProgram} {world : World F}
    (fc : FieldCompatible64 F) (lw : TypedLoweredWorld P4 cert sched lp world)
    (hnc : natCoreProgram P4 cert = true)
    {i : Nat} {f : FunId} (hexp0 : P0.exports[i]? = some f)
    (hplan : plan.get? f = none)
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
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_entry_backward_sound_firChain_bounded hc fc lw hnc
    ((firChain_exports_getElem? hc i).trans hexp0) hplan (List.mem_of_getElem? hexp0)
    hbud evN hfuel

/-- **Streamlined certified circuit soundness through `FirChain` (`S3-8`):**
takes only `hexp0 : P0.exports[i]? = some f` (no redundant `hexp4`/`f ∈ P0.exports`). -/
theorem typed_circuit_sound_firChain_certified_bounded_of_exp0 {P0 P1 P2 P3 P4 : Program}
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
    (hexp0 : P0.exports[i]? = some f)
    (hplan : fuelPlan.get? f = none)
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
      evalCall P0 minFuel f (ns.map fun n => .lit (.nat n)) = .ok v0 :=
  typed_circuit_sound_firChain_certified_bounded hc fc prepared lw hnc compiled physical certified
    groupPlan activated selected hname ((firChain_exports_getElem? hc i).trans hexp0) hplan
    (List.mem_of_getElem? hexp0) valid signed rooted outside hrows characteristic checked
    arguments decoded hbud hfuel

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

/--
info: 'IxCC.AiurBackend.FirPassCompose.firChain_exports_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms firChain_exports_eq

/--
info: 'IxCC.AiurBackend.FirPassCompose.firChain_exports_getElem?' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms firChain_exports_getElem?

/--
info: 'IxCC.AiurBackend.FirPassCompose.FirChainExact.toFirChain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms FirChainExact.toFirChain

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_fwd

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_fwd_lit

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd_nullary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_fwd_nullary

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd_eq_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_fwd_eq_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_bwd_eq_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_bwd_eq_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_ok_iff_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_ok_iff_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_fwd_unbounded' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_fwd_unbounded

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_foldOversizedNatCmpPure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_foldOversizedNatCmpPure

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_foldWord64' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_foldWord64

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChainWithFold' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChainWithFold

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChainWithFold_fwd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChainWithFold_fwd

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChainWithFold_ok_iff_of_deadFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChainWithFold_ok_iff_of_deadFree

/--
info: 'IxCC.AiurBackend.FirPassCompose.typed_circuit_sound_firChain_certified_bounded_of_exp0' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms typed_circuit_sound_firChain_certified_bounded_of_exp0

/--
info: 'IxCC.AiurBackend.FirPassCompose.evalCall_firChain_deadJp_lit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms evalCall_firChain_deadJp_lit

end IxCC.AiurBackend.FirPassCompose
