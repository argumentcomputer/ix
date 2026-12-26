import IxCCAiur.FuelErase
import IxCCAiur.DeadFieldErase
import IxCCAiur.DeadJpEraseProof
import IxCCAiur.PolyFunSpecialize
import IxCCAiur.SplitFastpath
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

end IxCC.AiurBackend.FirPassCompose
