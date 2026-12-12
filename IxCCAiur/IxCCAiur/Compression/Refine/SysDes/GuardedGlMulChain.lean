import IxCCAiur.Compression.Refine.SysDes.GuardedGoldilocksMul
import IxCCAiur.GlMulChainAdapter

/-! # Relative FIR clock bound for guarded Goldilocks multiplication -/

set_option autoImplicit false

namespace IxCC.AiurBackend.SelectedMulContract

open Aiur Aiur.Generic
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open BigNatWholeProof BigNatChainBridge GoldilocksLimbMul
open BigNatLower (BigNatPlan)
open CompressionIntrinsicsProof (GLF)
open Lower (qualified funName)

/-- The prepared functions and static tables must realize the guard, native conversion
and saved arbitrary-precision body on the limb slots chosen by the compiler. -/
def checkGuardedMul {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} (s : Source GLF) (r : RetainedMul P cert sched g) (fuel : Nat) : Bool :=
  decide (paramBigReps cert r.plan (bigFast P cert) g r.source = [.bigNat, .bigNat]) &&
  decide (retBigRep cert r.plan (bigFast P cert) g = .bigNat) &&
  NativeGlBytesProof.checkAgreement s fuel && KernelPrimSpec.checkKernelPrimWorld s &&
  World.checkFunction s decodeFn && World.checkFunction s (GuardedGlMul.fallbackFn r.lowered g) &&
  World.checkFunction s (GuardedGlMul.wrapperFn r.lowered g)

/-- The bound is for the wrapper itself. Both guard outcomes retain its execution
depth and final heap in the identity redirect. The source product takes one FIR tick. -/
theorem guardedRelative {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {s : Source GLF} (r : RetainedMul P cert sched g) {fuel : Nat}
    (checked : checkGuardedMul s r fuel = true) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 := by
  simp only [checkGuardedMul, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at checked
  obtain ⟨args, ret, bytes, kernel, decoder, copied, wrapper⟩ := checked
  have chip : BigChipSpec P cert r.plan s.world g (qualified (funName g)) mulSpec :=
    mulBigChip (fun fd found => by rw [r.sourceAt] at found; cases found; exact args) ret
      (fun ha hb call => (GuardedGlMul.guarded_mul_of_checks r bytes kernel decoder copied wrapper
        ha hb call).2.2)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro depth vs v spec
    obtain ⟨a, b, rfl, rfl⟩ := spec
    exact ⟨1, by omega, matchesMul_sound r.sourceAt r.sourceChecked a b 0⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- Recompute the nonempty lowering and validate the guarded binding against its prepared world. -/
def guardedMulPlan? (s : Source GLF) (P : Program) (cert : ShapeCert)
    (sched : Schedule.CircuitSchedule) (g : FunId) (fuel : Nat) : Option BigNatPlan := do
  let r ← selectRetainedMul? P cert sched g
  if checkGuardedMul s r fuel then some r.plan else none

theorem guardedRelative_of_plan {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {s : Source GLF} {fuel : Nat} {plan : BigNatPlan}
    (checked : guardedMulPlan? s P cert sched g fuel = some plan) :
    (∃ lp, BigNatLower.lowerProgramWithBigNat P cert sched true = .ok (lp, plan)) ∧
    plan.isEmpty = false ∧
    BigBoundSoundRelative P cert plan s.world g (qualified (funName g)) 0 0 := by
  cases hr : selectRetainedMul? P cert sched g with
  | none => simp [guardedMulPlan?, hr] at checked
  | some r =>
    cases hc : checkGuardedMul s r fuel with
    | false => simp [guardedMulPlan?, hr, hc] at checked
    | true =>
      have he : r.plan = plan := by simpa [guardedMulPlan?, hr, hc] using checked
      subst plan
      exact ⟨⟨r.program, r.compiled⟩, r.nonempty, guardedRelative r hc⟩

/-- info: 'IxCC.AiurBackend.SelectedMulContract.guardedRelative_of_plan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms guardedRelative_of_plan

end IxCC.AiurBackend.SelectedMulContract
