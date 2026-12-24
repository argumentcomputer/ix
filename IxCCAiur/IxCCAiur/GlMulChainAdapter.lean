import IxCCAiur.BigNatBindingContracts
import IxCCAiur.GoldilocksLimbMulSourceProof

/-! # Relative clock bound for retained Goldilocks multiplication

The nonempty lowering receipt identifies the FIR function and the exact lowered body. Checking
the prepared kernel and function yields the chip contract when both arguments and the result
have limb representations. The source body consumes one FIR call tick.
-/

set_option autoImplicit false

namespace IxCC.AiurBackend.SelectedMulContract

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics
open Fir (Program FunId)
open Fir.Shape (ShapeCert)
open Lower (qualified funName)
open BigNatWholeProof BigNatChainBridge KernelPrimSpec GoldilocksLimbMul
open BigNatLower (BigNatPlan)

variable {F : Type} [Field F] [DecidableEq F]

def mulSpec (vs : List Fir.Val) (v : Fir.Val) : Prop :=
  ∃ a b : Nat, vs = [.lit (.nat a), .lit (.nat b)] ∧ v = .lit (.nat (StarkWire.glMul a b))

/-- The existing chain's explicit chip premise for two limb operands and a limb result. -/
theorem mulBigChip {P : Program} {cert : ShapeCert} {plan : BigNatPlan}
    {world : World F} {g : FunId} {chip : String}
    (args : ∀ fd, P.fun? g = some fd →
      paramBigReps cert plan (bigFast P cert) g fd = [.bigNat, .bigNat])
    (ret : retBigRep cert plan (bigFast P cert) g = .bigNat)
    (exec : ∀ {a b : Nat} {pa pb out : SourceValue F} {h h' : Heap F},
      RepLimbs h a pa → RepLimbs h b pb → EvalFn world chip [pa,pb] h out h' →
      RepLimbsC h' (StarkWire.glMul a b) out) :
    BigChipSpec P cert plan world g chip mulSpec := by
  constructor
  intro fd fdAt vs ws h out h' inputs _ call
  rw [args fd fdAt] at inputs
  cases inputs with
  | cons left tail =>
    cases tail with
    | cons right endArgs =>
      cases endArgs
      obtain ⟨a, rfl, ha⟩ := BTVR_bigNat_inv left
      obtain ⟨b, rfl, hb⟩ := BTVR_bigNat_inv right
      refine ⟨_, ⟨a, b, rfl, rfl⟩, ?_⟩
      rw [ret]
      exact BTVR.bigNat (exec ha hb call).toRepLimbs

/-- At the retained function no redirect is needed. Its straight-line source call
consumes one FIR tick, satisfying the relative bound at every Aiur depth. -/
theorem retainedRelative {P : Program} {cert : ShapeCert} {sched : Schedule.CircuitSchedule}
    {g : FunId} {s : Source F} (fc : Gadgets.FieldCompatible F)
    (r : RetainedMul P cert sched g) (kernel : checkKernelPrimWorld s = true)
    (checked : World.checkFunction s r.lowered = true)
    (args : paramBigReps cert r.plan (bigFast P cert) g r.source = [.bigNat,.bigNat])
    (ret : retBigRep cert r.plan (bigFast P cert) g = .bigNat) :
    BigBoundSoundRelative P cert r.plan s.world g (qualified (funName g)) 0 0 := by
  have gname := List.find?_some r.loweredAt
  have name : r.lowered.name = funName g := beq_iff_eq.mp gname
  have chip : BigChipSpec P cert r.plan s.world g (qualified (funName g)) mulSpec :=
    mulBigChip (fun fd found => by rw [r.sourceAt] at found; cases found; exact args) ret
      (fun ha hb call => (BigNatGlMul.checkedFunction fc kernel checked (BigNatGlMul.layout_checked r.loweredChecked)
        ha hb (by simpa [name] using call)).canonical)
  apply BigBoundSoundRelative.ofChipAndBody chip.toBigChipSpecN
  · intro depth vs v spec
    obtain ⟨a, b, rfl, rfl⟩ := spec
    exact ⟨1, by omega, matchesMul_sound r.sourceAt r.sourceChecked a b 0⟩
  · intro _ _ _ _ _ ev
    exact ev

/-- info: 'IxCC.AiurBackend.SelectedMulContract.retainedRelative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedRelative

end IxCC.AiurBackend.SelectedMulContract
