import IxCCAiur.BigNatProofCore
import IxCCAiur.TypedBackward

set_option autoImplicit false

namespace IxCC.AiurBackend.BigNatProof

open Aiur Aiur.Generic Aiur.Generic.SourceSemantics Aiur.Library
open IxCC.AiurBackend.Lower (natLimit)
open IxCC.AiurBackend.BigNatLower

section Soundness

variable {F : Type} [Field F] [DecidableEq F]

/-! ### Whole-Program Fast-Path Soundness of `lowerProgramWithBigNat`

`lowerProgramWithBigNat` first infers a `BigNatPlan`; when the inferred plan is empty it
returns exactly `TypedLower.lowerProgram P cert sched` paired with `BigNatPlan.empty`.
The lemmas below make that fast path explicit and lift `TypedBackward.typed_entry_backward_sound`
to whole programs lowered by `lowerProgramWithBigNat` whose recorded plan is empty.

Scope: only the fast path (`plan.isEmpty = true`) is covered. The slow path (a non-empty
plan, i.e. `KernelPrim::Limbs` slots in `tFunBigE`/`tCodeBigE`/`tRhsBigE`) has no whole-program
backward theorem yet; the per-construct lemmas above cover its building blocks only. -/

variable {fieldLower : Bool} {profileRows : Std.HashMap String Nat}

/-- **Whole-program fast-path backward soundness of `lowerProgramWithBigNat`**: for every
program with an empty inferred `BigNatPlan`, satisfying `TypedBackward.natCoreProgram`, and
lowered into a world accepted by `TypedWorld.checkTypedWorld`, every `EvalFn` derivation of the
exported entry `Prog::main<i>` yields a terminating `Fir.run` whose result is `TVR`-related to
the circuit output (the conclusion of `TypedBackward.typed_entry_backward_sound`). -/
theorem lowerProgramWithBigNat_entry_backward_of_inferredEmpty
    (fc : TypedGadgets.FieldCompatible64 F)
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hEmpty : (inferBigNatPlanFast P cert sched
      (buildFastRepEnv P cert (TypedRep.scanFeatures P)) fieldLower).isEmpty = true)
    (hnc : TypedBackward.natCoreProgram P cert = true)
    (s : Aiur.Generic.Source F) (hchk : TypedWorld.checkTypedWorld s lp = true)
    {i : Nat} {f : IxCC.Fir.FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : IxCC.Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      IxCC.Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) ∧
      TypedBackward.TVR P cert (TypedRep.scanFeatures P) h'
        (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) v r :=
  TypedBackward.typed_entry_backward_sound fc
    (TypedBackward.typedLoweredWorld_of_check_all fc
      (lowerProgramWithBigNat_lowered_of_inferredEmpty hBig hEmpty) s hchk)
    hnc hexp ev

/-- `lowerProgramWithBigNat_entry_backward_of_inferredEmpty` stated over the *returned*
(recorded) plan: applies directly to `Driver.TypedLoweredResult.bigNatPlan`. -/
theorem lowerProgramWithBigNat_entry_backward_of_planEmpty
    (fc : TypedGadgets.FieldCompatible64 F)
    {P : IxCC.Fir.Program} {cert : IxCC.Fir.Shape.ShapeCert} {sched : Schedule.CircuitSchedule}
    {lp : TypedLower.LoweredProgram} {plan : BigNatPlan}
    (hBig : lowerProgramWithBigNat P cert sched fieldLower profileRows = .ok (lp, plan))
    (hPlan : plan.isEmpty = true)
    (hnc : TypedBackward.natCoreProgram P cert = true)
    (s : Aiur.Generic.Source F) (hchk : TypedWorld.checkTypedWorld s lp = true)
    {i : Nat} {f : IxCC.Fir.FunId} (hexp : P.exports[i]? = some f)
    {args : List (SourceValue F)} {h' : Heap F} {r : SourceValue F}
    (ev : EvalFn s.world (Lower.qualified (Lower.entryName i)) args [] r h') :
    ∃ (ns : List Nat) (k : Nat) (v : IxCC.Fir.Val),
      (∀ n ∈ ns, n < natLimit) ∧
      args = ns.map (fun n => .field (n : F)) ∧
      IxCC.Fir.run P k f (ns.map fun n => .lit (.nat n)) = .ok v ∧
      lp.exportReps[i]? = some (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) ∧
      TypedBackward.TVR P cert (TypedRep.scanFeatures P) h'
        (TypedRep.repOf P cert (TypedRep.scanFeatures P) (cert.fn f).ret) v r :=
  TypedBackward.typed_entry_backward_sound fc
    (TypedBackward.typedLoweredWorld_of_check_all fc
      (lowerProgramWithBigNat_lowered_of_planEmpty hBig hPlan) s hchk)
    hnc hexp ev

end Soundness

/-! ## Axiom Fences -/

/-- info: 'IxCC.AiurBackend.BigNatProof.evalExprN_bigNatLit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms evalExprN_bigNatLit_sound

/-- info: 'IxCC.AiurBackend.BigNatProof.contracts_of_checkKernelPrimLinkedWorld' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms contracts_of_checkKernelPrimLinkedWorld

/-- info: 'IxCC.AiurBackend.BigNatProof.bigNatLower_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigNatLower_sound_of_check

/-- info: 'IxCC.AiurBackend.BigNatProof.bigNatLower_ptrData_sound_of_check' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms bigNatLower_ptrData_sound_of_check

/-- info: 'IxCC.AiurBackend.BigNatProof.RepLimbsC_heapValueEq_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RepLimbsC_heapValueEq_inj

/-- info: 'IxCC.AiurBackend.BigNatProof.eval_bigPtrEq_wrapper_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms eval_bigPtrEq_wrapper_sound

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_of_inferredEmpty

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_inferredEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_entry_backward_of_inferredEmpty

/-- info: 'IxCC.AiurBackend.BigNatProof.lowerProgramWithBigNat_entry_backward_of_planEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lowerProgramWithBigNat_entry_backward_of_planEmpty

end IxCC.AiurBackend.BigNatProof
