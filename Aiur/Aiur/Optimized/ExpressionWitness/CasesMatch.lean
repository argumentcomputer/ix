import Aiur.Optimized.ExpressionWitness.Args
import Aiur.Optimized.ParameterWitness
import Aiur.Optimized.PatternIrrefutable
import Aiur.Optimized.ArmWitness
import Aiur.Optimized.ExpressionCorrectness.Context

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
open Circuit.Compiler (Bounded LocalsBounded localsEnvironment)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

theorem lower_matchValue_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls)
    {function : String} {locals : Locals F} {scope : ScopeId}
    {scrutinee : Expr F} {arms : List (Pattern F × Expr F)}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (hScrutinee : ExprComplete program sourceCalls calls function scrutinee)
    (hArms : ∀ arm ∈ arms, ExprComplete program sourceCalls calls function arm.2)
    (compiled : lower program function locals scope (.matchValue scrutinee arms) target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment (.matchValue scrutinee arms) value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have allStructure := (lower_scoped compiled scopeLayout scopeValid).1
  rw [lower.eq_def] at compiled
  obtain ⟨wire, middle, valueRun, finishRun⟩ := bind_ok.mp compiled
  refine lower_finish_complete checked scopeLayout scopeValid targetBound targetDecode allStructure ?_ finishRun
  have allEval := evaluated
  cases evaluated with
  | matchValue inputEval selected branchEval =>
      obtain ⟨⟨⟩, checkState, checkRun, typeBind⟩ := bind_ok.mp valueRun
      obtain ⟨_, stateEq⟩ := lift_eq_ok checkRun
      subst checkState
      obtain ⟨type, typeState, typeRun, inputBind⟩ := bind_ok.mp typeBind
      obtain ⟨inferred, stateEq⟩ := lift_eq_ok typeRun
      subst typeState
      have typeChecked : inferType program function (environmentTypes environment)
          (.matchValue scrutinee arms) = .ok type := by
        rw [Circuit.Compiler.decoded_environment_types decoded]
        cases h : inferType program function (locals.map fun (name, value) => (name, value.type))
          (.matchValue scrutinee arms) <;> simp_all [Except.mapError]
      have resultType := allEval.wellTyped typed (WireROM.decode_wellFormed program.enums rom)
        decoded.wellFormed function type typeChecked
      obtain ⟨input, s₁, inputRun, destBind⟩ := bind_ok.mp inputBind
      obtain ⟨result, s₂, destRun, choiceBind⟩ := bind_ok.mp destBind
      obtain ⟨branches, s₄, choiceRun, armsBind⟩ := bind_ok.mp choiceBind
      obtain ⟨⟨⟩, s₅, armsRun, finished⟩ := bind_ok.mp armsBind
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨a, inputExt, inputBound, inputDecode⟩ := hScrutinee inputRun
        stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
        (by simp [TargetDecodes]) inputEval
      obtain ⟨inputStructure, inputScoped⟩ := lower_scoped inputRun scopeLayout scopeValid
      obtain ⟨b, destExt, resultBound, resultDecode⟩ := destination_decoded_complete checked tags destRun
        inputExt.layout inputExt.validAssignment value resultType.1 resultType.2
        (targetBound.mono inputExt.increase) (Extension.targetDecode inputExt targetBound targetDecode)
      have resultDecodeB : ((result.map Polynomial.var).map (Circuit.ArithExpr.denote b)).decode program.enums =
          some value := by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using resultDecode
      have destScoped := destination_scoped destRun inputScoped
      have beforeChoice := inputStructure.trans (destination_extends destRun)
      have untilChoice := inputExt.trans destExt
      have inputDecodeC := destExt.decoded_value inputBound inputDecode
      have indexBound := lowerArms_index_lt checked tags armsRun inputDecodeC selected
      let chosen : Fin (retainArms program.enums arms).length := ⟨_, by
        rw [← choice_length choiceRun]
        exact indexBound⟩
      obtain ⟨d, choiceExt, choices⟩ := choice_complete choiceRun destExt.layout destScoped
        destExt.validAssignment (some chosen) (by
          simpa using (Extension.activation untilChoice beforeChoice scopeLayout scopeValid).trans active)
      have untilArms := untilChoice.trans choiceExt
      obtain ⟨e, armsExt⟩ := lowerArms_complete checked tags hArms armsRun choiceExt.layout
        (choice_scoped choiceRun destScoped) choiceExt.validAssignment (choice_child_bound choiceRun)
        (localsBound.mono untilArms.increase)
        (inputBound.mono (destExt.trans choiceExt).increase)
        (resultBound.mono choiceExt.increase) (by simp)
        (untilArms.environment localsBound decoded)
        ((destExt.trans choiceExt).decoded_value inputBound inputDecode)
        (by simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using
          choiceExt.decoded_value resultBound resultDecodeB)
        selected branchEval (by
          intro i
          simpa only [choiceSelected, Option.map_some, Option.some.injEq, chosen, eq_comm] using choices i)
        (by simp)
      exact ⟨e, untilArms.trans armsExt, resultBound.mono (choiceExt.trans armsExt).increase,
        (choiceExt.trans armsExt).decoded_value resultBound resultDecodeB⟩

end Aiur.Optimized.Compiler
