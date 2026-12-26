import Aiur.Optimized.ExpressionWitness.CasesCore
import Aiur.Optimized.ExpressionWitness.CasesMemory
import Aiur.Optimized.ExpressionWitness.CasesOps
import Aiur.Optimized.ExpressionWitness.CasesMatch
import Aiur.Optimized.ExpressionCorrectness

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
open Circuit.Compiler (Bounded LocalsBounded CallsComplete localsEnvironment)

/-- Source evaluation supplies witnesses for the actual scoped compiler,
including a caller-supplied destination for branch results. -/
theorem lower_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {scope : ScopeId} {expr : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope expr target before = .ok (output, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (targetDecode : TargetDecodes program.enums target initial value)
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment expr value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  match expr with
  | .literal _ =>
      exact lower_literal_complete checked compiled stateLayout scopeLayout valid scopeValid
        targetBound targetDecode evaluated
  | .var _ =>
      exact lower_var_complete checked compiled stateLayout scopeLayout valid scopeValid
        localsBound targetBound decoded targetDecode evaluated
  | .tuple items =>
      exact lower_tuple_complete checked tags (fun item h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .construct _ _ args =>
      exact lower_construct_complete checked tags (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .project operand _ =>
      exact lower_project_complete checked (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .letValue _ operand body =>
      exact lower_letValue_complete checked tags (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev) (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .store operand =>
      exact lower_store_complete checked tags (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .load operand =>
      exact lower_load_complete checked tags (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .hint _ key _ =>
      exact lower_hint_complete checked tags (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .neg operand =>
      exact lower_neg_complete checked (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .assertEq _ left right =>
      exact lower_assertEq_complete checked tags (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev) (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .ptrEq left right =>
      exact lower_ptrEq_complete checked (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev) (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .binary _ left right =>
      exact lower_binary_complete checked (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev) (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .call _ args =>
      exact lower_call_complete checked tags typed callComplete (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
  | .matchValue scrutinee arms =>
      exact lower_matchValue_complete checked tags typed (by
        intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
        exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        (fun arm h => by
          rcases arm with ⟨p, b⟩
          have hmem : sizeOf b < sizeOf arms := by
            have := List.sizeOf_lt_of_mem h
            simp only [Prod.mk.sizeOf_spec] at this
            omega
          intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
          exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
        compiled stateLayout scopeLayout valid scopeValid localsBound targetBound active decoded
        targetDecode evaluated
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem lowerArgs_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {scope : ScopeId} {args : List (Expr F)}
    {outputs : List (Symbolic F)} {before after : State F}
    (compiled : lowerArgs program function locals scope args before = .ok (outputs, after))
    {rom : WireROM F} {initial : Witness → F}
    (stateLayout : before.toReference.WellFormed) (scopeLayout : before.Scoped)
    (valid : before.Valid rom calls initial) (scopeValid : scope < before.scopes.size)
    (localsBound : LocalsBounded before.roles.size locals)
    (active : (before.activation scope).denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {values : List (Value F)}
    (evaluated : ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ output ∈ outputs, Bounded after.roles.size output) ∧
      DecodesValues program.enums (outputs.map (WireValue.map (Circuit.ArithExpr.denote assignment))) values :=
  lowerArgs_complete_of (fun _ _ => by
      intro _ _ _ _ _ _ c _ _ sl sc v sv lb tb ac _ dc _ td ev
      exact lower_complete checked tags typed callComplete c sl sc v sv lb tb ac dc td ev)
    compiled stateLayout scopeLayout valid scopeValid localsBound active decoded evaluated

end Aiur.Optimized.Compiler
