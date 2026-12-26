import Aiur.Circuit.ExpressionWitness.CasesCore
import Aiur.Circuit.ExpressionWitness.CasesMemory
import Aiur.Circuit.ExpressionWitness.CasesOps
import Aiur.Circuit.ExpressionWitness.CasesMatch

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

/-- Finite source evaluation supplies canonical witnesses for every active expression. -/
theorem lowerExpr_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {enable : ArithExpr F} {expr : Expr F} {output : Symbolic F}
    {before after : BuildState F}
    (compiled : lowerExpr program function locals enable expr before = .ok (output, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {value : Value F} (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment expr value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value := by
  match expr with
  | .literal _ => exact lowerExpr_literal_complete compiled layout valid evaluated
  | .var _ => exact lowerExpr_var_complete compiled layout valid localsBound decoded evaluated
  | .tuple items =>
      exact lowerExpr_tuple_complete checked tags (fun item h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .construct _ _ args =>
      exact lowerExpr_construct_complete checked tags (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .project operand _ =>
      exact lowerExpr_project_complete checked (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .letValue _ operand body =>
      exact lowerExpr_letValue_complete checked tags (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev) (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .store operand =>
      exact lowerExpr_store_complete checked tags (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .load operand =>
      exact lowerExpr_load_complete checked tags (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .hint _ key _ =>
      exact lowerExpr_hint_complete checked tags (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .neg operand =>
      exact lowerExpr_neg_complete (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .assertEq _ left right =>
      exact lowerExpr_assertEq_complete checked tags (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev) (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .ptrEq left right =>
      exact lowerExpr_ptrEq_complete (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev) (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .binary _ left right =>
      exact lowerExpr_binary_complete (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev) (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .call _ args =>
      exact lowerExpr_call_complete checked tags typed callComplete (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
  | .matchValue scrutinee arms =>
      exact lowerExpr_matchValue_complete checked tags typed (by
        intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
        exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        (fun arm h => by
          rcases arm with ⟨p, b⟩
          have hmem : sizeOf b < sizeOf arms := by
            have := List.sizeOf_lt_of_mem h
            simp only [Prod.mk.sizeOf_spec] at this
            omega
          intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
          exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
        compiled layout valid localsBound enableBound active decoded evaluated
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem lowerArgs_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {values : List (Value F)} (evaluated : ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ wire ∈ outputs, Bounded after.nextVar wire) ∧
      DecodesValues program.enums (outputs.map (WireValue.map (ArithExpr.denote assignment))) values :=
  lowerArgs_complete_of (fun _ _ => by
      intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
      exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
    compiled layout valid localsBound enableBound active decoded evaluated

theorem lowerArms_complete [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (typed : CallsTyped program sourceCalls) (callComplete : CallsComplete program.enums sourceCalls calls)
    {function : String} {locals : Locals F} {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (inputBound : Bounded before.nextVar scrutinee) (resultBound : Bounded before.nextVar result)
    (remainingBound : remaining.inBounds before.nextVar = true) (active : remaining.denote initial = 1)
    {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {input value : Value F}
    (inputDecode : (scrutinee.map (ArithExpr.denote initial)).decode program.enums = some input)
    (resultDecode : (result.map (ArithExpr.denote initial)).decode program.enums = some value)
    {matched : Environment F} {body : Expr F} (selected : selectArm input arms = some (matched, body))
    (evaluated : ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls (matched ++ environment) body value) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ selector ∈ selectors, selector.inBounds after.nextVar = true) ∧
      Scalar.Circuit.SelectorsValid (1 : F) (selectors.map (ArithExpr.denote assignment)) :=
  lowerArms_complete_of checked tags (fun _ _ => by
      intro _ _ _ _ _ _ _ _ c l v lb eb ac dc ev
      exact lowerExpr_complete checked tags typed callComplete c l v lb eb ac dc ev)
    compiled layout valid localsBound inputBound resultBound remainingBound active decoded inputDecode resultDecode selected evaluated

end Aiur.Circuit.Compiler
