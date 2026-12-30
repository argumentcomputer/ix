import Aiur.Circuit.ExpressionCorrectness.CasesCore
import Aiur.Circuit.ExpressionCorrectness.CasesMemoryOps
import Aiur.Circuit.ExpressionCorrectness.CasesMatch

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

theorem lowerExpr_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (callSound : CallsSound program.enums calls sourceCalls)
    {function : String} {locals : Locals F} {enable : ArithExpr F} {expr : Expr F} {output : Symbolic F}
    {before after : BuildState F}
    (compiled : lowerExpr program function locals enable expr before = .ok (output, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment expr
        (output.map (ArithExpr.denote assignment))) := by
  match expr with
  | .literal _ => exact lowerExpr_literal_sound compiled valid
  | .var _ => exact lowerExpr_var_sound compiled valid
  | .tuple items =>
      exact lowerExpr_tuple_sound checked tags (fun item h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .construct _ _ args =>
      exact lowerExpr_construct_sound checked tags (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .project operand _ =>
      exact lowerExpr_project_sound checked (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .letValue _ operand body =>
      exact lowerExpr_letValue_sound checked tags (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v) (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .store operand =>
      exact lowerExpr_store_sound checked (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .load operand =>
      exact lowerExpr_load_sound checked (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .hint _ key _ =>
      exact lowerExpr_hint_sound checked (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .neg operand =>
      exact lowerExpr_neg_sound (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .assertEq _ left right =>
      exact lowerExpr_assertEq_sound checked tags (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v) (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .ptrEq left right =>
      exact lowerExpr_ptrEq_sound (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v) (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .binary _ left right =>
      exact lowerExpr_binary_sound (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v) (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .call _ args =>
      exact lowerExpr_call_sound checked callSound (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        compiled valid
  | .matchValue scrutinee arms =>
      exact lowerExpr_matchValue_sound checked tags (by
        intro _ _ _ _ _ _ c v
        exact lowerExpr_sound checked tags callSound c v)
        (fun arm h => by
          rcases arm with ⟨p, b⟩
          have hmem : sizeOf b < sizeOf arms := by
            have := List.sizeOf_lt_of_mem h
            simp only [Prod.mk.sizeOf_spec] at this
            omega
          intro _ _ _ _ _ _ c v
          exact lowerExpr_sound checked tags callSound c v)
        compiled valid
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem lowerArgs_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (callSound : CallsSound program.enums calls sourceCalls)
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment → ∃ values,
        DecodesValues program.enums (outputs.map (WireValue.map (ArithExpr.denote assignment))) values ∧
        ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) :=
  lowerArgs_sound_of (fun _ _ => by
      intro _ _ _ _ _ _ c v
      exact lowerExpr_sound checked tags callSound c v)
    compiled valid

/-- A selected branch is exactly the first matching source arm, with decoded bindings. -/
theorem lowerArms_sound [Field F] [DecidableEq F]
    {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    (callSound : CallsSound program.enums calls sourceCalls)
    {function : String} {locals : Locals F} {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment → ∀ input,
      (scrutinee.map (ArithExpr.denote assignment)).decode program.enums = some input →
      ∀ selector ∈ selectors, selector.denote assignment ≠ 0 →
        remaining.denote assignment ≠ 0 ∧ ∃ bindings body,
          selectArm input arms = some (bindings, body) ∧
          ExpressionMeaning program.enums rom sourceCalls (bindings ++ environment) body
            (result.map (ArithExpr.denote assignment)) :=
  lowerArms_sound_of checked tags (fun _ _ => by
      intro _ _ _ _ _ _ c v
      exact lowerExpr_sound checked tags callSound c v)
    compiled valid

end Aiur.Circuit.Compiler
