import Aiur.Circuit.InactiveWitness.CasesCore
import Aiur.Circuit.InactiveWitness.CasesMemoryOps
import Aiur.Circuit.InactiveWitness.CasesMatch

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

/-- Disabled expressions still admit all unconditional pattern-test witnesses. -/
theorem lowerExpr_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {enable : ArithExpr F} {expr : Expr F} {output : Symbolic F} {before after : BuildState F}
    (compiled : lowerExpr program function locals enable expr before = .ok (output, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output := by
  match expr with
  | .literal _ => exact lowerExpr_literal_inactive compiled layout valid
  | .var _ => exact lowerExpr_var_inactive compiled layout valid localsBound
  | .tuple items =>
      exact lowerExpr_tuple_inactive (fun item h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .construct _ _ args =>
      exact lowerExpr_construct_inactive (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .project value _ =>
      exact lowerExpr_project_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .letValue _ value body =>
      exact lowerExpr_letValue_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia) (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .store operand =>
      exact lowerExpr_store_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .load operand =>
      exact lowerExpr_load_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .hint _ key _ =>
      exact lowerExpr_hint_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .neg value =>
      exact lowerExpr_neg_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .assertEq _ left right =>
      exact lowerExpr_assertEq_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia) (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .ptrEq left right =>
      exact lowerExpr_ptrEq_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia) (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .binary _ left right =>
      exact lowerExpr_binary_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia) (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .call _ args =>
      exact lowerExpr_call_inactive (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
  | .matchValue scrutinee arms =>
      exact lowerExpr_matchValue_inactive (by
        intro _ _ _ _ _ _ _ c l v lb eb ia
        exact lowerExpr_inactive c l v lb eb ia)
        (fun arm h => by
          rcases arm with ⟨p, b⟩
          have hmem : sizeOf b < sizeOf arms := by
            have := List.sizeOf_lt_of_mem h
            simp only [Prod.mk.sizeOf_spec] at this
            omega
          intro _ _ _ _ _ _ _ c l v lb eb ia
          exact lowerExpr_inactive c l v lb eb ia)
        compiled layout valid localsBound enableBound inactive
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem lowerArgs_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (enableBound : enable.inBounds before.nextVar = true) (inactive : enable.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      ∀ value ∈ outputs, Bounded after.nextVar value :=
  lowerArgs_inactive_of (fun _ _ => by
      intro _ _ _ _ _ _ _ c l v lb eb ia
      exact lowerExpr_inactive c l v lb eb ia)
    compiled layout valid localsBound enableBound inactive

theorem lowerArms_inactive [Field F] [DecidableEq F]
    {program : Program F} {function : String} {locals : Locals F}
    {scrutinee result : Symbolic F} {remaining : ArithExpr F}
    {arms : List (Pattern F × Expr F)} {selectors : List (ArithExpr F)} {before after : BuildState F}
    (compiled : lowerArms program function locals scrutinee result remaining arms before = .ok (selectors, after))
    {calls : CallRelation F} {initial : Var → F}
    (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals)
    (inputBound : Bounded before.nextVar scrutinee) (resultBound : Bounded before.nextVar result)
    (remainingBound : remaining.inBounds before.nextVar = true) (inactive : remaining.denote initial = 0) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ selector ∈ selectors, selector.inBounds after.nextVar = true) ∧
      (∀ selector ∈ selectors, selector.denote assignment = 0) :=
  lowerArms_inactive_of (fun _ _ => by
      intro _ _ _ _ _ _ _ c l v lb eb ia
      exact lowerExpr_inactive c l v lb eb ia)
    compiled layout valid localsBound inputBound resultBound remainingBound inactive

end Aiur.Circuit.Compiler
