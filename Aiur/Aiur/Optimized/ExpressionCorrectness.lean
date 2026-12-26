import Aiur.Optimized.ExpressionCorrectness.CasesCore
import Aiur.Optimized.ExpressionCorrectness.CasesMemory
import Aiur.Optimized.ExpressionCorrectness.CasesOps
import Aiur.Optimized.ExpressionCorrectness.CasesMatch
import Aiur.Circuit.ExpressionCorrectness

namespace Aiur.Optimized.Compiler

open Circuit.Compiler (ExpressionMeaning localsEnvironment)

variable {F : Type} [Field F] [DecidableEq F]

theorem lower_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callSound : CallsSound program rom calls sourceCalls guard)
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId} {expr : Expr F}
    {target : Option (WireValue Witness)} {output : Symbolic F} {before after : State F}
    (compiled : lower program function locals scope expr target before = .ok (output, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        guard.holds environment expr →
        ExpressionMeaning program.enums rom sourceCalls environment expr
          (output.map (Circuit.ArithExpr.denote assignment))) := by
  match expr with
  | .literal _ => exact lower_literal_sound compiled
  | .var _ => exact lower_var_sound compiled
  | .tuple items =>
      exact lower_tuple_sound checked tags (fun item h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .construct _ _ args =>
      exact lower_construct_sound checked tags (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .project operand _ =>
      exact lower_project_sound checked (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .letValue _ operand body =>
      exact lower_letValue_sound checked tags romValid callProvenance (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c) (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .store operand =>
      exact lower_store_sound (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .load operand =>
      exact lower_load_sound romValid callProvenance (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .neg operand =>
      exact lower_neg_sound (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .hint _ key _ =>
      exact lower_hint_sound checked tags (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .assertEq _ left right =>
      exact lower_assertEq_sound checked tags (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c) (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .ptrEq left right =>
      exact lower_ptrEq_sound (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c) (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .binary _ left right =>
      exact lower_binary_sound (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c) (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .call _ args =>
      exact lower_call_sound romValid callSound callProvenance (fun arg h => by
        have := List.sizeOf_lt_of_mem h
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
  | .matchValue scrutinee arms =>
      exact lower_matchValue_sound checked tags romValid callProvenance (by
        intro _ _ _ _ _ _ c
        exact lower_sound checked tags romValid callSound callProvenance c)
        (fun arm h => by
          rcases arm with ⟨p, b⟩
          have hmem : sizeOf b < sizeOf arms := by
            have := List.sizeOf_lt_of_mem h
            simp only [Prod.mk.sizeOf_spec] at this
            omega
          intro _ _ _ _ _ _ c
          exact lower_sound checked tags romValid callSound callProvenance c)
        compiled
termination_by sizeOf expr
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem lowerArgs_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callSound : CallsSound program rom calls sourceCalls guard)
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scope : ScopeId} {args : List (Expr F)}
    {outputs : List (Symbolic F)} {before after : State F}
    (compiled : lowerArgs program function locals scope args before = .ok (outputs, after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ((before.activation scope).denote assignment = 1 → ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) →
        (∀ arg ∈ args, guard.holds environment arg) → ∃ values,
        DecodesValues program.enums (outputs.map (WireValue.map (Circuit.ArithExpr.denote assignment))) values ∧
        ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) :=
  lowerArgs_sound_of (fun _ _ => by
      intro _ _ _ _ _ _ c
      exact lower_sound checked tags romValid callSound callProvenance c)
    compiled

theorem lowerArms_sound {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    (tags : program.enums.tagsValid F = true)
    {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {rom : WireROM F} (romValid : rom.Valid)
    {guard : CallGuard program.enums (rom.decode program.enums) sourceCalls}
    (callSound : CallsSound program rom calls sourceCalls guard)
    (callProvenance : ∀ name args result, sourceCalls name args result →
      (∀ v ∈ args, (rom.decode program.enums).Provenance v) →
      (rom.decode program.enums).Provenance result)
    {function : String} {locals : Locals F} {scrutinee : Symbolic F} {result : WireValue Witness}
    {scopes : List ScopeId} {arms : List (Pattern F × Expr F)} {previous : List (List (Polynomial F))}
    (length : scopes.length = (retainArms program.enums arms).length) {before after : State F}
    (compiled : lowerArms program function locals scrutinee result scopes arms previous before = .ok ((), after)) :
    before.Extends after ∧ ∀ (assignment : Witness → F),
      (before.activation 0).denote assignment = 1 → after.Valid rom calls assignment →
      before.Valid rom calls assignment ∧ ∀ environment,
        DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
        environment.Provenance (rom.decode program.enums) → ∀ input,
        (scrutinee.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some input →
        (rom.decode program.enums).Provenance input →
        ((∀ earlier ∈ previous, ¬AllZero earlier assignment) →
          ∀ bindings body, selectArm input arms = some (bindings, body) →
            guard.holds (bindings ++ environment) body) →
        ∀ scope ∈ scopes, (before.activation scope).denote assignment = 1 →
          (∀ earlier ∈ previous, ¬AllZero earlier assignment) ∧ ∃ bindings body,
            selectArm input arms = some (bindings, body) ∧
            ExpressionMeaning program.enums rom sourceCalls (bindings ++ environment) body
              (result.map assignment) :=
  lowerArms_sound_of checked tags (fun _ _ => by
      intro _ _ _ _ _ _ c
      exact lower_sound checked tags romValid callSound callProvenance c)
    length compiled

end Aiur.Optimized.Compiler
