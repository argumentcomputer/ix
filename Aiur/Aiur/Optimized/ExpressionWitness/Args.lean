import Aiur.Optimized.WitnessContext
import Aiur.WireComposition

namespace Aiur.Optimized.Compiler

variable {F : Type} [Field F] [DecidableEq F]
open Circuit.Compiler (Bounded LocalsBounded CallsComplete localsEnvironment)

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

abbrev finishBuild (scope : ScopeId) (target : Option (WireValue Witness)) (wire : Symbolic F) :
    Build F (Symbolic F) := do
  if let some result := target then
    equalValue scope (result.map Polynomial.var) wire
    return result.map Polynomial.var
  return wire

theorem lower_finish_complete {program : Program F} (checked : checkDeclarations program.enums = .ok ())
    {calls : Circuit.CallRelation F} {scope : ScopeId}
    {target : Option (WireValue Witness)} {wire output : Symbolic F} {before middle after : State F}
    {rom : WireROM F} {initial : Witness → F} {value : Value F}
    (scopeLayout : before.Scoped) (scopeValid : scope < before.scopes.size)
    (targetBound : TargetBound (F := F) before.roles.size target)
    (targetDecode : TargetDecodes program.enums target initial value)
    (allStructure : before.Extends after)
    (body : ∃ assignment, Extension rom calls before middle initial assignment ∧ Bounded middle.roles.size wire ∧
      (wire.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value)
    (finishRun : finishBuild scope target wire middle = .ok (output, after)) :
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.roles.size output ∧
      (output.map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
  have sameScopes := finish_scopes finishRun
  have scopeEq : middle.activation scope = before.activation scope := by
    rw [← allStructure.activation_eq scopeValid]
    simp only [State.activation, sameScopes]
  obtain ⟨assignment, ext, bounded, decodedWire⟩ := body
  cases target with
  | none =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finishRun
      exact ⟨assignment, ext, bounded, decodedWire⟩
  | some candidate =>
      obtain ⟨⟨⟩, last, equalRun, finished⟩ := bind_ok.mp finishRun
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      have candidateBound := (targetBound candidate rfl).mono ext.increase
      have candidateDecoded := Extension.targetDecode ext targetBound targetDecode candidate rfl
      have canonical : ((candidate.map Polynomial.var).map (Circuit.ArithExpr.denote assignment)).decode program.enums = some value := by
        simpa only [WireValue.map_map, Function.comp_def, Scalar.Circuit.ArithExpr.denote] using candidateDecoded
      have equality := WireValue.decode_injective checked canonical decodedWire
      have finishExt := equalValue_complete equalRun ext.layout ext.validAssignment
        (by rw [scopeEq]; exact ext.bound (scopeLayout.activation_bound scope))
        candidateBound bounded (Or.inr equality)
      exact ⟨assignment, ext.trans finishExt, candidateBound.mono finishExt.increase, canonical⟩

theorem lowerArgs_complete_of {program : Program F} {calls : Circuit.CallRelation F}
    {sourceCalls : Aiur.CallRelation F} {function : String} {locals : Locals F}
    {scope : ScopeId} {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : State F}
    (hArgs : ∀ arg ∈ args, ExprComplete program sourceCalls calls function arg)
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
      DecodesValues program.enums (outputs.map (WireValue.map (Circuit.ArithExpr.denote assignment))) values := by
  induction args generalizing outputs before initial values with
  | nil =>
      cases evaluated
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
      exact ⟨initial, .refl stateLayout ((before.valid_iff_reference rom calls initial).mp valid), by simp, .nil⟩
  | cons arg args ih =>
      cases evaluated with
      | cons headEval tailEval =>
          simp only [lowerArgs] at compiled
          obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
          obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨a, headExt, headBound, headDecode⟩ := hArgs arg List.mem_cons_self headRun
            stateLayout scopeLayout valid scopeValid localsBound (by simp [TargetBound]) active decoded
            (by simp [TargetDecodes]) headEval
          obtain ⟨headStructure, headScoped⟩ := lower_scoped headRun scopeLayout scopeValid
          obtain ⟨b, tailExt, tailBound, tailDecode⟩ := ih (fun a' h => hArgs a' (List.mem_cons_of_mem _ h))
            tailRun headExt.layout headScoped headExt.validAssignment (headStructure.scopeValid scopeValid)
            (localsBound.mono headExt.increase) ((headExt.activation headStructure scopeLayout scopeValid).trans active)
            (headExt.environment localsBound decoded) tailEval
          refine ⟨b, headExt.trans tailExt, ?_, .cons (tailExt.decoded_value headBound headDecode) tailDecode⟩
          intro output member
          rcases List.mem_cons.mp member with rfl | member
          · exact headBound.mono tailExt.increase
          · exact tailBound output member

end Aiur.Optimized.Compiler
