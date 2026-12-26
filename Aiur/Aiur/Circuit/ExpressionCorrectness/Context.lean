import Aiur.Circuit.PatternCorrectness
import Aiur.Circuit.ValueCorrectness
import Aiur.Circuit.ValidationCorrectness
import Aiur.WireComposition
import Aiur.WireMemory
import Aiur.InputTypes

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

/-- Interpreting decoded call premises suffices for local compiler soundness. -/
def CallsSound [Field F] [DecidableEq F] (decls : Declarations)
    (calls : Circuit.CallRelation F) (sourceCalls : Aiur.CallRelation F) : Prop :=
  ∀ name args result, calls name args result → ∀ values value,
    DecodesValues decls args values → result.decode decls = some value → sourceCalls name values value

/-- The output's canonical encoding and its evaluation are proved together. -/
def ExpressionMeaning [Field F] [DecidableEq F] (decls : Declarations)
    (rom : WireROM F) (calls : Aiur.CallRelation F) (locals : Environment F)
    (expr : Expr F) (output : WireValue F) : Prop :=
  ∃ value, output.decode decls = some value ∧ ROMEvalExprWith decls (rom.decode decls) calls locals expr value

/-- Induction hypothesis consumed by the modular `lowerExpr_sound` case lemmas. -/
def ExprSound [Field F] [DecidableEq F] (program : Program F) (rom : WireROM F)
    (calls : Circuit.CallRelation F) (sourceCalls : Aiur.CallRelation F)
    (function : String) (expr : Expr F) : Prop :=
  ∀ {locals : Locals F} {enable : ArithExpr F} {output : Symbolic F} {before after : BuildState F}
    {assignment : Var → F},
    lowerExpr program function locals enable expr before = .ok (output, after) →
    after.Valid rom calls assignment →
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment →
      ExpressionMeaning program.enums rom sourceCalls environment expr
        (output.map (ArithExpr.denote assignment)))

theorem lowerArgs_sound_of [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprSound program rom calls sourceCalls function arg)
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {assignment : Var → F} (valid : after.Valid rom calls assignment) :
    before.Valid rom calls assignment ∧ (enable.denote assignment = 1 → ∀ environment,
      DecodesEnvironment program.enums (localsEnvironment locals assignment) environment → ∃ values,
        DecodesValues program.enums (outputs.map (WireValue.map (ArithExpr.denote assignment))) values ∧
        ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) := by
  induction args generalizing outputs before with
  | nil =>
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
      exact ⟨valid, fun _ _ _ => ⟨[], .nil, .nil⟩⟩
  | cons arg args ih =>
      simp only [lowerArgs] at compiled
      obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
      obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
      obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
      obtain ⟨middleValid, tailEval⟩ := ih (fun a' h => hArgs a' (List.mem_cons_of_mem _ h)) tailRun
      obtain ⟨previous, headEval⟩ := hArgs arg List.mem_cons_self headRun middleValid
      refine ⟨previous, fun active environment decoded => ?_⟩
      obtain ⟨head, headDecode, headEval⟩ := headEval active environment decoded
      obtain ⟨tail, tailDecode, tailEval⟩ := tailEval active environment decoded
      exact ⟨head :: tail, .cons headDecode tailDecode, .cons headEval tailEval⟩

end Aiur.Circuit.Compiler
