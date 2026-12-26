import Aiur.Circuit.EncodingWitness
import Aiur.Circuit.InactiveWitness
import Aiur.Circuit.ExpressionCorrectness
import Aiur.Circuit.PatternIrrefutable

namespace Aiur.Circuit.Compiler

variable {F : Type} {rom : WireROM F}

set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Induction hypothesis consumed by the modular `lowerExpr_complete` case lemmas. -/
def ExprComplete [Field F] [DecidableEq F] (program : Program F) (rom : WireROM F)
    (sourceCalls : Aiur.CallRelation F) (calls : Circuit.CallRelation F)
    (function : String) (expr : Expr F) : Prop :=
  ∀ {locals : Locals F} {enable : ArithExpr F} {output : Symbolic F} {before after : BuildState F}
    {initial : Var → F} {environment : Environment F} {value : Value F},
    lowerExpr program function locals enable expr before = .ok (output, after) →
    before.WellFormed → before.Valid rom calls initial →
    LocalsBounded before.nextVar locals → enable.inBounds before.nextVar = true →
    enable.denote initial = 1 →
    DecodesEnvironment program.enums (localsEnvironment locals initial) environment →
    ROMEvalExprWith program.enums (rom.decode program.enums) sourceCalls environment expr value →
    ∃ assignment, Extension rom calls before after initial assignment ∧ Bounded after.nextVar output ∧
      (output.map (ArithExpr.denote assignment)).decode program.enums = some value

theorem lowerArgs_complete_of [Field F] [DecidableEq F]
    {program : Program F} {calls : Circuit.CallRelation F} {sourceCalls : Aiur.CallRelation F}
    {function : String} {locals : Locals F} {enable : ArithExpr F}
    {args : List (Expr F)} {outputs : List (Symbolic F)} {before after : BuildState F}
    (hArgs : ∀ arg ∈ args, ExprComplete program rom sourceCalls calls function arg)
    (compiled : lowerArgs program function locals enable args before = .ok (outputs, after))
    {initial : Var → F} (layout : before.WellFormed) (valid : before.Valid rom calls initial)
    (localsBound : LocalsBounded before.nextVar locals) (enableBound : enable.inBounds before.nextVar = true)
    (active : enable.denote initial = 1) {environment : Environment F}
    (decoded : DecodesEnvironment program.enums (localsEnvironment locals initial) environment)
    {values : List (Value F)}
    (evaluated : ROMEvalArgsWith program.enums (rom.decode program.enums) sourceCalls environment args values) :
    ∃ assignment, Extension rom calls before after initial assignment ∧
      (∀ wire ∈ outputs, Bounded after.nextVar wire) ∧
      DecodesValues program.enums (outputs.map (WireValue.map (ArithExpr.denote assignment))) values := by
  induction args generalizing outputs before initial values with
  | nil =>
      cases evaluated
      obtain ⟨rfl, rfl⟩ := pure_ok.mp (by simpa only [lowerArgs] using compiled)
      exact ⟨initial, .refl layout valid, by simp, .nil⟩
  | cons arg args ih =>
      cases evaluated with
      | cons headEval tailEval =>
          simp only [lowerArgs] at compiled
          obtain ⟨head, middle, headRun, rest⟩ := bind_ok.mp compiled
          obtain ⟨tail, last, tailRun, finished⟩ := bind_ok.mp rest
          obtain ⟨rfl, rfl⟩ := pure_ok.mp finished
          obtain ⟨a, e₁, headBound, headDecode⟩ := hArgs arg List.mem_cons_self headRun
            layout valid localsBound enableBound active decoded headEval
          obtain ⟨b, e₂, tailBound, tailDecode⟩ := ih (fun a' h => hArgs a' (List.mem_cons_of_mem _ h))
            tailRun e₁.layout e₁.valid (localsBound.mono e₁.increase) (e₁.bound enableBound)
            ((e₁.polynomial enableBound).trans active) (e₁.environment localsBound decoded) tailEval
          refine ⟨b, e₁.trans e₂, ?_, .cons (e₂.decoded_value headBound headDecode) tailDecode⟩
          intro wire member
          rcases List.mem_cons.mp member with rfl | member
          · exact headBound.mono e₂.increase
          · exact tailBound wire member

end Aiur.Circuit.Compiler
