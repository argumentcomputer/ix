import Aiur.Optimized.Layout
import Aiur.Optimized.Basic
import Aiur.Circuit.Basic

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

def Call.message (call : Call F) (assignment : Witness → F) : Circuit.Message F :=
  ⟨call.channel, call.args.map (WireValue.map (Circuit.ArithExpr.denote assignment)), call.result.map assignment⟩

/-- Equations and ROM membership have no evaluation order. Calls are exposed
as premises rather than interpreted recursively at this boundary. -/
def ScopedChip.ValidAssignment (chip : ScopedChip F) (rom : WireROM F) (assignment : Witness → F) : Prop :=
  (∀ equation ∈ chip.equations.toList,
    (chip.activation equation.scope).denote assignment * equation.polynomial.denote assignment = 0) ∧
  (∀ cell ∈ chip.cells.toList, (chip.activation cell.scope).denote assignment = 1 →
    (cell.address.denote assignment, cell.value.map (Circuit.ArithExpr.denote assignment)) ∈ rom.entries)

def ScopedChip.conclusion (chip : ScopedChip F) (assignment : Witness → F) : Circuit.Message F :=
  ⟨chip.name, chip.inputs.map (WireValue.map assignment), chip.output.map assignment⟩

def ScopedChip.premises (chip : ScopedChip F) (assignment : Witness → F) : List (Circuit.Message F) :=
  chip.calls.toList.filterMap fun call =>
    if (chip.activation call.scope).denote assignment = 1 then some (call.message assignment) else none

/-- Witness transport preserves every call occurrence and the same ROM. -/
def ScopedChip.Refines (source target : ScopedChip F) : Prop :=
  ∀ rom assignment, source.ValidAssignment rom assignment →
    ∃ translated, target.ValidAssignment rom translated ∧
      target.conclusion translated = source.conclusion assignment ∧
      target.premises translated = source.premises assignment

def ScopedChip.Equivalent (source target : ScopedChip F) : Prop :=
  source.Refines target ∧ target.Refines source

def ScopedChip.Rule (chip : ScopedChip F) (rom : WireROM F)
    (conclusion : Circuit.Message F) (premises : List (Circuit.Message F)) : Prop :=
  ∃ assignment, chip.ValidAssignment rom assignment ∧
    chip.conclusion assignment = conclusion ∧ chip.premises assignment = premises

end Aiur.Optimized
