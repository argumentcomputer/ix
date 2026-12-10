import Aiur.Optimized.Basic
import Aiur.Circuit.Basic

namespace Aiur.Circuit

open Aiur.Optimized (Polynomial)

variable {F : Type} [Field F] [DecidableEq F]

/-- A physical local rule, retaining the exact ordered list of call slots. -/
def Chip.LocalRule (chip : Chip F) (rom : WireROM F)
    (conclusion : Message F) (premises : List (Message F)) : Prop :=
  ∃ row, row.chip = chip.name ∧ chip.ValidRow rom row ∧
    chip.receive row = conclusion ∧ chip.premises row = premises

def Chip.ValidAssignment (chip : Chip F) (rom : WireROM F) (a : Var → F) : Prop :=
  Satisfies chip.constraints a ∧ ∀ lookup ∈ chip.memory, lookup.Valid rom a

def Chip.conclusion (chip : Chip F) (a : Var → F) : Message F :=
  ⟨chip.name, chip.inputs.map (WireValue.map a), chip.output.map (ArithExpr.denote a)⟩

def Chip.requirements (chip : Chip F) (a : Var → F) : List (Message F) :=
  chip.sends.filterMap fun send =>
    if send.enable.denote a = 1 then some (send.message a) else none

def Chip.Refines (source target : Chip F) : Prop :=
  ∀ rom a, source.ValidAssignment rom a → ∃ b,
    target.ValidAssignment rom b ∧ target.conclusion b = source.conclusion a ∧
      target.requirements b = source.requirements a

def Chip.Equivalent (source target : Chip F) : Prop :=
  source.Refines target ∧ target.Refines source

/-- Include guards, interfaces, and inactive lookup slots when finding unused columns. -/
def Chip.expressions (chip : Chip F) : List (ArithExpr F) :=
  (chip.inputs.flatMap WireValue.words).map .var ++ chip.output.words ++ chip.constraints ++
    chip.sends.flatMap (fun send => send.enable ::
      send.args.flatMap WireValue.words ++ send.result.words.map .var) ++
    chip.memory.flatMap (fun lookup => lookup.enable :: lookup.address :: lookup.value.words)

def Chip.variables (chip : Chip F) : List Var := chip.expressions.flatMap Polynomial.vars

end Aiur.Circuit
