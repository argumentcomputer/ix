import Aiur.Optimized.Basic
import Aiur.Optimized.ScopedSemantics
import Aiur.Optimized.PhysicalSemantics

namespace Aiur.Optimized

variable {F : Type} [Field F] [DecidableEq F]

def ScopedChip.Realizes (source : ScopedChip F) (physical : Circuit.Chip F) : Prop :=
  ∀ rom conclusion premises, source.Rule rom conclusion premises ↔ physical.LocalRule rom conclusion premises

structure CheckedLayout (source : ScopedChip F) extends LaidOutChip F where
  equivalent : source.Realizes chip
  name_eq : chip.name = source.name
  inputTypes : chip.inputs.map WireValue.type = source.inputs.map WireValue.type
  outputType : chip.output.type = source.output.type

end Aiur.Optimized
