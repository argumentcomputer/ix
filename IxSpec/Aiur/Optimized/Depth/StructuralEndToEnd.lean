import Aiur.Optimized.Program
import Aiur.Optimized.Physical
import Aiur.Optimized.Depth.Structural

namespace Aiur.Optimized.Physical

open Circuit

variable {F : Type} [Field F] [DecidableEq F]
variable {source : Generic.Source F} {entries : List String}

/-- The depth certificate of the physical circuits of a compiled program: the circuit half
(`Depth.Structural.certify`), and the source half (`Depth.Structural.check`) for some measures
of the functions compiled to circuits without a depth word. -/
def Prepared.DepthCertified {specialized : Generic.Specialized source entries}
    (compiled : GenericArtifact specialized)
    (prepared : Prepared compiled.artifact) (cfg : Depth.Config) : Prop :=
  Depth.Structural.certify cfg prepared.system = true ∧
    ∃ measures, Depth.Structural.check cfg compiled.inlined.program prepared.representative
      measures = true

end Aiur.Optimized.Physical
