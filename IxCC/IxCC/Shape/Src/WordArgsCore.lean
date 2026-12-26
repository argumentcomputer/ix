import IxCC.Shape.Basic

/-!
# Executable parameter-shape mapping for word arguments (`IxCC.Shape.Src.WordArgsCore`)

Executable helpers (`paramShape`, `paramShapes`), separated from soundness proofs
(`IxCC.Shape.Src.WordArgs`) so production binaries do not import `IxCC.Shape.Src.Hook` or
`IxCC.Lam.Erase.Proof.WordArgs`.
-/

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape)

/-- The shape of a parameter of kind `t`. -/
def paramShape : Option Width → Shape
  | none => .nat
  | some w => .word w

/-- The parameter shapes of a list of kinds. -/
def paramShapes (ts : List (Option Width)) : List Shape :=
  ts.map paramShape

end IxCC.SrcShape
