import IxCC.Shape.Src.Check
import IxCC.Recheck.Run

set_option autoImplicit false

namespace IxCC.SrcShape

open IxCC.Src
open IxCC.Shape (Shape arrows)

/-- **A `Nat` root of the certificate**: root `r` has the instance of `n` `Nat`
parameters and a `Nat` result, and its declared result type is `Nat`. -/
def natRootOk (src : Src.Program) (sc : Cert) (r n : Nat) : Bool :=
  match src.roots[r]? with
  | some (_, c) =>
    decide ((c, ([] : Levels), arrows (List.replicate n .nat) .nat) ∈ sc.insts) &&
      decide (Recheck.resultTy src c = some .nat)
  | none => false

end IxCC.SrcShape
