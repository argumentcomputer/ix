import IxCC.Shape.Src.Hook
import IxCCAiur.Claim

set_option autoImplicit false

namespace IxCC.AiurBackend.Progress

/-- Decidable check that `cert` proves source progress and canonical `Nat`
output for root `r` of arity `n`. -/
def checkShapeCanonNat (src : Src.Program) (cert : SrcShape.Cert) (r n : Nat) : Bool :=
  SrcShape.certOk src cert && SrcShape.natRootOk src cert r n

end IxCC.AiurBackend.Progress
