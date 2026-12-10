/-! First-order result type vocabulary referenced by `Recheck.resultTy` and `SrcShape.natRootOk`. -/
namespace IxCC.Rt

/-- First-order types, as far as Phase 1 reads them. -/
inductive FoTy where
  | nat
  /-- An inductive of the signature (`Bool` and other enumerations too). -/
  | ind (i : Nat)
  deriving DecidableEq, Repr, Inhabited

end IxCC.Rt
