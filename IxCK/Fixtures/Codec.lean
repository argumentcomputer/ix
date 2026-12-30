import IxCK.Ixon.Verify
import IxCK.Fixtures.CodecCore

/-! The production Ixon codec: exact round trips, the bounded and canonical
decoders' refusals and budgets, verified by compiled runtime checks
(`IxCK.Fixtures.CodecCore`) and the proof examples below. -/

namespace Tests.Ix.Kernel.Codec

example (value : Ixon.Constant) (h : value.wireWF) :
    Ixon.deConstantExact (Ixon.serConstant value) = .ok value :=
  Ixon.Verify.deConstantExact_serConstant value h

example (value : Ixon.Constant) (h : value.wireWF) :
    Ixon.Bounded.deConstant (Ixon.serConstant value).size
      (Ixon.Bounded.univNodes value.univs) (Ixon.serConstant value) = .ok value :=
  Ixon.Verify.BoundedConstant.deConstant_serConstant value h _ _ (by omega) (by omega)

example (value : Ixon.Constant) (h : value.wireWF) (binders : value.bindersCanonical = true)
    (modes : value.modesCanonical = true) :
    Ixon.Canonical.deConstant (Ixon.serConstant value).size
      (Ixon.Bounded.univNodes value.univs) (Ixon.serConstant value) = .ok value :=
  Ixon.Verify.Canonical.deConstant_serConstant value h binders modes _ _ (by omega) (by omega)

example (start finish : Ixon.GetState) (value : Ixon.Expr)
    (valid : start.idx ≤ start.bytes.size) (read : Ixon.getExpr start = .ok value finish) :
    value.resourceSize + 1 ≤ 2 * (finish.idx - start.idx) :=
  (Ixon.Verify.ReaderBounds.getExpr_bound _ _ _ valid read).units_le

example (bytes : ByteArray) (value : Ixon.Constant)
    (read : Ixon.deConstantExact bytes = .ok value) : value.resourceSize ≤ 2 * bytes.size :=
  Ixon.Verify.ConstantBounds.deConstantExact_resource_bound bytes value read

end Tests.Ix.Kernel.Codec
