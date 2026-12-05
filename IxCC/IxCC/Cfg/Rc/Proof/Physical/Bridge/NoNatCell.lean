import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorInvariant
import IxCC.Rt.Rc.Proof.NoNatCell

/-! # No natural's cell on the array-free route (lane N, R-2b-1)

`Own.NoNatCell` (`Rt/Rc/Proof/NoNatCell.lean`) says that no live cell of a heap is a natural's.
The array-free route's table invariant `HeapCtorOk`, which the simulation already carries
(`HeapState.compatible`), implies it in either mode (`HeapCtorOk.noNatCell`): a table constructor
has no scalar field, a natural's cell has one. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge

variable {nc : Bool}
open IxCC IxCC.Own

/-- The array-free route's table invariant excludes a natural's cell, in either mode. -/
theorem HeapCtorOk.noNatCell {T : Rt.Lower.Tables} {H : Heap nc} (h : HeapCtorOk T H) :
    NoNatCell H := fun l rc m b hc =>
  natCellAt_of_ctor_ne (ne_natInfo_of_nscalar (h l rc m b hc).1.scanned)

end IxCC.Cfg.Rc.Proof.Physical.Bridge
