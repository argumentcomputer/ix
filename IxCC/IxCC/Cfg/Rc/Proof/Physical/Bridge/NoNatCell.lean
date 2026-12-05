import IxCC.Cfg.Rc.Proof.Physical.Bridge.CtorInvariant

/-! # No natural's cell in the counted heap (lane N, R-2b-1)

The big-`Nat` mode's machine never creates a natural's leaf cell until R-3: where the model
(`Own.Plain.evalPrim`, `placeNat`) places a cell for a `Nat` result at or above `Own.natCellMin`,
the lowered primitive stops with `natOverflow`, a target resource failure, which every simulation
admits (`Sem.Result.Refines.resource`: any source result is refined by a target resource failure);
and nothing else creates one (`toLimbs`/`ofLimbs` are refused by the shape check until R-3). So the
heap of every state the machine reaches holds no natural's cell. `NoNatCell` says so; in the default
mode it is trivial (`noNatCell_default`), and the array-free route's table invariant `HeapCtorOk`,
which the simulation already carries (`HeapState.compatible`), implies it in either mode
(`HeapCtorOk.noNatCell`): a table constructor has no scalar field, a natural's cell has one. -/

set_option autoImplicit false
namespace IxCC.Cfg.Rc.Proof.Physical.Bridge

variable {nc : Bool}
open IxCC IxCC.Own

/-- **No live cell of the heap is a natural's leaf cell**, read in the heap's own mode. -/
def NoNatCell (H : Heap nc) : Prop :=
  ∀ location refs mode body, H.cell? location = some (.live refs mode body) →
    natCellAt nc mode body = none

/-- In the default mode no cell is a natural's. -/
theorem noNatCell_default (H : Heap) : NoNatCell H := fun _ _ _ _ _ => rfl

/-- The empty heap holds no natural's cell. -/
theorem noNatCell_empty : NoNatCell ({} : Heap nc) := by
  intro l rc m b h
  simp [Heap.cell?] at h

/-- The array-free route's table invariant excludes a natural's cell, in either mode. -/
theorem HeapCtorOk.noNatCell {T : Rt.Lower.Tables} {H : Heap nc} (h : HeapCtorOk T H) :
    NoNatCell H := fun l rc m b hc =>
  natCellAt_of_ctor_ne (ne_natInfo_of_nscalar (h l rc m b hc).1.scanned)

end IxCC.Cfg.Rc.Proof.Physical.Bridge
