import IxCC.Own.Semantics
import IxCC.Own.Proof.Heap

/-! # No natural's cell in the counted heap (lane N, R-2b-1)

The big-`Nat` mode's machine never creates a natural's leaf cell until R-3: where the model
(`Own.Plain.evalPrim`, `placeNat`) places a cell for a `Nat` result at or above `Own.natCellMin`,
the lowered primitive stops with `natOverflow`, a target resource failure, which every simulation
admits (`Sem.Result.Refines.resource`: any source result is refined by a target resource failure);
and nothing else creates one (`toLimbs`/`ofLimbs` are refused by the shape check until R-3). So the
heap of every state the machine reaches holds no natural's cell. `NoNatCell` says so; in the default
mode it is trivial (`noNatCell_default`).

On such a heap every reader that the big mode changes reads as the default mode does: a value read
as a natural is a literal (`NoNatCell.natIn_lit`, `NoNatCell.asNat_val`), which is what the
runtime's untagging of an index or a count relies on. -/

set_option autoImplicit false
namespace IxCC.Own

variable {nc : Bool}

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

/-- On a heap with no natural's cell, a value read as a natural is a literal. -/
theorem NoNatCell.natIn_lit {H : Heap nc} (hno : NoNatCell H) {v : RVal} {n : Nat}
    (h : v.natIn H = some n) : v = .lit (.nat n) := by
  cases v with
  | lit l =>
    cases l with
    | nat m => simp only [RVal.natIn, Option.some.injEq] at h; subst h; rfl
    | str _ => simp [RVal.natIn] at h
  | loc ℓ =>
    rw [RVal.natIn_loc] at h
    cases hc : H.cell? ℓ with
    | none => simp [hc] at h
    | some c =>
      cases c with
      | dead => simp [hc] at h
      | live r m b => simp only [hc, hno ℓ r m b hc] at h; cases h
  | ctor0 _ => simp [RVal.natIn] at h
  | erased => simp [RVal.natIn] at h

/-- On a heap with no natural's cell, a pending value read as a natural is a literal. -/
theorem NoNatCell.asNat_val {H : Heap nc} (hno : NoNatCell H) {v : RVal} {n : Nat}
    (h : PVal.asNat H (.val v) = some n) : v = .lit (.nat n) := by
  rw [PVal.asNat_val] at h
  exact hno.natIn_lit h

end IxCC.Own
