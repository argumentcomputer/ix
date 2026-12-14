import IxCC.Rt.Rc.Proof.LiveMemory

/-! # Stored values that are not big literals (`IxCC.Cfg.Rc.Proof.Array.Cells`)

A step that writes heap fields (a constructor allocation, a reuse, an array store, a closure
capture) stores each value's word in a field of a live cell, and the live-cell invariant
(`Rt.Rc.Procs.LiveCell.fields`) asks every field's value for a word under `valueWord`. On the cells
route a literal from `2^63` on has no such word: its operand is a static leaf cell (`CellWord`), a
location the model does not know. `StoredNotBigLit` is the premise that none of the stored values
is such a literal. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC.Rt.Rc.Procs (AddressMap valueWord)

/-- **Every stored value has a word under the address map**: no value of `vs` (the evaluated
operands a step writes into heap fields) is a literal without an immediate word. -/
def StoredNotBigLit (addresses : AddressMap) (vs : List Own.RVal) : Prop :=
  ∀ v ∈ vs, ∃ w, valueWord addresses v = some w

end IxCC.Cfg.Rc.Proof.Array.Cells
