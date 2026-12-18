module

public import IxCK.Kernel.Semantics.Tower.SumTower
public import IxCK.Kernel.Semantics.Tower.FixFamI
public import IxCK.Kernel.Semantics.Tower.FixLeafI
public import IxCK.Kernel.Semantics.Tower.FixRecCoreI
public import IxCK.Kernel.Semantics.Tower.FixSquashI
public import IxCK.Kernel.Semantics.Tower.FixWire

@[expose] public section

/-!
# The fixed-point tower

The indexed leaves, family, squash and recursor core (`Fix*`) under one
module, plus the index tuple's retraction.
-/

namespace Ix.Kernel.Semantics
open Ix.Kernel.SetModel
open SetTheory SetTheory.Tower

variable {V : Type w} [SetTheory V]

section Slot

variable {u w : Nat} {ρp : Nat → V} {Ids : List AnnotTerm}

/-- **The index tuple's retraction**, at both regimes. -/
theorem projS_tupW (hI : IdxOk u ρp Ids) {is : List V} (hsp : SpineFit ρp Ids is) {l : Nat}
    (hl : l < Ids.length) : projS l (tupW u is) = is.getD l pt := by
  have hislen : is.length = Ids.length := hsp.length_eq
  by_cases hu : u = 0
  · subst hu
    rw [tupW_zero, projS_pt, spineFit_pt_of_bound0 hI.2 hsp l (by omega)]
  · rw [tupW_pos hu, projS_mkTower l is (by omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega), Option.getD_some]

end Slot

end Ix.Kernel.Semantics
