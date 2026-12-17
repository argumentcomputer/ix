module

public import IxCK.Kernel.Semantics.Tower.TowerKit
public import IxCK.Kernel.Semantics.Tower.TowerWire
public import IxCK.Kernel.Semantics.Tower.IdxEq
public import IxCK.Kernel.Semantics.Tower.IhSpell
public import IxCK.Kernel.Semantics.Tower.SumCase
public import IxCK.Kernel.Semantics.Tower.SumLeaf
public import IxCK.Kernel.Semantics.Tower.SumMk
public import IxCK.Kernel.Semantics.Tower.SumRec
public import IxCK.Kernel.Semantics.Tower.SumRecCase
public import IxCK.Kernel.Semantics.Tower.SumWire

@[expose] public section

/-!
# The sum tower

The tagged-sum leaves, cases, tupler and recursor (`Sum*`, `IdxEq`,
`IhSpell`, `TowerWire`) under one module, plus field-chain
concatenation.
-/

namespace Ix.Kernel.Semantics

/-- Two field chains, one after the other. -/
theorem fieldsBelow_append : ∀ {Ds Es : List AnnotTerm} {k : Nat},
    FieldsBelow k Ds → FieldsBelow (k + Ds.length) Es → FieldsBelow k (Ds ++ Es)
  | [], _, k, _, hE => by simpa using hE
  | D :: Ds, Es, k, hD, hE =>
    ⟨hD.1, fieldsBelow_append hD.2
      (by rw [show k + 1 + Ds.length = k + (D :: Ds).length from by
            rw [List.length_cons]; omega]; exact hE)⟩

end Ix.Kernel.Semantics
