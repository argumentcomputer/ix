import IxCC.Cfg.Rc.Proof.Array.CellsPrimTables

/-! # `htag64` under the tagged-path guard of `instrRaw` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`instrRaw` lowers `x := op as` tagged when it is neither a `rawNat64` primitive nor a comparison
`rawCompare` reads raw. On that path the word-boxing check applies (`rawLowered` is false:
`cells_rawLowered_nat`, `cells_rawLowered_compare`), and `cells_htag64` bounds the raw 64-bit
operands below `2^63`. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Rt IxCC.Rt.Proof
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-- **`htag64` guarded by the tagged path**, from the word-boxing check at the register shapes of
`f`'s source function, the operand facts `hopd`, `NatMap.Inv F.funs`, and, for a primitive that
is not a two-operand comparison, no wide operand (`hnarrow`). -/
theorem cells_htag64_guarded {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f x : Nat} {sfd : Fir.Fun} {op : Lam.Prim}
    {as : List Fir.Arg} {H : Own.Heap true} {ρ : Own.Env}
    (hbox : NatCells.BoxInstrOk (cellsTablesOf F P pairs slow).toRawTables (cellsL F P)
      (NatCells.regShapes (cellsL F P) f sfd) (cellsW F P) f (.bind x (.fir (.prim op as))))
    (hop : Rt.NatCells.isNatPrim op = true)
    (hFinv : Src.NatMap.Inv F.funs) (hsfd : F.fun? f = some sfd)
    (hnarrow : (∀ c a b, compareOf op = some c → as ≠ [a, b]) →
      as.any ((cellsTablesOf F P pairs slow).wideOperand f) = false)
    (hopd : ∀ y u, .var y ∈ as → ρ.get? y = some u →
      ∃ wy, Own.Proof.Den H u wy ∧
        Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc (((cellsL F P).cert.fn f).var y) wy) :
    (cellsTablesOf F P pairs slow).rawNat64 f x op as = false →
      (∀ a b, as = [a, b] → (compareOf op).isSome = true →
        (cellsTablesOf F P pairs slow).rawCompare f a b = false) →
      ∀ y u, .var y ∈ as → (cellsTablesOf F P pairs slow).varWidth f y = some .w64 →
        ρ.get? y = some u → ∀ k, u.natIn H = some k → k < 2 ^ 63 := by
  intro hr hcmp
  refine cells_htag64 hbox hop ?_ hopd
  by_cases hpair : ∃ c a b, compareOf op = some c ∧ as = [a, b]
  · obtain ⟨c, a, b, hc, rfl⟩ := hpair
    exact cells_rawLowered_compare hFinv hsfd hc (hcmp a b rfl (by simp [hc]))
  · have hnc : ∀ c a b, compareOf op = some c → as ≠ [a, b] :=
      fun c a b hc has => hpair ⟨c, a, b, hc, has⟩
    exact cells_rawLowered_nat hnc (hnarrow hnc) hr

end IxCC.Cfg.Rc.Proof.Array.Cells
