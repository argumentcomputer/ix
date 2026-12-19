import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Fir.Proof.Descent

/-! # Cells: the slow-path entries end

An admitted cells compile (`CellsAdmission`) passed the descent check over the library its slow
entries reach (`NatCells.descent_of_lowerFunctions`), so the entry of every `Nat` primitive ends
at some clock on every list of literals (`CellsAdmission.slowTerminates`, by
`Fir.Descent.check_sound`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

theorem mem_descentLib {F : Fir.Program} {slow : Rt.NatCells.NatSlow} {g : Fir.FunId}
    (h : (NatCells.libSet F slow).contains g = true) : g ∈ NatCells.descentLib F slow := by
  unfold Src.NatMap.contains at h
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp h
  exact List.mem_map.mpr ⟨(g, u), Src.NatMap.mem_toList hu, rfl⟩

/-- **The slow entries of an admitted cells compile end** on every list of literals of the
primitive's arity. -/
theorem CellsAdmission.slowTerminates {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    ∀ op ∈ Rt.NatCells.natPrims, ∀ g, slow.entry op = some g →
      Fir.Descent.EntryTerminatesFir F op g :=
  fun _ hop g hg ns _ =>
    Fir.Descent.check_sound F (NatCells.descent_of_lowerFunctions adm.lowering) g
      (mem_descentLib (NatCells.entry_libSet hop hg)) (Fir.Descent.lits ns)

/-- The same, as `SlowTerminatesFir` over the entries of the `Nat` primitives. -/
theorem CellsAdmission.slowTerminatesFir {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    Fir.Descent.SlowTerminatesFir F
      (fun op => if op ∈ Rt.NatCells.natPrims then slow.entry op else none) := by
  intro op g hg
  by_cases hop : op ∈ Rt.NatCells.natPrims
  · simp only [hop, ↓reduceIte] at hg
    exact adm.slowTerminates op hop g hg
  · simp [hop] at hg

end IxCC.Cfg.Rc.Proof.Array.Cells
