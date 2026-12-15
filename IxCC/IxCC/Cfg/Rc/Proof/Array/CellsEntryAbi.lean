import IxCC.Cfg.Rc.Proof.Array.CellsAdmission

/-! # The entry ABI of a cells compile (`CellsEntryAbi`)

`NatCells.lowerFunctions` refuses a slow entry with a raw parameter or a raw result: every entry
of a `Nat` primitive takes and returns tagged words under the tables the compile lowers with
(`lowerFunctions_entryAbi`, `CellsAdmission.entryAbi`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec

/-- A loop over `xs` whose every step that succeeds yields and establishes `Q` of its element:
when the loop succeeds, `Q` holds of every element. -/
theorem forIn_yield_ok {α : Type} {Q : α → Prop}
    {body : α → PUnit → Except String (ForInStep PUnit)}
    (hbody : ∀ x s, body x PUnit.unit = .ok s → Q x ∧ s = .yield PUnit.unit) :
    ∀ {xs : List α} {r : PUnit}, forIn xs PUnit.unit body = .ok r → ∀ x ∈ xs, Q x
  | [], _, _ => fun _ hx => by cases hx
  | y :: ys, r, h => by
    rw [List.forIn_cons] at h
    cases hy : body y PUnit.unit with
    | error e => simp [hy, bind, Except.bind] at h
    | ok s =>
      obtain ⟨hq, rfl⟩ := hbody y s hy
      simp only [hy, bind, Except.bind] at h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hq
      · exact forIn_yield_ok hbody h x hx

/-- **The entry ABI check of `lowerFunctions`**: every slow entry has no raw parameter and no raw
result under the tables of the compile. -/
theorem lowerFunctions_entryAbi {F : Fir.Program} {l : Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : NatCells.lowerFunctions F l arrL W consumed slow n = .ok fs) :
    ∀ op ∈ Rt.NatCells.natPrims, ∀ g, slow.entry op = some g →
      ((NatCells.lowerTables F l arrL W consumed slow).paramWidths g 0).all (·.isNone) = true ∧
      ((NatCells.lowerTables F l arrL W consumed slow).retWidth g).isNone = true := by
  unfold NatCells.lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  repeat (split at h <;> first
    | (simp [throw, throwThe, MonadExceptOf.throw] at h; done)
    | (cases h; done)
    | skip)
  rename_i hfor
  refine forIn_yield_ok (Q := fun op => ∀ g, slow.entry op = some g → _ ∧ _) ?_ hfor
  intro op s hs
  split at hs
  · next g hg =>
    split at hs
    · next hc =>
      simp only [Except.ok.injEq] at hs
      refine ⟨fun g' hg' => ?_, hs.symm⟩
      rw [hg] at hg'
      cases hg'
      simp only [Bool.and_eq_true] at hc
      exact hc
    · simp [throw, throwThe, MonadExceptOf.throw] at hs
  · next hg =>
    simp only [Except.ok.injEq] at hs
    exact ⟨fun g' hg' => absurd hg' (hg g'), hs.symm⟩

/-- **The entry ABI of an admitted cells compile.** -/
theorem CellsAdmission.entryAbi {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat}
    {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {op : Lam.Prim} (hop : op ∈ Rt.NatCells.natPrims) {g : Nat} (hg : slow.entry op = some g) :
    ((cellsTablesOf F P pairs slow).paramWidths g 0).all (·.isNone) = true ∧
      ((cellsTablesOf F P pairs slow).retWidth g).isNone = true :=
  lowerFunctions_entryAbi adm.lowering op hop g hg

end IxCC.Cfg.Rc.Proof.Array.Cells
