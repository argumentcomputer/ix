import IxCC.Cfg.Rc.Proof.NatCells.Library
import IxCC.Cfg.Rc.ArrayInline

/-! # The library refusals on a real compile

What a successful `ArrayInline.lowerNative` at `natCells := true` gives: the scoped gate and
`libraryRefusal` passed (`lowerNative_libraryRefusal`), hence `LibraryOk` and the numbering
below `F.size` that closure under calls needs (`lowerNative_libraryOk`); and what a successful
`NatCells.lowerFunctions` gives: the functions lowered through `Rt.NatCells.functions` under
`lowerTables`, whose library is `libSet` and whose entries are the given ones
(`lowerFunctions_spec`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.NatCells

/-- The tables `lowerFunctions` lowers with: the cell tables over `cellsLayout W arrL`, the slow
entries of `slow` with the library `libSet F slow`, the increment wrapper and the packed `w64`
`ensureUnique` wrapper. -/
def lowerTables (F : Fir.Program) (l : Native.Layout) (arrL : Raw.ArrLayout)
    (W : WordDefs.WordDefs) (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) :
    Rt.NatCells.CellTables :=
  cellTables l (cellsLayout W arrL) consumed
    { slow with
      library := (reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
      inc := some l.incWrapper
      dec := some l.decWrapper
      freeLeaf := some (ArrayNative.freeLeafId l)
      unique := some (ArrayUniq.ensureUniqId l (.packed .w64)) }
    (boundedRegs arrL F) (boundedRegs63 arrL F)

theorem lowerTables_library (F : Fir.Program) (l : Native.Layout) (arrL : Raw.ArrLayout)
    (W : WordDefs.WordDefs) (consumed : Cfg.Program) (slow : Rt.NatCells.NatSlow) :
    (lowerTables F l arrL W consumed slow).slow.library = (libSet F slow).contains ∧
      (lowerTables F l arrL W consumed slow).slow.entry = slow.entry :=
  ⟨rfl, rfl⟩

/-- **What `lowerFunctions` checks and lowers.** -/
theorem lowerFunctions_spec {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    WordDefs.checkWordDefs consumed l arrL W = true ∧
    wordBoxingRefusal F (lowerTables F l arrL W consumed slow).toRawTables (cellsLayout W arrL) W
      consumed n = none ∧
    Rt.NatCells.functions (lowerTables F l arrL W consumed slow) consumed (List.range n) =
      .ok fs := by
  unfold lowerFunctions at h
  simp only [bind, Except.bind, pure, Except.pure] at h
  refine ⟨?_, ?_, ?_⟩
  · cases hc : WordDefs.checkWordDefs consumed l arrL W
    · exfalso
      simp only [hc, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all
    · rfl
  · cases hr : wordBoxingRefusal F (lowerTables F l arrL W consumed slow).toRawTables
      (cellsLayout W arrL) W consumed n with
    | none => rfl
    | some why =>
      exfalso
      simp only [lowerTables] at hr
      simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all
  · cases hf : Rt.NatCells.functions (lowerTables F l arrL W consumed slow) consumed
      (List.range n) with
    | error e =>
      exfalso
      simp only [lowerTables] at hf
      simp only [hf, Except.mapError, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all
    | ok fs' =>
      simp only [lowerTables] at hf
      simp only [hf, Except.mapError, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all

/-- **A cells compile passed the descent check**: the library reached from the slow entries is
accepted by `Fir.Descent.check` under the certificate `Fir.Descent.produce` builds for it. -/
theorem descent_of_lowerFunctions {F : Fir.Program} {l : Native.Layout} {arrL : Raw.ArrLayout}
    {W : WordDefs.WordDefs} {consumed : Cfg.Program} {slow : Rt.NatCells.NatSlow} {n : Nat}
    {fs : List Lir.Func} (h : lowerFunctions F l arrL W consumed slow n = .ok fs) :
    Fir.Descent.check F (descentLib F slow) (Fir.Descent.produce F (descentLib F slow)) = true := by
  have hr : libraryDescentRefusal F slow = none := by
    unfold lowerFunctions at h
    simp only [bind, Except.bind, pure, Except.pure] at h
    cases hr : libraryDescentRefusal F slow with
    | none => rfl
    | some why =>
      exfalso
      simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all
  unfold libraryDescentRefusal at hr
  simp only at hr
  split at hr
  · assumption
  · cases hr

/-- **A cells compile passed the library refusals**: a successful `lowerNative` at
`natCells := true` passed the scoped gate and `libraryRefusal` over the layout and word-defined
registers it lowers with. -/
theorem lowerNative_libraryRefusal {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow}
    {Lw : Rt.Lowered}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok Lw) :
    checkScopedProgramN true F bodies P borrows uniqs = true ∧
    libraryRefusal F (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F)) slow = none := by
  unfold ArrayInline.lowerNative at h
  simp only [bind, Except.bind, pure, Except.pure, ↓reduceIte] at h
  constructor
  · cases hc : checkScopedProgramN true F bodies P borrows uniqs
    · simp [hc, throw, throwThe, MonadExceptOf.throw] at h
    · rfl
  · cases hr : libraryRefusal F (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F)) slow with
    | none => rfl
    | some why =>
      exfalso
      simp only [hr, throw, throwThe, MonadExceptOf.throw] at h
      repeat' split at h
      all_goals simp_all

/-- The scoped gate numbers every function below `F.size`. -/
theorem scoped_dense {nc : Bool} {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    (h : checkScopedProgramN nc F bodies P borrows uniqs = true) :
    ∀ f fd, F.fun? f = some fd → f < F.size := by
  intro f fd hfd
  simp only [checkScopedProgramN, sourceDense, Bool.and_eq_true] at h
  exact of_decide_eq_true ((List.all_eq_true.mp h.2) (f, fd) (Src.NatMap.mem_toList hfd))

/-- **The library facts of a cells compile**: `LibraryOk` over the layout and word-defined
registers `lowerNative` lowers with, and the library and the program's side closed under
calls. -/
theorem lowerNative_libraryOk {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : Rt.Rc.Array.ListLayout} {slow : Rt.NatCells.NatSlow}
    {Lw : Rt.Lowered}
    (h : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok Lw) :
    LibraryOk F (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F)) slow ∧
    Closed F (libSet F slow) ∧ Closed F (userSet F slow) := by
  obtain ⟨hs, hr⟩ := lowerNative_libraryRefusal h
  exact ⟨libraryRefusal_sound hr, libSet_closed (scoped_dense hs) slow,
    userSet_closed (scoped_dense hs) slow⟩

end IxCC.Cfg.Rc.NatCells
