import IxCC.Cfg.Rc.Proof.Array.CellsStage
import IxCC.Cfg.Rc.Proof.Array.CellsLibraryTransfer

/-! # The library functions of the cells stage (`cellsStage_library`)

A library function of the stage (`R.slow.library f = true`) holds the blocks `libraryStops raw`
of `functionRaw'` under `libraryTables R` (`cellsStage_source`). Its layout is `LoweredLibCells`
under `funTables R f` (`functionCells'_funLayout`), and every Cfg block has a `CellsLibCursor` at
its head. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array (ListLayout)

/-- **A library function of the stage is laid out by `LoweredLibCells`**, under the tables
`funTables R f` it was lowered with, with a library cursor at the head of every block. -/
theorem cellsStage_library {R : Rt.NatCells.CellTables} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {rs : List (Fir.FunId × String)} {functions : List Lir.Func}
    {ll : ListLayout}
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) (library : R.slow.library f = true) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsStage R P pairs rs main ll).funcs[f]? = some function ∧
      LoweredLibCells (funTables R f) f fd function starts ∧
      ∀ {i : Nat} {block : Cfg.Block}, fd.blocks[i]? = some block →
        ∃ offset, starts.get? i = some offset ∧
          ∀ (sourceEnv : Own.Env) (targetEnv : Lir.Env),
            CellsLibCursor (funTables R f) (consumed P pairs) (cellsStage R P pairs rs main ll)
              { fn := f, blk := i, rest := block.body, env := sourceEnv }
              { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨fd, params, raw, hfd, hraw, lookup⟩ :=
    cellsStage_source (rs := rs) (ll := ll) hfn main hf
  obtain ⟨starts, ⟨-, layout⟩ | ⟨user, -⟩⟩ := functionCells'_funLayout hraw s!"f{f}" .internal
  · refine ⟨fd, _, starts, hfd, lookup, layout, fun {i block} hblock => ?_⟩
    obtain ⟨offset, -, -, -, start, -⟩ := layout.chunk hblock
    exact ⟨offset, start, fun sourceEnv targetEnv =>
      CellsLibCursor.head hfd lookup layout hblock start sourceEnv targetEnv⟩
  · rw [library] at user
    cases user

/-! ## The stage before the library stops -/

/-- The function `f` of `C` as `functionRaw'` under `funTables R f` lays it out, with its raw
blocks: `cellsRawSource` before the library's overflow stops become heap stops. -/
def cellsRawSourceRaw (R : Rt.NatCells.CellTables) (C : Cfg.Program) (f : Nat) : Lir.Func :=
  match C.fun? f with
  | none => default
  | some fd => match Rt.NatCells.functionRaw' (funTables R f) f fd with
    | .error _ => default
    | .ok (params, raw) =>
      { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal }

/-- The stage with every source function holding the raw blocks of `functionRaw'` under
`funTables R f`: no overflow stop of a library function turned into a heap stop. -/
abbrev cellsStageRaw (R : Rt.NatCells.CellTables) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (rs : List (Fir.FunId × String)) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  cellsSourceStage P pairs rs (cellsRawSourceRaw R (consumed P pairs)) main ll

/-- The library functions among the `n` source functions. -/
def cellsLib (R : Rt.NatCells.CellTables) (n g : Nat) : Bool :=
  decide (g < n) && R.slow.library g

theorem libStopFunc_default : libStopFunc default = default := by
  change libStopFunc ⟨"", [], 0, #[], .internal⟩ = ⟨"", [], 0, #[], .internal⟩
  simp [libStopFunc]

theorem cellsRawSource_libStop (R : Rt.NatCells.CellTables) (C : Cfg.Program) (f : Nat) :
    cellsRawSource R C f =
      if R.slow.library f then libStopFunc (cellsRawSourceRaw R C f) else cellsRawSourceRaw R C f := by
  cases hfd : C.fun? f with
  | none =>
    simp only [cellsRawSource, cellsRawSourceRaw, hfd, libStopFunc_default]
    split <;> rfl
  | some fd =>
    cases hraw : Rt.NatCells.functionRaw' (funTables R f) f fd with
    | error e =>
      simp only [cellsRawSource, cellsRawSourceRaw, hfd, hraw, libStopFunc_default]
      split <;> rfl
    | ok pr =>
      obtain ⟨params, raw⟩ := pr
      simp only [cellsRawSource, cellsRawSourceRaw, hfd, hraw]
      exact funBlocks_func R f
        { name := s!"f{f}", params, results := 1, blocks := #[], conv := .internal } raw

/-- **The stage is `cellsStageRaw` with the library's overflow stops made heap stops**: the
relation holds between the two unpruned, unsplit programs (pruning and the edge split act on the
stage afterwards, in `cells_inlined_eval_sim`). -/
theorem cellsStage_libStopped (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (rs : List (Fir.FunId × String)) (main : Nat)
    (ll : ListLayout := {}) :
    LibStopped (cellsStageRaw R P pairs rs main ll) (cellsStage R P pairs rs main ll)
      (cellsLib R P.base.size) where
  main := rfl
  funcs g := by
    rw [cellsStage, cellsSourceStage_get, cellsSourceStage_get]
    split
    · next hg => simp [cellsLib, hg, cellsRawSource_libStop]
    · next hg =>
      cases (cellsRuntimeFunctions (layoutOf P) (consumed P pairs) rs ll)[g - P.base.size]? <;>
        simp [cellsLib, hg]

section
variable {R : Rt.NatCells.CellTables} {P : Program} {pairs : List (Nat × Cfg.Fun)}
  {rs : List (Fir.FunId × String)} {functions : List Lir.Func} {ll : ListLayout}

/-- **Every source function of `cellsStageRaw` is laid out by `functionRaw'` under
`funTables R f`** (`LoweredCells`), library functions included, with a cursor at the head of
every block. -/
theorem cellsStageRaw_cursor
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsStageRaw R P pairs rs main ll).funcs[f]? = some function ∧
      LoweredCells (funTables R f) f fd function starts ∧
      ∀ {i : Nat} {block : Cfg.Block}, fd.blocks[i]? = some block →
        ∃ offset, starts.get? i = some offset ∧
          ∀ (sourceEnv : Own.Env) (targetEnv : Lir.Env),
            CellsCursor (funTables R f) (consumed P pairs) (cellsStageRaw R P pairs rs main ll)
              { fn := f, blk := i, rest := block.body, env := sourceEnv }
              { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨fd, F, hfd, hfunction, -⟩ :=
    (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  have lookup : (cellsStageRaw R P pairs rs main ll).funcs[f]? =
      some { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal } := by
    rw [cellsStageRaw, cellsSourceStage_get, ite_eq_left hf]
    simp [cellsRawSourceRaw, hfd, hraw]
  obtain ⟨starts, layout, hung⟩ := functionCells'_lowered_unguarded hraw s!"f{f}" .internal
  refine ⟨fd, _, starts, hfd, lookup, layout, fun {i block} hblock => ?_⟩
  obtain ⟨offset, -, -, -, ⟨eoff, start, _, rfl | ⟨rfl, _, _, hlg⟩⟩, -⟩ := layout.chunk hblock
  · exact ⟨offset, start, fun sourceEnv targetEnv =>
      CellsCursor.head hfd lookup layout hblock start (fun hi => by subst hi; exact hung.2 fd block hblock)
        sourceEnv targetEnv⟩
  · exact False.elim (hung.2 fd block hblock hlg)

theorem cellsStageRaw_unguarded
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsStageRaw R P pairs rs main ll).funcs[f]? = some function ∧
      LoweredCells (funTables R f) f fd function starts ∧
      LoweredCells.Unguarded function starts := by
  obtain ⟨fd, F, hfd, hfunction, -⟩ :=
    (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  have lookup : (cellsStageRaw R P pairs rs main ll).funcs[f]? =
      some { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal } := by
    rw [cellsStageRaw, cellsSourceStage_get, ite_eq_left hf]
    simp [cellsRawSourceRaw, hfd, hraw]
  obtain ⟨starts, layout, hung⟩ := functionCells'_lowered_unguarded hraw s!"f{f}" .internal
  exact ⟨fd, _, starts, hfd, lookup, layout, hung⟩

end

theorem cellsStageRaw_arrRuntimeFuncs (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (rs : List (Fir.FunId × String)) (main : Nat)
    (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs (layoutOf P) (cellsStageRaw R P pairs rs main ll) :=
  cellsSourceStage_arrRuntimeFuncs P pairs rs _ main ll

/-! ## The `PtrEq`-instrumented raw stage (for library simulation) -/

/-- `cellsPtrEqSource` before `libraryStops` is applied to library functions. -/
def cellsPtrEqSourceRaw (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (f : Nat) : Lir.Func :=
  PtrEq.instrumentAtBase (layoutOf P) (cellsPtrEqPlan F P borrows slow)
    (cellsPtrEqBase F P pairs slow f) f
    (cellsRawSourceRaw (cellsTablesOf F P pairs slow) (consumed P pairs) f)

/-- `cellsPtrEqStage` before `libraryStops` is applied to library functions. -/
abbrev cellsPtrEqStageRaw (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow)
    (rs : List (Fir.FunId × String)) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  cellsSourceStage P pairs rs (cellsPtrEqSourceRaw F P pairs borrows slow) main ll

theorem cellsPtrEqSource_libStop (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (f : Nat) :
    cellsPtrEqSource F P pairs borrows slow f =
      if (cellsTablesOf F P pairs slow).slow.library f then
        libStopFunc (cellsPtrEqSourceRaw F P pairs borrows slow f)
      else cellsPtrEqSourceRaw F P pairs borrows slow f := by
  cases hlib : (cellsTablesOf F P pairs slow).slow.library f with
  | true =>
    have hnone := cellsPtrEqPlan_library_none (pairs := pairs) (borrows := borrows) hlib
    simp only [cellsPtrEqSource, cellsPtrEqSourceRaw, PtrEq.instrumentAtBase, hnone, ↓reduceIte]
    simpa [hlib] using cellsRawSource_libStop (cellsTablesOf F P pairs slow) (consumed P pairs) f
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, cellsPtrEqSource, cellsPtrEqSourceRaw]
    have hraw := cellsRawSource_libStop (cellsTablesOf F P pairs slow) (consumed P pairs) f
    simp only [hlib, Bool.false_eq_true, ↓reduceIte] at hraw
    rw [hraw]

/-- Generic `LibStopped` for two `cellsSourceStage` programs whose source functions agree up to
`libStopFunc` on `lib`. Polymorphic in `srcRaw`/`src` so the kernel never unfolds them. -/
theorem cellsSourceStage_libStopped (P : Program) (pairs : List (Nat × Cfg.Fun))
    (rs : List (Fir.FunId × String)) (srcRaw src : Nat → Lir.Func) (main : Nat)
    (ll : ListLayout := {}) (lib : Nat → Bool)
    (hsrc : ∀ g, g < P.base.size → src g = if lib g then libStopFunc (srcRaw g) else srcRaw g)
    (hlibOut : ∀ g, ¬ g < P.base.size → lib g = false) :
    LibStopped (cellsSourceStage P pairs rs srcRaw main ll)
      (cellsSourceStage P pairs rs src main ll) lib where
  main := by
    change (cellsRawProgram (layoutOf P) (consumed P pairs) rs ((List.range P.base.size).map src)
      main ll).main =
      (cellsRawProgram (layoutOf P) (consumed P pairs) rs ((List.range P.base.size).map srcRaw)
        main ll).main
    rw [cellsRawProgram_main, cellsRawProgram_main]
  funcs g := by
    rw [cellsSourceStage_get, cellsSourceStage_get]
    by_cases hg : g < P.base.size
    · rw [ite_eq_left hg, ite_eq_left hg, hsrc g hg]
      cases lib g <;> rfl
    · rw [ite_eq_right hg, ite_eq_right hg, hlibOut g hg]
      cases (cellsRuntimeFunctions (layoutOf P) (consumed P pairs) rs ll)[g - P.base.size]? <;> rfl

/-- **`cellsPtrEqStage` is `cellsPtrEqStageRaw` with the library's overflow stops made heap stops.** -/
theorem cellsPtrEqStage_libStopped (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow)
    (rs : List (Fir.FunId × String)) (main : Nat) (ll : ListLayout := {}) :
    LibStopped (cellsPtrEqStageRaw F P pairs borrows slow rs main ll)
      (cellsPtrEqStage F P pairs borrows slow rs main ll)
      (cellsLib (cellsTablesOf F P pairs slow) P.base.size) :=
  cellsSourceStage_libStopped P pairs rs
    (cellsPtrEqSourceRaw F P pairs borrows slow)
    (cellsPtrEqSource F P pairs borrows slow) main ll
    (cellsLib (cellsTablesOf F P pairs slow) P.base.size)
    (fun g hg => by
      simpa [cellsLib, hg] using cellsPtrEqSource_libStop F P pairs borrows slow g)
    (fun g hg => by simp [cellsLib, hg])

/-- **Every library function of `cellsPtrEqStageRaw` is laid out by `LoweredCells` and `Unguarded`.** -/
theorem cellsPtrEqStageRaw_lib {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {functions : List Lir.Func} {ll : ListLayout}
    (hfn : Rt.NatCells.functions (cellsTablesOf F P pairs slow) (consumed P pairs)
      (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size)
    (hlib : (cellsTablesOf F P pairs slow).slow.library f = true) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsPtrEqStageRaw F P pairs borrows slow rs main ll).funcs[f]? = some function ∧
      LoweredCells (funTables (cellsTablesOf F P pairs slow) f) f fd function starts ∧
      LoweredCells.Unguarded function starts := by
  obtain ⟨fd, F0, hfd, hfunction, -⟩ :=
    (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  have hnone := cellsPtrEqPlan_library_none (pairs := pairs) (borrows := borrows) hlib
  have lookup : (cellsPtrEqStageRaw F P pairs borrows slow rs main ll).funcs[f]? =
      some { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal } := by
    rw [cellsPtrEqStageRaw, cellsSourceStage_get, ite_eq_left hf]
    simp [cellsPtrEqSourceRaw, PtrEq.instrumentAtBase, hnone, cellsRawSourceRaw, hfd, hraw]
  obtain ⟨starts, layout, hung⟩ := functionCells'_lowered_unguarded hraw s!"f{f}" .internal
  exact ⟨fd, _, starts, hfd, lookup, layout, hung⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
