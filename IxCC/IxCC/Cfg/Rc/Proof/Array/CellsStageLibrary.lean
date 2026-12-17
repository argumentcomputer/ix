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
  obtain ⟨starts, layout⟩ := functionCells'_lowered hraw s!"f{f}" .internal
  refine ⟨fd, _, starts, hfd, lookup, layout, fun {i block} hblock => ?_⟩
  obtain ⟨offset, -, -, -, start, -⟩ := layout.chunk hblock
  exact ⟨offset, start, fun sourceEnv targetEnv =>
    CellsCursor.head hfd lookup layout hblock start sourceEnv targetEnv⟩

end

theorem cellsStageRaw_arrRuntimeFuncs (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (rs : List (Fir.FunId × String)) (main : Nat)
    (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs (layoutOf P) (cellsStageRaw R P pairs rs main ll) :=
  cellsSourceStage_arrRuntimeFuncs P pairs rs _ main ll

end IxCC.Cfg.Rc.Proof.Array.Cells
