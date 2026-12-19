import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel

/-! # The layout of a library function's cell lowering (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`Rt.NatCells.function` lowers a library function (`R.slow.library f`) with `functionRaw'` under
`libraryTables R` and then maps its blocks by `libStopBlock` (`funBlocks`). `LoweredCells`
describes the blocks before that map; `LoweredLibCells` describes them after it: each Cfg block's
chunk `C` is held with its blocks mapped by `PBlock.libStop`, while the lowering run and `Ext C`
still speak of `C` itself (`LoweredCells.libraryStops`, `functionCells'_loweredLib`,
`functionCells'_funLayout`). `CellsLibCursor` is the matching lowering position.

Inside a library function the `false` return of `Rt.NatCells.instrRaw` (the code was closed with
`fail natOverflow`, `instrCells_false`) is not excluded: the rewritten block stops with `.heap`
(`libClose_heap`, `libClose_failsHeap`), the only stop the cells simulation allows.
`CellsLibCursor.cons` unpacks the next instruction into the advanced cursor or that stop. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Rt IxCC.Rt.Proof
open IxCC.Lir (Word VReg)
open IxCC.Rt.Lower
open IxCC.Src (NatMap)

/-! ## The layout -/

/-- **What a library function's cell lowering lays out**: `LoweredCells` with each chunk `C`
held up to `PBlock.libStop`. -/
structure LoweredLibCells (R : Rt.NatCells.CellTables) (f : Fir.FunId) (fd : Cfg.Fun)
    (F : Lir.Func) (starts : NatMap Nat) : Prop where
  edges : ∀ {i : Nat} {b : Cfg.Block} {e : Cfg.Edge}, fd.blocks[i]? = some b → e ∈ b.term.edges →
    e.back = decide (e.target ≤ i)
  chunk : ∀ {i : Nat} {b : Cfg.Block}, fd.blocks[i]? = some b → ∃ off C fr stF,
    starts.get? i = some off ∧ Holds f F off starts (C.map PBlock.libStop) ∧ supOf fd ≤ fr ∧
    (Rt.NatCells.blockCodeRaw f R (useCounts fd) i b).run (openSt fr (headParams fd i b)) =
      .ok ((), stF) ∧
    Ext C stF ∧ ¬ Open stF
  mono : ∀ {i j oi oj : Nat}, starts.get? i = some oi → starts.get? j = some oj → i ≤ j → oi ≤ oj
  head : ∀ {i : Nat} {b : Cfg.Block} {oi : Nat}, fd.blocks[i]? = some b → starts.get? i = some oi →
    ∃ tb, F.blocks[oi]? = some tb ∧ tb.params = headParams fd i b
  entry : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 → ∃ o0, starts.get? 0 = some o0 ∧
    ((mergedOf fd = true ∧ o0 = 0 ∧ F.params = b0.params.map (·.1)) ∨
     (mergedOf fd = false ∧
      F.blocks[0]? = some { term := .jump { target := o0, args := F.params.map .v } } ∧
      0 < o0 ∧ F.params.Nodup ∧ (∀ p ∈ F.params, supOf fd ≤ p) ∧
      F.params.length = b0.params.length))

theorem libStopBlock_params (b : Lir.Block) : (libStopBlock b).params = b.params := by
  unfold libStopBlock
  split <;> rfl

/-- **The layout survives `libraryStops`**: a function laid out as `LoweredCells` describes, with
its blocks mapped by `libStopBlock`, is laid out as `LoweredLibCells` describes. -/
theorem LoweredCells.libraryStops {R : Rt.NatCells.CellTables} {f : Fir.FunId} {fd : Cfg.Fun}
    {starts : NatMap Nat} (G : Lir.Func) {raw : List Lir.Block}
    (hL : LoweredCells R f fd { G with blocks := raw.toArray } starts)
    (hung : LoweredCells.Unguarded { G with blocks := raw.toArray } starts) :
    LoweredLibCells R f fd { G with blocks := (Rt.NatCells.libraryStops raw).toArray } starts where
  edges := hL.edges
  chunk hb := by
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, _, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, _⟩ := hL.chunk hb
    · exact ⟨off, C, fr, stF, hoff, holds_libraryStops hH, hfr, hrun, hext, hno⟩
    · exact False.elim (hung.2 fd _ hb hlg)
  mono := hL.mono
  head hb hoi := by
    rcases hL.head hb hoi with ⟨tb, htb, hp⟩ | ⟨rfl, _, hlg, _⟩
    · refine ⟨libStopBlock tb, ?_, (libStopBlock_params tb).trans hp⟩
      simp only [List.getElem?_toArray] at htb ⊢
      rw [libraryStops_getElem?, htb]
      rfl
    · exact False.elim (hung.2 fd _ hb hlg)
  entry hb0 := by
    obtain ⟨o0, ho0, h⟩ := hL.entry hb0
    refine ⟨o0, ho0, ?_⟩
    rcases h with h | ⟨h1, h2, h3⟩ | ⟨pa, pb, hbr, h3 | h4⟩ | hlg
    · exact .inl h
    · refine .inr ⟨h1, ?_, h3⟩
      simp only [List.getElem?_toArray] at h2 ⊢
      rw [libraryStops_getElem?, h2]
      rfl
    · exact False.elim (hung.1 pa pb (by rw [ho0, h3.2.1]; decide) hbr)
    · exact False.elim (hung.1 pa pb (by rw [ho0]; intro h; cases h; have := h4.2.2.1; omega) hbr)
    · exact False.elim (hung.2 fd _ hb0 hlg)

/-- **`functionRaw'` followed by `libraryStops` lays its function out as `LoweredLibCells`
says.** -/
theorem functionCells'_loweredLib {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : Rt.NatCells.functionRaw' R f fd = .ok (params, raw)) (name : String) (conv : Lir.Conv) :
    ∃ starts, LoweredLibCells R f fd
      { name, params, results := 1, blocks := (Rt.NatCells.libraryStops raw).toArray, conv }
      starts := by
  obtain ⟨starts, hL, hung⟩ := functionCells'_lowered_unguarded h name conv
  exact ⟨starts,
    LoweredCells.libraryStops { name, params, results := 1, blocks := raw.toArray, conv } hL hung⟩

/-- **The layout of `f`'s unpruned blocks `funBlocks R f raw`**: `LoweredLibCells` for a library
function, `LoweredCells` otherwise, both under the tables `funTables R f` it was lowered with. -/
theorem functionCells'_funLayout {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {params : List Nat} {raw : List Lir.Block}
    (h : Rt.NatCells.functionRaw' (funTables R f) f fd = .ok (params, raw)) (name : String)
    (conv : Lir.Conv) :
    ∃ starts,
      (R.slow.library f = true ∧ LoweredLibCells (funTables R f) f fd
        { name, params, results := 1, blocks := (funBlocks R f raw).toArray, conv } starts) ∨
      (R.slow.library f = false ∧ LoweredCells (funTables R f) f fd
        { name, params, results := 1, blocks := (funBlocks R f raw).toArray, conv } starts) := by
  cases hl : R.slow.library f with
  | true =>
    obtain ⟨starts, hL⟩ := functionCells'_loweredLib h name conv
    refine ⟨starts, .inl ⟨rfl, ?_⟩⟩
    simpa only [funBlocks, hl, ↓reduceIte] using hL
  | false =>
    obtain ⟨starts, hL⟩ := functionCells'_lowered h name conv
    refine ⟨starts, .inr ⟨rfl, ?_⟩⟩
    simpa only [funBlocks, hl, Bool.false_eq_true, ↓reduceIte] using hL

/-! ## The library's overflow stop -/

/-- **A block closed with `fail natOverflow` stops a library function with `.heap`**: at the end
of the body of the block `closeSt s (.fail .natOverflow)` finished, the rewritten function's
next step is the heap stop. -/
theorem libClose_heap {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts (C.map PBlock.libStop)) {s : St}
    (hC : Ext C (closeSt s (.fail .natOverflow))) (mem : X86.Memory) (ctx : Word) (ρ : Lir.Env)
    (rest : List Lir.Frame) :
    Lir.semStep lp (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρ rest) = .fail .heap := by
  have hb : C[s.cur]? = some ⟨s.params, s.acc.reverse, .fail .natOverflow, false⟩ :=
    hC.done (NatMap.get?_insert_self s.done s.cur _)
  have hm : (C.map PBlock.libStop)[s.cur]? =
      some ⟨s.params, s.acc.reverse, .fail .heap, false⟩ := by
    rw [List.getElem?_map, hb]
    rfl
  obtain ⟨lb, hres, hlb⟩ := hH hm
  obtain ⟨-, hbody, hterm⟩ := resolveBlock_ok hres
  simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at hterm
  have hpos : s.acc.length = lb.body.size := by
    rw [← Array.length_toList, hbody, List.length_reverse]
  exact Lir.semStep_fail.mpr (Lir.fail_at hF hlb hpos hterm.symm)

/-- `libClose_heap` as the cells simulation's stop. -/
theorem libClose_failsHeap {f : Fir.FunId} {lp : Lir.Program} {fn : Nat} {F : Lir.Func}
    {off : Nat} {starts : NatMap Nat} {C : List PBlock} (hF : lp.funcs[fn]? = some F)
    (hH : Holds f F off starts (C.map PBlock.libStop)) {s : St}
    (hC : Ext C (closeSt s (.fail .natOverflow))) (mem : X86.Memory) (ctx : Word) (ρ : Lir.Env)
    (rest : List Lir.Frame) :
    FailsHeap lp (Lir.atState mem ctx fn (off + s.cur) s.acc.length ρ rest) :=
  ⟨0, _, .refl _, libClose_heap hF hH hC mem ctx ρ rest⟩

/-! ## Lowering positions -/

/-- A cell-lowering position inside a library function: `CellsCursor` over `LoweredLibCells`, its
chunk held up to `PBlock.libStop`. -/
def CellsLibCursor (R : Rt.NatCells.CellTables) (P : Cfg.Program) (lp : Lir.Program)
    (source : Cfg.Frame) (target : Lir.Frame) : Prop :=
  ∃ (fd : Cfg.Fun) (block : Cfg.Block) (function : Lir.Func)
    (starts : NatMap Nat) (off : Nat) (chunk : List PBlock) (state final : St),
    P.fun? source.fn = some fd ∧ fd.blocks[source.blk]? = some block ∧
    lp.funcs[source.fn]? = some function ∧ LoweredLibCells R source.fn fd function starts ∧
    starts.get? source.blk = some off ∧
    Holds source.fn function off starts (chunk.map PBlock.libStop) ∧
    (restActCells source.fn R (useCounts fd) source.blk block source.rest).run state =
      .ok ((), final) ∧
    Ext chunk final ∧ Labels state ∧ Open state ∧ supOf fd ≤ state.fresh ∧
    (∃ pre, pre ++ source.rest = block.body) ∧
    target.fn = source.fn ∧ target.label = off + state.cur ∧ target.pos = state.acc.length

theorem CellsLibCursor.withEnvs {R : Rt.NatCells.CellTables} {P : Cfg.Program}
    {lp : Lir.Program} {source : Cfg.Frame} {target : Lir.Frame}
    (cursor : CellsLibCursor R P lp source target)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) (destinations : List Nat) :
    CellsLibCursor R P lp { source with env := sourceEnv }
      { target with env := targetEnv, dsts := destinations } := cursor

theorem CellsLibCursor.head {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {f i offset : Nat} {fd : Cfg.Fun} {block : Cfg.Block}
    {function : Lir.Func} {starts : NatMap Nat}
    (sourceLookup : P.fun? f = some fd) (targetLookup : lp.funcs[f]? = some function)
    (layout : LoweredLibCells R f fd function starts)
    (blockLookup : fd.blocks[i]? = some block) (start : starts.get? i = some offset)
    (sourceEnv : Own.Env) (targetEnv : Lir.Env) :
    CellsLibCursor R P lp { fn := f, blk := i, rest := block.body, env := sourceEnv }
      { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨off, chunk, fresh, final, hoff, held, supply, lowering, extension, _⟩ :=
    layout.chunk blockLookup
  rw [start] at hoff
  cases hoff
  refine ⟨fd, block, function, starts, offset, chunk, openSt fresh (headParams fd i block), final,
    sourceLookup, blockLookup, targetLookup, layout, start, held, ?_, extension,
    labels_openSt _ _, open_openSt _ _, supply, ⟨[], rfl⟩, rfl, ?_, ?_⟩
  · rw [restCells_body]
    exact lowering
  · simp [openSt]
  · simp [openSt]

/-- **The next instruction at a library cursor**: its lowering either returns `true` and the
cursor moves past it, or returns `false` (it closed its block with `fail natOverflow`) and the
target, once at the closed block's end, stops with `.heap`. -/
theorem CellsLibCursor.cons {R : Rt.NatCells.CellTables} {P : Cfg.Program} {lp : Lir.Program}
    {source : Cfg.Frame} {target : Lir.Frame} {i : Cfg.Instr} {is : List Cfg.Instr}
    (cursor : CellsLibCursor R P lp source target) (hrest : source.rest = i :: is)
    (hfused : ∀ {fd : Cfg.Fun} {block : Cfg.Block}, P.fun? source.fn = some fd →
      fd.blocks[source.blk]? = some block →
      (fusable R.base (useCounts fd) block).isSome = true → is ≠ []) :
    ∃ (off : Nat) (state st₁ : St) (b₁ : Bool),
      Labels state ∧ Open state ∧ target.fn = source.fn ∧ target.label = off + state.cur ∧
      target.pos = state.acc.length ∧
      (Rt.NatCells.instrRaw source.fn R i).run state = .ok (b₁, st₁) ∧
      ((b₁ = true ∧ Grows state st₁ ∧
        CellsLibCursor R P lp { source with rest := is }
          { target with label := off + st₁.cur, pos := st₁.acc.length }) ∨
       (b₁ = false ∧ ∃ s, Grows state s ∧ Labels s ∧ Open s ∧
        ∀ (mem : X86.Memory) (ctx : Word) (ρ : Lir.Env) (rest : List Lir.Frame),
          FailsHeap lp (Lir.atState mem ctx source.fn (off + s.cur) s.acc.length ρ rest))) := by
  obtain ⟨fd, block, function, starts, off, chunk, state, final, hfd, hblock, hfun, layout,
    hoff, held, hrun, hext, hl, ho, hsup, ⟨pre, hpre⟩, hfn, hlabel, hpos⟩ := cursor
  rw [hrest] at hrun hpre
  obtain ⟨b₁, st₁, hi, hk⟩ := restCells_cons hrun (hfused hfd hblock)
  refine ⟨off, state, st₁, b₁, hl, ho, hfn, hlabel, hpos, hi, ?_⟩
  rcases hk with ⟨rfl, hk⟩ | ⟨rfl, rfl⟩
  · obtain ⟨hg, hl₁, ho₁⟩ := mono_instrCells hi hl ho
    exact .inl ⟨rfl, hg, fd, block, function, starts, off, chunk, st₁, final, hfd, hblock, hfun,
      layout, hoff, held, hk, hext, hl₁, ho₁, Nat.le_trans hsup hg.fresh,
      ⟨pre ++ [i], by simpa using hpre⟩, hfn, rfl, rfl⟩
  · obtain ⟨s, hg, hls, hos, rfl⟩ := instrCells_false hi hl ho
    exact .inr ⟨rfl, s, hg, hls, hos, fun mem ctx ρ rest =>
      libClose_failsHeap hfun held hext mem ctx ρ rest⟩

end IxCC.Cfg.Rc.Proof.Array.Cells
