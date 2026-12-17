import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.Recheck.Rc.Proof.CellsReplayParts
import IxCC.Rt.Rc.Proof.LayListRc

/-! # Counted-Cells Soundness Bridge for `X86.Exe.Bytes.layList` (`IxCC.Rt.Rc.Proof.LayListCells`)

Bridges the standard-input shell's cell builder (`X86.Exe.Bytes.layList`) into the certified
counted-cells runtime semantics (`Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim`) through
the entry wrappers of `Recheck.RcReplay.wrapCellsBytesProgram`:

1. **Program extension (`wrapCellsBytesProgram_progSim`)**: demoting root 0's `NatCells` wrapper
   `wrapFn` to `.internal` and appending `cellsBytesArrEntry` or `cellsBytesListEntry` at
   `entryFn = funcs.size` preserves `Lir.eval` identically for every pre-existing function
   (`cx_init`, `wrapOfList`, `rootFn`, and all runtime procedures).
2. **Initial heap conversion (`unifiedAllocatorReady_empty_toGen`)**: extracts the empty-heap
   `Gen.AllocatorReady maxClass` witness expected by `layList_rc_init` from the
   `UnifiedAllocatorReady` witness produced by `CellsHeapState.init`.
3. **Array-using (`cellsHasArray = true`) bridge (`cellsBytesArrEntry_sim_fir`)**: executing
   `cellsBytesArrEntry` invokes `wrapOfList` (returning immediate `1` on empty input, allocating a
   fresh dynamic `.boxed` `ArrCell` via `ofList_boxed_step`, or yielding `.resource .heap` via
   `ofList_refuses`), constructs `CellsHeapState` (with empty leaf-cell map, so `PackedLitsAt`
   holds trivially because the only live array has kind `.boxed`), and tail-calls `rootFn`,
   simulating `Fir.run f.fir` on `[firByteArr bs]` into `CellsObservedOutput`.
4. **Array-free (`cellsHasArray = false`) bridge (`cellsBytesListEntry_sim_fir`)**: executing
   `cellsBytesListEntry` re-stamps each `List.cons` cell's header in place to
   `Rt.Rc.dynamicHeader 2 3 1 1`, lifts `listHeap (nc := true)` into `CellsHeapState`
   (`PackedLitsAt.of_noArr`), and tail-calls `rootFn`, simulating `Fir.run f.fir` on
   `[firByteList nilInfo consInfo bs]` into `CellsObservedOutput`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Proof

open IxCC.Lir
open IxCC.X86 (Memory Driver)
open IxCC.X86.Exe.Bytes (byteWord nilWord layList)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat firByteList ownTables)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes dynamicHeader)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot freeHeadAddress
  bumpAddress limitAddress bumpAddress_eq limitAddress_eq)
open IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Recheck.RcReplay
open IxCC.Sem (Result Sim)

/-! ## Section 1: Definitional equality & `wrapCellsBytesProgram` `ProgSim` -/

theorem cellsBytesArrEntry_eq (sym : String) (wrapOfListFn rootFn : FunId) :
    cellsBytesArrEntry sym wrapOfListFn rootFn = bytesArrEntry sym wrapOfListFn rootFn := rfl

theorem cellsBytesListEntry_eq (sym : String) (rootFn : FunId) :
    cellsBytesListEntry sym rootFn = bytesListEntry sym rootFn := rfl

/-- Decomposition of an accepted `wrapCellsBytesProgram f = some (prog', entryFn)`. -/
theorem wrapCellsBytesProgram_spec {f : CellsFront} {prog' : Program} {entryFn : FunId}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn)) :
    ∃ rootFn wrapFn sym wf rf,
      f.cfg.base.exports[0]? = some rootFn ∧
      f.lowered.runtime.roots[0]? = some (wrapFn, sym) ∧
      wrapFn ≠ f.lowered.runtime.init ∧ wrapFn ≠ f.lowered.drop ∧ wrapFn ≠ rootFn ∧
      f.lowered.runtime.program.funcs[wrapFn]? = some wf ∧
      f.lowered.runtime.program.funcs[rootFn]? = some rf ∧
      rf.params.length = 1 ∧ rf.results = 1 ∧ rf.conv = .internal ∧
      entryFn = f.lowered.runtime.program.funcs.size ∧
      prog'.funcs.size = f.lowered.runtime.program.funcs.size + 1 ∧
      prog'.funcs[entryFn]? = some
        (if cellsHasArray f.src f.checked then
          cellsBytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
         else
          cellsBytesListEntry sym rootFn) ∧
      (∀ g, g < f.lowered.runtime.program.funcs.size → g ≠ wrapFn →
        prog'.funcs[g]? = f.lowered.runtime.program.funcs[g]?) ∧
      prog'.funcs[wrapFn]? = some { wf with conv := .internal } ∧
      prog'.funcs[rootFn]? = some rf ∧
      prog'.check = .ok () := by
  unfold wrapCellsBytesProgram at hw
  cases he0 : f.cfg.base.exports[0]? with
  | none => simp [he0] at hw
  | some rootFn =>
    cases hr0 : f.lowered.runtime.roots[0]? with
    | none => simp [he0, hr0] at hw
    | some p0 =>
      rcases p0 with ⟨wrapFn, sym⟩
      simp only [he0, hr0] at hw
      by_cases hne : (wrapFn == f.lowered.runtime.init || wrapFn == f.lowered.drop || wrapFn == rootFn) = true
      · simp [hne] at hw
      · simp only [hne, Bool.false_eq_true, ↓reduceIte] at hw
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hne
        obtain ⟨⟨hneInit, hneDrop⟩, hneRoot⟩ := hne
        cases hwf : f.lowered.runtime.program.funcs[wrapFn]? with
        | none => simp [hwf] at hw
        | some wf =>
          cases hrf : f.lowered.runtime.program.funcs[rootFn]? with
          | none => simp [hwf, hrf] at hw
          | some rf =>
            simp only [hwf, hrf] at hw
            by_cases hpr : (rf.params.length == 1 && rf.results == 1 && rf.conv == .internal) = true
            · simp only [hpr, ↓reduceIte] at hw
              simp only [Bool.and_eq_true, beq_iff_eq] at hpr
              obtain ⟨⟨hp1, hr1⟩, hconv⟩ := hpr
              split at hw
              · rename_i hchk
                simp only [Option.some.injEq, Prod.mk.injEq] at hw
                obtain ⟨rfl, rfl⟩ := hw
                have hltWrap : wrapFn < f.lowered.runtime.program.funcs.size :=
                  (Array.getElem?_eq_some_iff.mp hwf).1
                have hltRoot : rootFn < f.lowered.runtime.program.funcs.size :=
                  (Array.getElem?_eq_some_iff.mp hrf).1
                have hszSet :
                    (f.lowered.runtime.program.funcs.set! wrapFn { wf with conv := .internal }).size =
                      f.lowered.runtime.program.funcs.size := by
                  simp [Array.set!, Array.setIfInBounds, hltWrap]
                have hother : ∀ g, g < f.lowered.runtime.program.funcs.size → g ≠ wrapFn →
                    ((f.lowered.runtime.program.funcs.set! wrapFn { wf with conv := .internal }).push
                      (if cellsHasArray f.src f.checked then
                        cellsBytesArrEntry sym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
                       else
                        cellsBytesListEntry sym rootFn))[g]? =
                      f.lowered.runtime.program.funcs[g]? := by
                  intro g hglt hgne
                  rw [Array.getElem?_push_lt (by rw [hszSet]; exact hglt),
                    Array.getElem?_eq_getElem hglt]
                  congr 1
                  simp [Array.set!, hglt, Ne.symm hgne]
                refine ⟨rootFn, wrapFn, sym, wf, rf, rfl, rfl, hneInit, hneDrop, hneRoot,
                  hwf, hrf, hp1, hr1, hconv, rfl, by simp only [Array.size_push, hszSet],
                  ?_, hother, ?_, (hother rootFn hltRoot (Ne.symm hneRoot)).trans hrf, hchk⟩
                · rw [← hszSet, Array.getElem?_push_size]
                · rw [Array.getElem?_push_lt (by rw [hszSet]; exact hltWrap)]
                  congr 1
                  simp [Array.set!]
              · cases hw
            · simp [hpr] at hw

/-- `wrapCellsBytesProgram` simulates the original lowered program at every pre-existing function
`g`. -/
theorem wrapCellsBytesProgram_progSim {f : CellsFront} {prog' : Program} {entryFn : FunId}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn)) (g : FunId) :
    ProgSim { f.lowered.runtime.program with main := g } { prog' with main := g } (fun _ => Eq) := by
  obtain ⟨_, wrapFn, _, wf, _, -, -, -, -, -, hwf, -, -, -, -, -, -, -, hother, hwrap', -, -⟩ :=
    wrapCellsBytesProgram_spec hw
  refine ⟨rfl, ?_⟩
  intro h F hF
  have hlt : h < f.lowered.runtime.program.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  by_cases heq : h = wrapFn
  · subst heq
    have hFeq : F = wf := Option.some.inj (hF.symm.trans hwf)
    subst hFeq
    exact ⟨{ F with conv := .internal }, hwrap', funcSim_conv F .internal⟩
  · exact ⟨F, (hother h hlt heq).trans hF, funcSim_refl F⟩

/-- Exact `Lir.eval` equality between `f.lowered.runtime.program` and `prog'` at any pre-existing
function `g` whenever the original does not go stuck. -/
theorem wrapCellsBytesProgram_eval_transfer {f : CellsFront} {prog' : Program} {entryFn : FunId}
    (hw : wrapCellsBytesProgram f = some (prog', entryFn)) (g : FunId)
    (clock : Nat) (words : List Word) (mem : Memory) (ctx : Word)
    (hreg : Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx ≠ .stuck) :
    Lir.eval { prog' with main := g } clock words mem ctx =
      Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx :=
  program_eval_transfer (wrapCellsBytesProgram_progSim hw g) clock words mem ctx hreg

private theorem cellsEval_transfer_sim {α : Type} {R : α → (List Word × Memory) → Prop}
    {cm : Nat → Nat} {src : Nat → Result α} {t₁ t₂ : Nat → Result (List Word × Memory)}
    (heq : ∀ k, t₁ k ≠ .stuck → t₂ k = t₁ k) (hsim : Sim R cm src t₁) :
    Sim R cm src t₂ where
  forward k hne := by
    obtain ⟨j, href⟩ := hsim.forward k hne
    by_cases hst : t₁ j = .stuck
    · rw [hst] at href
      cases hsk : src k with
      | stuck => exact ⟨j, .stuck⟩
      | ok _ | trap | resource _ | timeout => rw [hsk] at href; cases href
    · exact ⟨j, (heq j hst).symm ▸ href⟩
  timeout k ht := by
    rcases hsim.timeout k ht with hto | ⟨r, hr⟩
    · have hne : t₁ k ≠ .stuck := by rw [hto]; intro h; cases h
      exact .inl ((heq k hne).trans hto)
    · have hne : t₁ k ≠ .stuck := by rw [hr]; intro h; cases h
      exact .inr ⟨r, (heq k hne).trans hr⟩

private theorem cellsAlloc_cell_none {nc : Bool} {H : Own.Heap nc} {pol : Own.AllocPol}
    {b : Own.Body} {l : Nat} (hlt : H.size < l) : (H.alloc pol b).2.cell? l = none := by
  have hge : (H.alloc pol b).2.size ≤ l := by rw [Own.Proof.alloc_size]; omega
  cases hc : (H.alloc pol b).2.cell? l with
  | none => rfl
  | some _ => exact absurd (Own.Proof.cell?_some hc) (by omega)

/-! ## Section 2: Empty-heap `UnifiedAllocatorReady` → `Gen.AllocatorReady` -/

/-- Extract `Gen.AllocatorReady maxClass` from an idle, empty-heap `UnifiedAllocatorReady` state
(such as the post-`cx_init` state from `CellsHeapState.init`). -/
theorem unifiedAllocatorReady_empty_toGen {nc : Bool} {mem : Memory} {ctx base limit : Word}
    (h : UnifiedAllocatorReady ({} : Own.Heap nc) (fun _ => none) mem (fun _ => 0)
      ctx base base limit [] (fun _ => [])) :
    Gen.AllocatorReady maxClass ({} : Own.Heap nc) (fun _ => none) mem (fun _ => 0)
      ctx base base limit [] (fun _ => []) where
  idle :=
    { balance := h.idle.balance
      live :=
        ⟨fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc,
         fun _ _ _ _ hc _ => by simp [Own.Heap.cell?] at hc,
         fun _ _ _ _ _ _ _ _ hc _ _ _ _ => by simp [Own.Heap.cell?] at hc⟩
      partition :=
        { bounds := h.idle.bounds
          valid := fun _ hs => by cases hs
          bounded := fun _ hs => by cases hs
          disjoint := fun _ _ _ _ hi => by simp at hi
          accounted := fun _ h1 h2 => by omega
          live := fun _ hs => by cases hs
          placed := fun _ _ _ hc => by simp [Own.Heap.cell?] at hc
          pending := fun _ hs => by cases hs }
      cursors := trivial
      cursor_distinct := List.nodup_nil
      cursor_nonzero := fun _ hm => by cases hm
      cursor_layout := fun _ hm => by cases hm
      cursor_access := fun _ hm => by cases hm
      cursor_class := fun _ hm => by cases hm
      cursor_scan := fun _ hm => by cases hm
      cursors_placed := fun e _ _ he => by cases e <;> simp at he
      pending_exact := fun _ hs => by cases hs
      free_exact := fun _ hs => by cases hs
      free_distinct := fun _ => List.nodup_nil
      free_placed := fun _ _ hm => by cases hm
      free_chains := fun _ => trivial
      free_heads := h.idle.free_heads
      head_writable := h.idle.head_writable
      head_fit := fun _ _ hc2 => by
        have hcf := h.idle.context_fit
        have hhn := Gen.freeHead_toNat hcf hc2
        unfold maxClass at hc2 hcf
        omega
      context_fit := h.idle.context_fit
      head_disjoint := fun _ _ _ _ hs => by cases hs }
  context_lower := h.idle.context_lower
  context_before := h.idle.context_before
  bump_aligned := h.bump_aligned
  bump_word := h.bump_word
  limit_word := h.limit_word
  bump_writable := h.bump_writable
  arena_access := h.arena_access

/-! ## Section 3: Array-using (`cellsHasArray = true`) bridge (`cellsBytesArrEntry_sim_fir`) -/

/-- **Counted-cells array-using (`cellsHasArray = true`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `cellsBytesArrEntry` in
`wrapCellsBytesProgram f` simulates `Fir.run f.fir` on `[firByteArr bs]` into
`CellsObservedOutput`. -/
theorem cellsBytesArrEntry_sim_fir {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (accepted : runCellsFront cfg P c E nUser diags ll = .ok f)
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows
      f.admittedOwn.uniqs ll f.slow main pairs functions)
    {rootFn : FunId}
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsStage (cellsTablesOf f.fir f.cfg pairs f.slow) f.cfg pairs
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
    (harr : cellsHasArray f.src f.checked = true)
    {prog' : Program} {entryFn : FunId}
    (hwrap : wrapCellsBytesProgram f = some (prog', entryFn))
    (he0 : f.cfg.base.exports[0]? = some rootFn)
    (huser : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true)
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    {D : Driver} (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    {mem0 : Memory} {base limit : Word} {regionBytes : Nat}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    ∃ clockMap : Nat → Nat,
      Sem.Sim (CellsObservedOutput f.cfg pairs D.ctx (base + UInt64.ofNat (24 * bs.length))
          limit regionBytes)
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteArr bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1
  have fp := runCellsFront_parts accepted
  have hprog := (cells_lowerPublic_exact adm fp.lowerPublic).1
  obtain ⟨rootFn', _, _, _, rf, he0', -, -, -, -, -, -, hrfParams, -, hrfConv, -, -,
    hEntryFunc, -, -, hRoot', -⟩ := wrapCellsBytesProgram_spec hwrap
  rw [he0] at he0'; simp only [Option.some.injEq] at he0'; subst he0'
  have hRootInt : prog'.funcs[rootFn]? = some { rf with conv := .internal } := by
    cases rf; simp only at hrfConv; subst hrfConv; exact hRoot'
  simp only [harr, ↓reduceIte, cellsBytesArrEntry_eq] at hEntryFunc
  have hExported : rootFn ∈ f.fir.exports := by
    rw [← Cfg.Rc.generate_exports fp.generate]
    exact List.mem_of_getElem? he0
  obtain ⟨hbumpNat, _, _, _, hlist1, _, hready1, halloc1, hapart, _⟩ :=
    layList_rc_init (nc := true) hreg hctxLo hready0 hlay
  let bump' := base + UInt64.ofNat (24 * bs.length)
  let wrapFn := Cfg.Rc.ArrayNative.arrOpWrapperId (layoutOf f.cfg) 10
  have hLayoutEq : f.layout = layoutOf f.cfg := rfl
  rw [hLayoutEq] at hEntryFunc
  let rs := Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg)
  let raw := cellsStage (cellsTablesOf f.fir f.cfg pairs f.slow) f.cfg pairs rs wrapFn ll
  have hlen := cellsStage_sources_length (cellsTablesOf f.fir f.cfg pairs f.slow) f.cfg pairs
  have hm := cellsStage_lookupMono (R := cellsTablesOf f.fir f.cfg pairs f.slow) (P := f.cfg)
    (pairs := pairs) (rs := rs) (entry := wrapFn) (ll := ll)
  have hWrapOk := ArrWrapperOk.mono hm (arrRaw_wrapperOk hlen wrapFn ll)
  obtain ⟨wrapFn', wf', hEqId, hEqWf, hRawWrap⟩ := hWrapOk.wrapperBoxed .ofList (by decide)
  have hWrapIdEq : wrapFn' = wrapFn := by
    simp only [Cfg.Rc.ArrayNative.arrStaticOpId, arrOpIndex, Option.map_some, Option.some.injEq] at hEqId
    exact hEqId.symm
  subst hWrapIdEq
  have hWfEq : wf' = wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed :=
    Option.some.inj (by simpa [arrOpWrapperFunc] using hEqWf.symm)
  subst hWfEq
  have hRawWrap' : raw.funcs[wrapFn]? =
      some (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed) := hRawWrap
  have hRawMain : raw.main = wrapFn := rfl
  have hRawOfList : raw.funcs[(Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList]? =
      some (Ops.ofList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ops .boxed) :=
    hWrapOk.ofList
  have hRawSim : Sem.Sim Eq (Cfg.Rc.ArrayInline.arrLoweredClock f.lowered.runtime.program)
      (fun clock => Lir.eval raw clock [w] mem1 D.ctx)
      (fun clock => Lir.eval { f.lowered.runtime.program with main := wrapFn } clock [w] mem1 D.ctx) :=
    cells_inlined_eval_sim adm.lowered.1 hprog wrapFn [w] mem1 D.ctx
  have hWrapXfer : ∀ k, Lir.eval { f.lowered.runtime.program with main := wrapFn } k [w] mem1 D.ctx ≠ .stuck →
      Lir.eval { prog' with main := wrapFn } k [w] mem1 D.ctx =
        Lir.eval { f.lowered.runtime.program with main := wrapFn } k [w] mem1 D.ctx :=
    fun k hreg => wrapCellsBytesProgram_eval_transfer hwrap wrapFn k [w] mem1 D.ctx hreg
  have hRootXfer : ∀ r m k, Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m D.ctx ≠ .stuck →
      Lir.eval { prog' with main := rootFn } k [r] m D.ctx =
        Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m D.ctx :=
    fun r m k hreg => wrapCellsBytesProgram_eval_transfer hwrap rootFn k [r] m D.ctx hreg
  cases bs with
  | nil =>
    cases hlist1 with
    | nil hwOdd =>
      have hRawOk : Lir.eval raw 0 [w] mem1 D.ctx = .ok ([1], mem1) := by
        have hInitRaw : State.initial raw [w] mem1 D.ctx =
            some (State.mk mem1 D.ctx [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
          simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
        have hStep1 : semStep raw (State.mk mem1 D.ctx
              [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
            .next (State.mk mem1 D.ctx [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) false := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval,
            hwOdd, takeEdge, evalArgs, bindParams, Step.toSem]
        have hStep2 : semStep raw (State.mk mem1 D.ctx
              [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) =
            .done ([1], mem1) := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.i, evalArgs, Arg.eval, Step.toSem]
        exact ((Lir.runs_eval hInitRaw) 0).det (.free hStep1 (.final (by rw [hStep2]; exact .done)))
      obtain ⟨k', hRef⟩ := hRawSim.forward 0 (by rw [hRawOk]; simp)
      rw [hRawOk] at hRef
      have hWrapCase : (∃ res, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res) ∨
          (∃ r mem2, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .ok ([r], mem2) ∧ r = 1 ∧ mem2 = mem1) := by
        generalize hev : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
        cases hRef with
        | ok heq =>
          have hne : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          right; exact ⟨1, mem1, (hWrapXfer k' hne).trans (hev.trans (congrArg Sem.Result.ok heq.symm)), rfl, rfl⟩
        | resource res =>
          have hne : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          left; exact ⟨res, (hWrapXfer k' hne).trans hev⟩
      rcases hWrapCase with ⟨res, hres⟩ | ⟨r, mem2, hok, hr1, hm1⟩
      · rcases bytesArrEntry_step_call hEntryFunc hRootInt hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hr1, hm1] at hok
        rcases bytesArrEntry_step_call hEntryFunc hRootInt hrfParams hok (.inr ⟨1, mem1, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
              (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [Own.RVal.ctor0 (Fir.arrInfo 0)],
              Own.Plain.UniqVal f.fir.ctors ({} : Own.Heap true) (fun _ => 0)
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn [])
                  [Own.RVal.ctor0 (Fir.arrInfo 0)]) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ :=
              single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true => rw [(hbrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .ctor0 (Fir.arrInfo 0) := (hbrwF hhd).2.2 _ v hv
              subst hveq
              intro _ info hofKey
              have hmem : ∃ c ∈ f.fir.ctors, c.key = .arr := by
                unfold Fir.CtorInfo.ofKey at hofKey
                cases hf : f.fir.ctors.find? (·.key == (Fir.arrInfo 0).key) with
                | none => rw [hf] at hofKey; cases hofKey
                | some c =>
                  have hck := List.find?_some hf
                  simp only [Fir.arrInfo, beq_iff_eq] at hck
                  exact ⟨c, List.mem_of_find?_eq_some hf, hck⟩
              have hno := adm.noArrCtor
              rw [Cfg.Rc.generate_ctors fp.generate, Bool.not_eq_true', List.any_eq_false] at hno
              obtain ⟨c, hc, hck⟩ := hmem
              exact absurd (by simp [hck]) (hno c hc)
          have hHold0 : Own.Rc.holdRoots (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn [])
                [Own.RVal.ctor0 (Fir.arrInfo 0)]) = fun _ => 0 := by
            obtain ⟨hEq, _, _⟩ :=
              single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            have h0 : (fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)]) = fun _ => 0 := by
              funext l; simp [Own.Rc.refsIn]
            have hExt0 : (if (f.admittedOwn.borrows.getD rootFn []).headD false then
                fun l => Own.Rc.refsIn l [Own.RVal.ctor0 (Fir.arrInfo 0)] else fun _ => 0) = fun _ => 0 := by
              split
              · exact h0
              · rfl
            rw [hExt0, h0] at hEq
            exact hEq
          have hReadyUni : UnifiedAllocatorReady ({} : Own.Heap true) (fun _ => none) mem1
              (Own.Rc.holdRoots (fun _ => 0)
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn [])
                  [Own.RVal.ctor0 (Fir.arrInfo 0)]))
              D.ctx bump' bump' limit [] (fun _ => []) := by
            rw [hHold0]
            exact hready1.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
          have hbn0 : bump'.toNat = base.toNat := by simp [bump']
          have hArrHeap : ArrHeapState f.cfg pairs ({} : Own.Heap true) (fun _ => none) mem1 (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn [])
                [Own.RVal.ctor0 (Fir.arrInfo 0)])
              D.ctx bump' bump' limit regionBytes [] (fun _ => []) :=
            ⟨hReadyUni, Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, by rw [hbn0]; exact hextent⟩
          have hCellsHeap := CellsHeapState.of_arr hArrHeap
            (PackedLitsAt.of_noArr (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc))
          have hBal : Own.Rc.Balance ({} : Own.Heap true) (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn [])
                [Own.RVal.ctor0 (Fir.arrInfo 0)]) := by
            intro l
            have h0 := congrFun hHold0 l
            simp only [Own.Rc.holdRoots, Nat.zero_add] at h0
            simp [Own.Rc.dynCount, Own.Heap.cell?, Own.Rc.edgeCount, Own.Rc.total, h0]
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn [])
              [.ctor0 (Fir.arrInfo 0)],
              Own.Plain.ReachableFrom ({} : Own.Heap true) (fun _ => 0) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ :=
              single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hbrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .imm (by simp [Own.Plain.ImmVal])
            | false => rw [(hbrwF hhd).2.1] at hv; cases hv
          have hAllBox : ∀ v ∈ [Own.RVal.ctor0 (Fir.arrInfo 0)],
              RawW.AllBoxed (arrRepModel ({} : Own.Heap true) (fun _ => none) mem1) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            exact .arr (k := none) (xs := []) (by simp [arrRepModel])
              (fun _ h => by cases h) (fun _ h => by cases h)
          have hRepEmpty : ListRel (fun v w => valueWord (fun _ => none) v = some w)
              [Own.RVal.ctor0 (Fir.arrInfo 0)] [1] :=
            .cons (by simp [valueWord, Rt.ctor0Word, Fir.arrInfo, Fir.CtorInfo.arity]) .nil
          have hEntrySim := cells_public_entry_eval_sim adm fp.lowerPublic entries hExported huser
            sourceLookup (.cons (Own.Proof.den_ctor0 {} (Fir.arrInfo 0)) .nil) hBal hBrw hUniq
            hRepEmpty
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact .inr rfl)
            hAllBox (by simp [hparam1]) hCellsHeap
          have hProgSim := cellsEval_transfer_sim (hRootXfer 1 mem1) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun _ _ ⟨_, hret, rfl⟩ => hret.toObserved⟩
  | cons b0 bs' =>
    let bs := b0 :: bs'
    have hne : 0 < bs.length := by simp [bs]
    have hbsLt64 : bs.length < 2 ^ 64 := by
      have hlim := hready0.idle.partition.bounds.2.2
      change (b0 :: bs').length < 2 ^ 64
      omega
    have hOddAll : ∀ y ∈ bs.map byteWord, Cond.holds .tnz .w64 y 1 = true := by
      intro y hy; obtain ⟨b, _, rfl⟩ := List.mem_map.mp hy; exact byteWord_odd b
    have hwEven : Cond.holds .tnz .w64 w 1 = false := by
      cases hlist1 with
      | cons hw _ _ _ _ => exact hw
    have hInitRaw : State.initial raw [w] mem1 D.ctx =
        some { mem := mem1, ctx := D.ctx,
               stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] } := by
      simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
    have hWrapToBlock2 : Sem.Star (semStep raw)
        { mem := mem1, ctx := D.ctx,
          stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
        0
        { mem := mem1, ctx := D.ctx,
          stack := [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }] } := by
      refine .free ?_ (.refl _)
      simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval,
        hwEven, takeEdge, evalArgs, bindParams, Step.toSem]
    by_cases hFits : bs.length ≤ ElemKind.boxed.maxCap ∧
        AllocRoom bump' limit (fun _ => []) .boxed bs.length
    · obtain ⟨hCap, hRoom⟩ := hFits
      obtain ⟨b, mem2, bump2, lists2, hRetOf, hCell, hAlloc2, hLoc, _, _, _, hStep⟩ :=
        ofList_boxed_step hWrapOk.ofList hWrapOk.fns halloc1 hlist1 hapart
          (by simpa only [bs, List.length_map] using hCap)
          (by simpa only [bs, List.length_map] using hRoom) (incAll_odd hOddAll)
          (fun y hy hev => absurd hev (by rw [hOddAll y hy]; decide))
          (fun y hy hev => absurd hev (by rw [hOddAll y hy]; decide))
          (fun x hx => absurd hx (countWords_odd_false hOddAll x))
      simp only [List.length_map] at hRetOf hCell hLoc hStep
      have hStepInfo : lists2 = (fun _ => []) ∧ b = bump' ∧
          bump2 = bump' + UInt64.ofNat (classBytes (allocClass .boxed bs.length)) := by
        rcases hStep with ⟨hCons, _, _⟩ | hBump
        · cases hCons
        · exact ⟨hBump.2.1, hBump.2.2.1, hBump.2.2.2⟩
      obtain ⟨rfl, hbEq, hbump2Eq⟩ := hStepInfo
      have hRawOk : Lir.eval raw (3 * bs.length + 4) [w] mem1 D.ctx = .ok ([b], mem2) := by
        have hCallOf : Sem.Star (semStep raw)
            (State.mk mem1 D.ctx [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }])
            (3 * bs.length + 4)
            (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }]) := by
          have hCallStep : semStep raw (State.mk mem1 D.ctx
                [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }]) =
              .next (State.mk mem1 D.ctx
                      ({ fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                         label := 0, pos := 0, env := ofListEnv w } ::
                       [{ fn := wrapFn, label := 2, pos := 1,
                          env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
            have hBlk2 : (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed).blocks[2]? =
                some { body := #[.call [1] (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [.v 0]],
                       term := .ret [.v 1] } := rfl
            have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
              simp [evalArgs, Arg.eval]
            have hEntOf : enter raw (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [w] =
                some { fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                       label := 0, pos := 0, env := ofListEnv w } := by
              simp [enter, hRawOfList, Ops.ofList, bindParams, ofListEnv]
            unfold semStep Lir.step
            simp only [hRawWrap', hBlk2]
            simp [hArgs, hEntOf, Step.toSem]
          let frWrapRet : Frame := { fn := wrapFn, label := 2, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] }
          exact .charge hCallStep (hRetOf frWrapRet [] 1 rfl)
        have hRetStep : semStep raw (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }]) =
            .done ([b], mem2) := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, evalArgs, Arg.eval, Step.toSem]
        have hAll := hWrapToBlock2.trans hCallOf
        simp only [Nat.zero_add] at hAll
        have hFin : Sem.Reaches (semStep raw)
            (State.mk mem2 D.ctx
              [{ fn := wrapFn, label := 2, pos := 1, env := (({} : Env).insert 0 w).insert 1 b }])
            0 (.ok ([b], mem2)) :=
          .final (by rw [hRetStep]; exact .done)
        exact ((Lir.runs_eval hInitRaw) (3 * bs.length + 4)).det
          (by simpa only [Nat.zero_add] using Sem.Reaches.star hAll hFin)
      obtain ⟨k', hRef⟩ := hRawSim.forward (3 * bs.length + 4) (by rw [hRawOk]; simp)
      rw [hRawOk] at hRef
      have hWrapCase : (∃ res, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res) ∨
          (∃ r m2, Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .ok ([r], m2) ∧ r = b ∧ m2 = mem2) := by
        generalize hev : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
        cases hRef with
        | ok heq =>
          have hne' : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          right; exact ⟨b, mem2, (hWrapXfer k' hne').trans (hev.trans (congrArg Sem.Result.ok heq.symm)), rfl, rfl⟩
        | resource res =>
          have hne' : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
            rw [hev]; intro h; cases h
          left; exact ⟨res, (hWrapXfer k' hne').trans hev⟩
      rcases hWrapCase with ⟨res, hres⟩ | ⟨r, m2, hok, hrEq, hm2Eq⟩
      · rcases bytesArrEntry_step_call hEntryFunc hRootInt hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hrEq, hm2Eq] at hok
        rcases bytesArrEntry_step_call hEntryFunc hRootInt hrfParams hok (.inr ⟨b, mem2, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          let H : Own.Heap true :=
            (({} : Own.Heap true).alloc .rc
              ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩).2
          let addresses : AddressMap := fun l => if l = 0 then some b else none
          let ext : Nat → Nat := if (f.admittedOwn.borrows.getD rootFn []).headD false
            then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0
          obtain ⟨hHoldEq, hBrwT, hBrwF⟩ :=
            single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.loc 0)
          have hHold1 : Own.Rc.holdRoots ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) =
              (fun l => if l = 0 then 1 else 0) := by
            rw [hHoldEq]; funext l
            by_cases hl : l = 0
            · subst hl; simp [Own.Rc.refsIn]
            · have hne0 : Own.RVal.loc 0 ≠ .loc l := fun h => hl (Own.RVal.loc.inj h).symm
              simp [Own.Rc.refsIn, hl, hne0]
          have hStepAcc : ∀ x, bump'.toNat ≤ x → x < bump2.toNat →
              b.toNat ≤ x ∧ x < b.toNat + classBytes (allocClass .boxed bs.length) := by
            intro x h1 h2
            have hbn2 : bump2.toNat = b.toNat + classBytes (allocClass .boxed bs.length) := by
              rw [hbump2Eq, ← hbEq]
              have hfit : b.toNat + classBytes (allocClass .boxed bs.length) < 2 ^ 63 := hCell.shell.fit
              exact addr_toNat (by omega)
            rw [hbEq] at hbn2 ⊢
            exact ⟨h1, by omega⟩
          have hReadyUni0 := singleArrCell_ready (nc := true) hne hCell hAlloc2 hLoc hStepAcc
          have hReadyUni : UnifiedAllocatorReady H addresses mem2
              (Own.Rc.holdRoots ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]))
              D.ctx bump' bump2 limit [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) := by
            rw [hHold1]; exact hReadyUni0
          have hHcell : ∀ l, H.cell? l = if l = 0 then
              some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩) else none := by
            intro l
            cases l with
            | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
            | succ k => exact cellsAlloc_cell_none (H := ({} : Own.Heap true)) (by simp [Own.Heap.size])
          have hEdge0 : ∀ l, Own.Rc.edgeCount H l = 0 := by
            intro l
            have h0 : Own.Rc.refsIn l (bs.map fun x => Own.RVal.lit (.nat x.toNat)) = 0 :=
              Own.Plain.refsIn_zero_of_avoid fun v hv => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
            show Own.Rc.total (Own.Rc.fieldRefs l) ((({} : Own.Heap true).alloc .rc _).2.cells).toList = 0
            simp [Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
          have hHeapOk : Own.Rc.HeapOk H := by
            intro l rc m body hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              refine ⟨rfl, Nat.zero_lt_one, by simp [Fir.arrInfo, Fir.CtorInfo.arity],
                by simp [Fir.arrInfo, Fir.CtorInfo.arity, hne], fun child hmem => ?_⟩
              obtain ⟨x, _, hx⟩ := List.mem_map.mp hmem; cases hx
            · cases hc
          have hCtorOk : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
            intro l refs mode body hc
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨.inr (.inl ⟨by simp, by simpa using hne⟩), fun v hv => by
                obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv; trivial⟩
            · cases hc
          have hbnArr : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
          have hArrHeap : ArrHeapState f.cfg pairs H addresses mem2 ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
              D.ctx bump' bump2 limit regionBytes
              [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) :=
            ⟨hReadyUni, hHeapOk, hCtorOk, by omega⟩
          have hPacked : PackedLitsAt H addresses mem2 := by
            intro l _ _ _ _ hc _ hkind
            rw [hHcell l] at hc
            split at hc
            · rename_i hl0
              subst hl0
              have hbx : LiveArrKind addresses mem2 0 .boxed :=
                LiveArrKind.of_arrCell (by simp [addresses]) hCell
              cases LiveArrKind.unique hbx hkind
            · cases hc
          have hCellsHeap := CellsHeapState.of_arr hArrHeap hPacked
          have hBal : Own.Rc.Balance H ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) := by
            intro l
            have h1 := congrFun hHold1 l
            simp only [Own.Rc.holdRoots] at h1
            rw [h1, hEdge0 l, Own.Rc.dynCount, hHcell l]
            by_cases hl : l = 0 <;> simp [hl]
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0],
              Own.Plain.ReachableFrom H ext v := by
            intro v hv
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hBrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .root (by
                show 0 < (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
                  then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0
                rw [hhd]; simp [Own.Rc.refsIn])
            | false => rw [(hBrwF hhd).2.1] at hv; cases hv
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
              (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [.loc 0],
              Own.Plain.UniqVal f.fir.ctors H ext
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) v := by
            intro v hv
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true => rw [(hBrwT hhd).2.2] at hv; cases hv
            | false =>
              have hveq : v = .loc 0 := (hBrwF hhd).2.2 _ v hv
              subst hveq
              refine ⟨_, by rw [hHcell 0]; rfl, ?_, hEdge0 0, ?_⟩
              · show (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
                  then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0) 0 = 0
                rw [hhd]; rfl
              · rw [(hBrwF hhd).1]; simp [Own.Rc.refsIn]
          have hNotNat : Own.natCellAt true Own.AllocPol.rc.mode
              ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩ = none := by
            cases bs' <;> simp [bs, Own.natCellAt, Own.natCell?, Fir.arrInfo, Own.natInfo]
          have hDen : Sem.Forall2 (Own.Proof.Den H) [.loc 0] [firByteArr bs] := by
            have hd := Own.Proof.den_allocN .rc ({} : Own.Heap true) (Fir.arrInfo bs.length)
              (den_byteLits (nc := true) bs) hNotNat
            exact .cons (by simpa [H, Own.Heap.alloc, firByteArr] using hd) .nil
          have hAllBox : ∀ v ∈ [Own.RVal.loc 0], RawW.AllBoxed (arrRepModel H addresses mem2) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            have hKind : cellShapeElemKind addresses mem2 0 = .boxed :=
              cellShapeElemKind_of_liveArrKind (LiveArrKind.of_arrCell (by simp [addresses]) hCell)
            refine .arr (k := some .boxed) (xs := bs.map fun x => .lit (.nat x.toNat)) ?_
              (fun _ hk => Option.some.inj hk.symm) (allBoxed_byteLits (nc := true) bs)
            simp only [arrRepModel, hHcell 0, List.length_map, beq_self_eq_true, ↓reduceIte, hKind]
          have hRepArr : ListRel (fun v w => valueWord addresses v = some w) [.loc 0] [b] :=
            .cons (by simp [valueWord, addresses]) .nil
          have hEntrySim := cells_public_entry_eval_sim adm fp.lowerPublic entries hExported huser
            sourceLookup hDen hBal hBrw hUniq hRepArr
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial)
            hAllBox (by simp [hparam1]) hCellsHeap
          have hProgSim := cellsEval_transfer_sim (hRootXfer b mem2) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun _ _ ⟨_, hret, rfl⟩ => by
            exact hret.toObserved⟩
    · have hRefused : Refused bump' limit (fun _ => []) .boxed bs.length := by
        unfold Refused AllocRoom at *
        by_cases hc : bs.length ≤ ElemKind.boxed.maxCap
        · right
          refine ⟨hc, rfl, ?_⟩
          have hNotRoom : ¬ (bump'.toNat + classBytes (allocClass .boxed bs.length) ≤ limit.toNat) :=
            fun hle => hFits ⟨hc, Or.inr hle⟩
          omega
        · left; omega
      have hRawFail : Lir.eval raw (bs.length + 4) [w] mem1 D.ctx = .resource .heap := by
        have hCallStep : semStep raw (State.mk mem1 D.ctx
              [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }]) =
            .next (State.mk mem1 D.ctx
                    ({ fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                       label := 0, pos := 0, env := ofListEnv w } ::
                     [{ fn := wrapFn, label := 2, pos := 1,
                        env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
          have hBlk2 : (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed).blocks[2]? =
              some { body := #[.call [1] (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [.v 0]],
                     term := .ret [.v 1] } := rfl
          have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
            simp [evalArgs, Arg.eval]
          have hEntOf : enter raw (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList [w] =
              some { fn := (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList,
                     label := 0, pos := 0, env := ofListEnv w } := by
            simp [enter, hRawOfList, Ops.ofList, bindParams, ofListEnv]
          unfold semStep Lir.step
          simp only [hRawWrap', hBlk2]
          simp [hArgs, hEntOf, Step.toSem]
        have hRefOf := ofList_refuses hWrapOk.ofList hWrapOk.fns halloc1 hlist1
          (by simpa only [bs, List.length_map] using hbsLt64)
          (by simpa only [bs, List.length_map] using hRefused)
          [{ fn := wrapFn, label := 2, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] }] 0
        simp only [List.length_map, Nat.zero_add] at hRefOf
        have hR : Sem.Reaches (semStep raw)
            { mem := mem1, ctx := D.ctx,
              stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
            (bs.length + 4) (.resource .heap) := by
          have := Sem.Reaches.star hWrapToBlock2 (.charge hCallStep hRefOf)
          simpa [bs, List.length_cons, Nat.add_assoc] using this
        exact ((Lir.runs_eval hInitRaw) (bs.length + 4)).det hR
      obtain ⟨k', hRef⟩ := hRawSim.forward (bs.length + 4) (by rw [hRawFail]; simp)
      rw [hRawFail] at hRef
      generalize hev : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx = ev at hRef
      cases hRef with
      | resource res =>
        have hne' : Lir.eval { f.lowered.runtime.program with main := wrapFn } k' [w] mem1 D.ctx ≠ .stuck := by
          rw [hev]; intro h; cases h
        have hFailProg : Lir.eval { prog' with main := wrapFn } k' [w] mem1 D.ctx = .resource res :=
          (hWrapXfer k' hne').trans hev
        rcases bytesArrEntry_step_call hEntryFunc hRootInt hrfParams hFailProg (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h

/-! ## Section 4: Array-free (`cellsHasArray = false`) bridge (`cellsBytesListEntry_sim_fir`) -/

/-- **Counted-cells array-free (`cellsHasArray = false`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `cellsBytesListEntry` in
`wrapCellsBytesProgram f` re-stamps all `List.cons` headers to `dynamicHeader 2 3 1 1` and
simulates `Fir.run f.fir` on `[firByteList nilInfo consInfo bs]` into `CellsObservedOutput`. -/
theorem cellsBytesListEntry_sim_fir {cfg : Recheck.Config} {P : Src.Program} {c : CellsCert}
    {E : List Recheck.NatLib.Entry} {nUser : Nat} {diags : List (Option Lam.Prim × String)}
    {ll : ListLayout} {f : CellsFront}
    (accepted : runCellsFront cfg P c E nUser diags ll = .ok f)
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows
      f.admittedOwn.uniqs ll f.slow main pairs functions)
    {rootFn : FunId}
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsStage (cellsTablesOf f.fir f.cfg pairs f.slow) f.cfg pairs
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
    (hnoArr : cellsHasArray f.src f.checked = false)
    {prog' : Program} {entryFn : FunId}
    (hwrap : wrapCellsBytesProgram f = some (prog', entryFn))
    (he0 : f.cfg.base.exports[0]? = some rootFn)
    (huser : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true)
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    {nilInfo consInfo : Fir.CtorInfo}
    (hNilKey : Fir.CtorInfo.ofKey f.cfg.base.ctors nilInfo.key = some nilInfo)
    (hNilNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) nilInfo.key = false)
    (hNilTag : nilInfo.tag = 0) (hNilArity : nilInfo.arity = 0) (hNilFl : nilInfo.fieldless = true)
    (hConsKey : Fir.CtorInfo.ofKey f.cfg.base.ctors consInfo.key = some consInfo)
    (hConsNotNat : Rt.Lower.isNatKey (Rt.Lower.tables f.cfg.base) consInfo.key = false)
    (hConsTag : consInfo.tag = 1) (hConsArity : consInfo.arity = 2) (hConsFl : consInfo.fieldless = false)
    (hConsNobj : consInfo.nobj = 2) (hConsNsc : consInfo.nscalar = 0)
    (hConsShared : consInfo.fieldKinds = List.replicate 2 .shared)
    (hNilNotArr : nilInfo.key ≠ .arr) (hConsNotArr : consInfo.key ≠ .arr)
    {D : Driver} (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    {mem0 : Memory} {base limit : Word} {regionBytes : Nat}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    ∃ clockMap : Nat → Nat,
      Sem.Sim (CellsObservedOutput f.cfg pairs D.ctx base limit regionBytes)
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteList nilInfo consInfo bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1
  have fp := runCellsFront_parts accepted
  obtain ⟨rootFn', _, sym, _, rf, he0', -, -, -, -, -, -, hrfParams, -, -, -, -,
    hEntryFunc, -, -, hRoot', -⟩ := wrapCellsBytesProgram_spec hwrap
  rw [he0] at he0'; simp only [Option.some.injEq] at he0'; subst he0'
  simp only [hnoArr, Bool.false_eq_true, ↓reduceIte, cellsBytesListEntry_eq] at hEntryFunc
  have hExported : rootFn ∈ f.fir.exports := by
    rw [← Cfg.Rc.generate_exports fp.generate]
    exact List.mem_of_getElem? he0
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, hwEq, hlist1, hfields1, hready1, _, _, _⟩ :=
    layList_rc_init (nc := true) hreg hctxLo hready0 hlay
  let bump' := base + UInt64.ofNat (24 * bs.length)
  have hcb0 := hready0.context_before
  have hcf0 := hready0.idle.context_fit
  have hbl0 := hready0.idle.partition.bounds
  have hbAl0 := hready0.bump_aligned
  have hfit63 : base.toNat + 24 * bs.length < 2 ^ 63 := by omega
  have haccCells : ∀ i < bs.length, ∀ j < 24,
      mem1.readable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true ∧
      mem1.writable (base + UInt64.ofNat (24 * i) + UInt64.ofNat j) = true := by
    intro i hi j hj
    have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have hcj : (base + UInt64.ofNat (24 * i) + UInt64.ofNat j).toNat = base.toNat + 24 * i + j := by
      rw [addr_toNat (by rw [hci]; omega), hci]
    exact hready0.arena_access _ (by rw [hcj]; omega) (by rw [hcj]; omega)
  let pE := { prog' with main := entryFn }
  have hInitEntry : State.initial pE [w] mem1 D.ctx =
      some (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
    simp [pE, State.initial, enter, hEntryFunc, bytesListEntry, bindParams]
  have hJump0 : semStep pE (State.mk mem1 D.ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
      .next (State.mk mem1 D.ctx [{ fn := entryFn, label := 1, pos := 0, env := (({} : Env).insert 0 w).insert 1 w }]) false := by
    have hBlk0 : (bytesListEntry sym rootFn).blocks[0]? = some { term := .jump { target := 1, args := [.v 0] } } := rfl
    have hBlk1 : (bytesListEntry sym rootFn).blocks[1]? =
        some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
    have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by simp [evalArgs, Arg.eval]
    unfold semStep Lir.step
    simp only [pE, hEntryFunc, hBlk0]
    simp [takeEdge, hArgs, hBlk1, bindParams, Step.toSem]
  obtain ⟨mem2, e3, hFrameStamp, hHdrs2, h0e3, hStarLoop⟩ :=
    stampList_star (p := pE) hEntryFunc hbAl0 (ctx := D.ctx) (w0 := w) bs w mem1
      ((({} : Env).insert 0 w).insert 1 w) hfit63 haccCells hlist1
      (by simp only [Std.HashMap.getElem?_insert, show ((1 : VReg) == 0) = false from rfl,
            show ((0 : VReg) == 0) = true from rfl, Bool.false_eq_true, ↓reduceIte])
      (by simp)
  obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
    cases hps : rf.params with
    | nil => simp [hps] at hrfParams
    | cons x xs =>
      cases xs with
      | nil => exact ⟨x, rfl⟩
      | cons _ _ => simp [hps] at hrfParams
  have hBindRoot : bindParams {} rf.params [w] = some (({} : Env).insert p0 w) := by
    simp [hp0, bindParams]
  have hTail := star_tail1 (p := pE) (fn := entryFn) (lbl := 3)
    (f := bytesListEntry sym rootFn) (gFunc := rf)
    (blk := { term := .tail rootFn [.v 0] })
    (g := rootFn) (arg := .v 0) (val := w) (env := e3)
    (calleeEnv := ({} : Env).insert p0 w) (mem := mem2) (ctx := D.ctx)
    hEntryFunc rfl rfl (by simp [Arg.eval, h0e3]) hRoot' hBindRoot
  have hInitRoot : State.initial { prog' with main := rootFn } [w] mem2 D.ctx =
      some { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } := by
    simp [State.initial, enter, hRoot', hBindRoot]
  have hStarFull : Sem.Star (semStep pE)
      { mem := mem1, ctx := D.ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
      (bs.length + 1)
      { mem := mem2, ctx := D.ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 w }] } :=
    .free hJump0 (hStarLoop.trans hTail)
  have hEntryToRootSim := sim_of_star_to_initial hInitEntry hInitRoot hStarFull
  let H : Own.Heap true := (listHeap nilInfo consInfo bs).1
  let v := (listHeap (nc := true) nilInfo consInfo bs).2
  obtain ⟨hHsz, hvForm, hHcell, hHeapOk, hDenV, hEdge⟩ :=
    listHeap_spec (nc := true) nilInfo consInfo hConsArity bs
  let addresses : AddressMap := fun l => if l < bs.length then some (base + UInt64.ofNat (24 * l)) else none
  let slots : List Slot := (List.range bs.length).map fun i => ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩
  let ext : Nat → Nat := if (f.admittedOwn.borrows.getD rootFn []).headD false
    then fun l => Own.Rc.refsIn l [v] else fun _ => 0
  obtain ⟨hHoldEq, hBrwT, hBrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) v
  have hFrameArena : MemFrame mem1 mem2 (fun x => base.toNat ≤ x ∧ x < bump'.toNat) :=
    hFrameStamp.mono fun x ⟨i, hi, lo, hi2⟩ =>
      ⟨by omega, by change x < (base + UInt64.ofNat (24 * bs.length)).toNat; rw [hbumpNat]; omega⟩
  have hBumpWord2 : WordAt mem2 (bumpAddress D.ctx) bump' := by
    have h24 : (bumpAddress D.ctx).toNat = D.ctx.toNat - 40 := by
      rw [bumpAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.bump_word (by rw [h24]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hLimWord2 : WordAt mem2 (limitAddress D.ctx) limit := by
    have h32 : (limitAddress D.ctx).toNat = D.ctx.toNat - 32 := by
      rw [limitAddress_eq]; exact Rt.Proof.ctx_sub_toNat hctxLo (by decide)
    exact hFrameArena.wordAt hready1.limit_word (by rw [h32]; omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0; omega
  have hFreeHeads2 : ∀ cls, 1 ≤ cls → cls ≤ maxClass →
      WordAt mem2 (freeHeadAddress D.ctx (UInt64.ofNat cls)) 0 := by
    intro cls hc1 hc2
    have hhn := Gen.freeHead_toNat hcf0 hc2
    exact hFrameArena.wordAt (hready1.idle.free_heads cls hc1 hc2) (by omega)
      fun x h1 h2 ⟨lo, _⟩ => by unfold maxClass at hcb0 hc2; omega
  have hConsLayout : Gen.layoutOf consInfo = ⟨2, 0, 1⟩ := by
    simp [Gen.layoutOf, hConsNobj, hConsNsc, hConsTag]
  have hConsClass : Gen.classOf consInfo = 3 := by simp [Gen.classOf, hConsLayout]; rfl
  have hConsBytes : Gen.cellBytesOf consInfo = 24 := by simp [Gen.cellBytesOf, hConsClass]; rfl
  have hvForm' : v = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hvForm
  have hRefsV : ∀ l, Own.Rc.refsIn l [v] = if 0 < bs.length ∧ l = bs.length - 1 then 1 else 0 := by
    intro l
    rw [hvForm']
    cases hbl : bs.length with
    | zero => simp [Own.Rc.refsIn]
    | succ k =>
      by_cases hlk : l = k
      · subst hlk; simp [Own.Rc.refsIn]
      · have hne : Own.RVal.loc k ≠ .loc l := fun h => hlk (Own.RVal.loc.inj h).symm
        simp [Own.Rc.refsIn, hlk, hne]
  have hBal : Own.Rc.Balance H ext
      (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v]) := by
    intro l
    have hh := congrFun hHoldEq l
    simp only [Own.Rc.holdRoots] at hh
    rw [hh, hEdge l, hRefsV l, Own.Rc.dynCount, hHcell l]
    by_cases hlt : l < bs.length
    · simp only [hlt, ↓reduceDIte]
      by_cases hlast : l = bs.length - 1
      · subst hlast; split <;> simp_all <;> omega
      · split <;> simp_all <;> omega
    · simp only [hlt, ↓reduceDIte]
      split <;> simp_all <;> omega
  have hFields2 : ∀ i (hi : i < bs.length),
      let c := base + UInt64.ofNat (24 * i)
      WordAt mem2 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
      WordAt mem2 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1))) := by
    intro i hi
    obtain ⟨hH1, hT1⟩ := hfields1 i hi
    have hcn : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
    have h8i : (base + UInt64.ofNat (24 * i) + 8).toNat = base.toNat + 24 * i + 8 :=
      (addr_toNat (i := 8) (by rw [hcn]; omega)).trans (by rw [hcn])
    have h16i : (base + UInt64.ofNat (24 * i) + 16).toNat = base.toNat + 24 * i + 16 :=
      (addr_toNat (i := 16) (by rw [hcn]; omega)).trans (by rw [hcn])
    refine ⟨hFrameStamp.wordAt hH1 (by rw [h8i]; omega)
              fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h8i] at h1 h2; omega,
            hFrameStamp.wordAt hT1 (by rw [h16i]; omega)
              fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h16i] at h1 h2; omega⟩
  have hLive : Gen.HeapLive H addresses mem2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro l refs mode body hc
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, base + UInt64.ofNat (24 * l), by simp [addresses, hlt], ?_⟩
        have hcn : (base + UInt64.ofNat (24 * l)).toNat = base.toNat + 24 * l := addr_toNat (by omega)
        have hreads := Gen.dynamicHeader_reads (by decide) (by decide) (by decide) (hHdrs2 l hlt)
        obtain ⟨hHeadW, hTailW⟩ := hFields2 l hlt
        refine
          { positive := Nat.zero_lt_one
            bounded := by unfold maxCount; omega
            layout := by rw [hConsLayout]; rfl
            arity := by simp [hConsNobj, hConsNsc]
            shared := by rw [hConsNobj]; exact hConsShared
            nonzero := by
              intro h0
              have := congrArg UInt64.toNat h0
              simp only [UInt64.toNat_zero] at this
              unfold maxClass at hcb0
              omega
            aligned := by rw [hcn]; omega
            fit := by rw [hConsBytes, hcn]; omega
            readable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.readable]; exact (haccCells l hlt j hj).1
            writable := fun j hj => by
              rw [hConsBytes] at hj; rw [hFrameArena.writable]; exact (haccCells l hlt j hj).2
            header := by rw [hConsNobj, hConsClass, hConsTag]; exact hreads.1
            count := by simpa using hreads.2
            fields := fun j val hj => by
              match j with
              | 0 =>
                simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                have hblt : (bs[bs.length - 1 - l]'(by omega)).toNat < Rt.natLimit := by
                  have := (bs[bs.length - 1 - l]'(by omega)).toNat_lt; unfold Rt.natLimit; omega
                refine ⟨byteWord (bs[bs.length - 1 - l]'(by omega)), ?_, by simpa using hHeadW⟩
                simp [Gen.fieldWord, hConsNobj, valueWord, Rt.natWord, hblt, byteWord]
              | 1 =>
                simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
                refine ⟨if l = 0 then nilWord else base + UInt64.ofNat (24 * (l - 1)), ?_, by simpa using hTailW⟩
                by_cases hl0 : l = 0
                · subst hl0
                  simp [Gen.fieldWord, hConsNobj, valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord]
                · simp [Gen.fieldWord, hConsNobj, valueWord, addresses, hl0, show l - 1 < bs.length by omega]
              | _ + 2 => simp at hj }
      · cases hc
    · intro l refs body child hc hmem
      rw [hHcell l] at hc
      split at hc
      · rename_i hlt
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, _, rfl⟩ := hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · split at h2
          · cases h2
          · rename_i hl0
            cases h2
            have hprev := hHcell (l - 1)
            simp only [show l - 1 < bs.length by omega, ↓reduceDIte] at hprev
            exact ⟨1, _, hprev⟩
      · cases hc
    · intro l1 l2 _ _ b1 b2 a1 a2 hc1 hc2 ha1 ha2 hne
      rw [hHcell l1] at hc1; rw [hHcell l2] at hc2
      split at hc1
      · rename_i h1
        split at hc2
        · rename_i h2
          simp only [Option.some.injEq, Own.Cell.live.injEq] at hc1 hc2
          obtain ⟨_, _, rfl⟩ := hc1; obtain ⟨_, _, rfl⟩ := hc2
          simp only [addresses, h1, h2, ↓reduceIte, Option.some.injEq] at ha1 ha2
          subst ha1; subst ha2
          have h1n : (base + UInt64.ofNat (24 * l1)).toNat = base.toNat + 24 * l1 := addr_toNat (by omega)
          have h2n : (base + UInt64.ofNat (24 * l2)).toNat = base.toNat + 24 * l2 := addr_toNat (by omega)
          rw [hConsBytes, h1n, h2n]
          omega
        · cases hc2
      · cases hc1
  have hSlotMem : ∀ s, s ∈ slots ↔ ∃ i < bs.length, s = ⟨base + UInt64.ofNat (24 * i), 3, .live i⟩ := by
    intro s; simp [slots, eq_comm]
  have hbn : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
  have hcw3 : classWords 3 = 3 := rfl
  have hReady2 : Gen.AllocatorReady maxClass H addresses mem2
      (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v]))
      D.ctx base bump' limit slots (fun _ => []) := by
    refine
      { idle :=
          { balance := hBal
            live := hLive
            partition :=
              { bounds := ⟨by rw [hbn]; omega, hbumpLe, hbl0.2.2⟩
                valid := fun s hs => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  dsimp only
                  refine ⟨by omega, by unfold maxClass; omega, by rw [hci]; omega,
                    by rw [hci]; omega, by rw [hci, hcw3, hbn]; omega, by rw [hcw3]; omega, by rw [hcw3]; omega⟩
                bounded := fun s hs => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; dsimp only; unfold maxClass; omega
                disjoint := fun i j si sj hi hj hij => by
                  simp only [slots, List.getElem?_map, Option.map_eq_some_iff] at hi hj
                  obtain ⟨a, ha, rfl⟩ := hi
                  obtain ⟨b, hb, rfl⟩ := hj
                  have hlti : i < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at ha; cases ha
                  have hltj : j < bs.length := Classical.byContradiction fun h => by
                    rw [List.getElem?_eq_none (by simp; omega)] at hb; cases hb
                  rw [List.getElem?_range hlti] at ha; cases ha
                  rw [List.getElem?_range hltj] at hb; cases hb
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  have hcj : (base + UInt64.ofNat (24 * j)).toNat = base.toNat + 24 * j := addr_toNat (by omega)
                  dsimp only
                  rw [hci, hcj, hcw3]; omega
                accounted := fun n h1 h2 => by
                  let i := (n - base.toNat) / 24
                  have hi : i < bs.length := by rw [hbn] at h2; omega
                  have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
                  refine ⟨⟨base + UInt64.ofNat (24 * i), 3, .live i⟩, (hSlotMem _).mpr ⟨i, hi, rfl⟩,
                    by dsimp only; rw [hci]; omega, by dsimp only; rw [hci, hcw3]; omega⟩
                live := fun s hs l hk => by
                  obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
                  cases hk
                  have hcl := hHcell l
                  simp only [hi, ↓reduceDIte] at hcl
                  exact ⟨1, _, hcl, by simp [addresses, hi], by dsimp only; exact hConsClass.symm⟩
                placed := fun l refs body hc => by
                  rw [hHcell l] at hc
                  split at hc
                  · rename_i hlt
                    exact ⟨⟨base + UInt64.ofNat (24 * l), 3, .live l⟩, (hSlotMem _).mpr ⟨l, hlt, rfl⟩, rfl⟩
                  · cases hc
                pending := fun s hs _ _ _ hk => by
                  obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs; cases hk }
            cursors := trivial
            cursor_distinct := List.nodup_nil
            cursor_nonzero := by intro _ h; cases h
            cursor_layout := by intro _ h; cases h
            cursor_access := by intro _ h; cases h
            cursor_class := by intro _ h; cases h
            cursor_scan := by intro _ h; cases h
            cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
            pending_exact := fun s hs _ _ _ => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
            free_exact := fun s hs => by
              obtain ⟨_, _, rfl⟩ := (hSlotMem s).mp hs
              constructor
              · intro h; cases h
              · intro h; cases h
            free_distinct := fun _ => List.nodup_nil
            free_placed := by intro _ _ h; cases h
            free_chains := fun _ => trivial
            free_heads := hFreeHeads2
            head_writable := fun cls hc1 hc2 j hj => by
              rw [hFrameArena.writable]; exact hready1.idle.head_writable cls hc1 hc2 j hj
            head_fit := hready1.idle.head_fit
            context_fit := hcf0
            head_disjoint := fun c hc1 hc2 s hs => by
              obtain ⟨i, hi, rfl⟩ := (hSlotMem s).mp hs
              have hhn := Gen.freeHead_toNat hcf0 hc2
              have hci : (base + UInt64.ofNat (24 * i)).toNat = base.toNat + 24 * i := addr_toNat (by omega)
              dsimp only
              left; unfold maxClass at hc2 hcb0; omega }
        context_lower := hready0.context_lower
        context_before := hcb0
        bump_aligned := hbumpAl
        bump_word := hBumpWord2
        limit_word := hLimWord2
        bump_writable := fun j hj => by rw [hFrameArena.writable]; exact hready1.bump_writable j hj
        arena_access := fun a ha1 ha2 => by
          rw [hFrameArena.readable, hFrameArena.writable]
          exact hready0.arena_access a ha1 ha2 }
  have hBrw : ∀ u ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn []) [v],
      Own.Plain.ReachableFrom H ext u := by
    intro u hu
    cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
    | true =>
      rw [(hBrwT hhd).2.1] at hu
      simp only [List.mem_singleton] at hu; subst hu
      rw [hvForm']
      split
      · exact .imm (by simp [Own.Plain.ImmVal])
      · rename_i hne0
        exact .root (by
          show 0 < (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
            then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1)
          rw [hhd]; simp only [↓reduceIte, hRefsV (bs.length - 1)]
          have : 0 < bs.length := by omega
          simp [this])
    | false => rw [(hBrwF hhd).2.1] at hu; cases hu
  have hNilOfKey : ∀ info, Fir.CtorInfo.ofKey f.fir.ctors nilInfo.key = some info → info.arity = 0 := by
    intro info hofKey
    rw [← Cfg.Rc.generate_ctors fp.generate] at hofKey
    have hEqInfo : info = nilInfo := Option.some.inj (hofKey.symm.trans hNilKey)
    subst hEqInfo; exact hNilArity
  have hUniq : ∀ u ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
      (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [v],
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v]) u := by
    intro u hu
    cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
    | true => rw [(hBrwT hhd).2.2] at hu; cases hu
    | false =>
      have hueq : u = v := (hBrwF hhd).2.2 _ u hu
      subst hueq
      rw [hvForm']
      split
      · intro _ info hofKey; exact hNilOfKey info hofKey
      · rename_i hne0
        have hlt : bs.length - 1 < bs.length := by omega
        have hcl := hHcell (bs.length - 1)
        simp only [hlt, ↓reduceDIte] at hcl
        refine ⟨_, hcl, ?_, ?_, ?_⟩
        · show (if (f.admittedOwn.borrows.getD rootFn []).headD false = true
            then fun l => Own.Rc.refsIn l [v] else fun _ => 0) (bs.length - 1) = 0
          rw [hhd]; rfl
        · rw [hEdge (bs.length - 1)]; simp [show ¬ (bs.length - 1 + 1 < bs.length) by omega]
        · have hownV := (hBrwF hhd).1
          rw [hvForm'] at hownV
          simp only [hne0, ↓reduceIte] at hownV
          rw [hownV]; simp [Own.Rc.refsIn]
  have hRepV : valueWord addresses v = some w := by
    rw [hvForm', hwEq]
    split
    · simp only [valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord, beq_self_eq_true]; rfl
    · rename_i hne0
      have hlt : bs.length - 1 < bs.length := by omega
      simp only [valueWord, addresses, hlt, ↓reduceIte]
  have hNilNe : nilInfo ≠ Fir.arrInfo 0 := fun h => hNilNotArr (by rw [h]; rfl)
  have hConsNe : consInfo ≠ Fir.arrInfo 2 := fun h => hConsNotArr (by rw [h]; rfl)
  have hNilCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) nilInfo :=
    ⟨hNilKey, hNilNotNat, by rw [hNilTag]; decide⟩
  have hConsCtorOk : Rt.Proof.CtorOk (arrTablesOf f.cfg pairs) consInfo :=
    ⟨hConsKey, hConsNotNat, by rw [hConsTag]; decide⟩
  have hArrCtorOk : ArrHeapCtorOk (arrTablesOf f.cfg pairs) H := by
    intro l refs mode body hc
    rw [hHcell l] at hc
    split at hc
    · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      refine ⟨.inl ⟨hConsCtorOk, hConsFl⟩, fun u hu => ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl
      · trivial
      · split
        · exact .inl ⟨hNilCtorOk, hNilFl⟩
        · trivial
    · cases hc
  have hNoArrCell : ∀ l rc m b, H.cell? l = some (.live rc m b) → b.ctor.key ≠ .arr := by
    intro l rc m b hc
    rw [hHcell l] at hc
    split at hc
    · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact hConsNotArr
    · cases hc
  have hArrHeap : ArrHeapState f.cfg pairs H addresses mem2 ext
      (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v])
      D.ctx base bump' limit regionBytes slots (fun _ => []) :=
    ⟨hReady2.toUnified hNoArrCell, hHeapOk, hArrCtorOk, hextent⟩
  have hCellsHeap := CellsHeapState.of_arr hArrHeap
    (PackedLitsAt.of_noArr fun l rc m b hc harr => hNoArrCell l rc m b hc (by rw [harr]; rfl))
  have hNilBox : RawW.AllBoxed (arrRepModel H addresses mem2) (.ctor0 nilInfo) :=
    .ctor (c := nilInfo.key) (fs := []) (by simp [arrRepModel, hNilNe])
      (by simp [arrRepModel, hNilNe]) (by simp)
  have hcellAt : ∀ l (hl : l < bs.length), H.cell? l = some (.live 1 .dyn ⟨consInfo,
      [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
       if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩) := by
    intro l hl; rw [hHcell l]; simp only [hl, ↓reduceDIte]
  have hLocBox : ∀ l, l < bs.length → RawW.AllBoxed (arrRepModel H addresses mem2) (.loc l) := by
    intro l
    induction l with
    | zero =>
      intro hl
      refine .ctor (c := consInfo.key)
        (fs := [.lit (.nat (bs[bs.length - 1 - 0]'(by omega)).toNat),
          if 0 = 0 then .ctor0 nilInfo else .loc (0 - 1)]) ?_ ?_ ?_
      · simp only [arrRepModel]; rw [hcellAt 0 hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · simp only [arrRepModel]; rw [hcellAt 0 hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · intro x hx
        simp only [↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom rfl rfl
        · exact hNilBox
    | succ k ih =>
      intro hl
      refine .ctor (c := consInfo.key)
        (fs := [.lit (.nat (bs[bs.length - 1 - (k + 1)]'(by omega)).toNat),
          if k + 1 = 0 then .ctor0 nilInfo else .loc (k + 1 - 1)]) ?_ ?_ ?_
      · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · simp only [arrRepModel]; rw [hcellAt (k + 1) hl]
        simp only [List.length_cons, List.length_nil, Nat.zero_add, Nat.reduceAdd, beq_iff_eq,
          hConsNe, ↓reduceIte]
      · intro x hx
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact .atom rfl rfl
        · exact ih (by omega)
  have hAllBox : ∀ u ∈ [v], RawW.AllBoxed (arrRepModel H addresses mem2) u := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    rw [hvForm']; split
    · exact hNilBox
    · exact hLocBox _ (by omega)
  have hArrValOk : ∀ u ∈ [v], ArrValueCtorOk (arrTablesOf f.cfg pairs) u := by
    intro u hu; simp only [List.mem_singleton] at hu; subst hu
    rw [hvForm']; split
    · exact .inl ⟨hNilCtorOk, hNilFl⟩
    · trivial
  have hEntrySim := cells_public_entry_eval_sim adm fp.lowerPublic entries hExported huser
    sourceLookup (.cons hDenV .nil) hBal hBrw hUniq (.cons hRepV .nil) hArrValOk hAllBox
    (by simp [hparam1]) hCellsHeap
  have hProgSim := cellsEval_transfer_sim
    (wrapCellsBytesProgram_eval_transfer hwrap rootFn · [w] mem2 D.ctx) hEntrySim
  have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hEntryToRootSim
  exact ⟨_, hComp.mono fun _ _ ⟨_, hret, rfl⟩ => hret.toObserved⟩

end IxCC.Rt.Rc.Proof
