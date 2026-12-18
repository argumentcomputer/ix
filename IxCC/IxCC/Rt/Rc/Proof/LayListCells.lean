import IxCC.Recheck.Rc.CellsBytesReplay
import IxCC.Recheck.Rc.Proof.CellsReplayParts
import IxCC.Rt.Rc.Proof.LayListRc

/-! # Counted-Cells Soundness Bridge for `X86.Exe.Bytes.layList` (`IxCC.Rt.Rc.Proof.LayListCells`)

Bridges the standard-input shell's cell builder (`X86.Exe.Bytes.layList`) into the certified
counted-cells runtime semantics (`Cfg.Rc.Proof.Array.Cells.cells_public_entry_eval_sim`) through
the entry wrappers of `Recheck.RcReplay.wrapCellsBytesProgram`:

1. **Program extension (`wrapCellsBytesProgram_progSim`)**: appending `entryFunc` at `funcs.size`
   preserves every pre-existing function identically (no calling-convention mutation needed because
   counted-cells lowers user functions as `.internal`), so `Lir.eval` is identical on `cx_init`,
   `wrapOfList`, `rootFn`, and all runtime procedures.
2. **`layList` geometry on `Own.Heap true` (`layList_cells_init`)**: transfers `LayListRc.layList_rc_init`
   between `Own.Heap false` and `Own.Heap true` on the empty heap without duplicating any memory-frame
   arithmetic.
3. **Array-using (`cellsUsesNativeBytes = true`) bridge (`bytesArrEntry_sim_fir_cells`)**: runs
   `wrapOfList` (empty immediate `1`, or `OpsListBoxed.ofList_boxed` producing a fresh dynamic
   `.boxed` `ArrCell` in `[bump', limit)`, or `OpsList.ofList_refuses` yielding `.resource .heap`),
   constructs `CellsHeapState` (with `PackedLitsAt` vacuous since the sole array is `.boxed`), and
   tail-calls `rootFn`, simulating `Fir.run` on `firByteArr bs` with post-state `CellsObservedOutput`.
4. **Array-free (`cellsUsesNativeBytes = false`) bridge (`bytesListEntry_sim_fir_cells`)**: re-stamps
   each `List.cons` cell's header in-place to `Rt.Rc.dynamicHeader 2 3 1 1`, builds `listHeapCells`
   on `Own.Heap true` with `PackedLitsAt.of_noArr`, and tail-calls `rootFn`, simulating `Fir.run`
   on `firByteList nilInfo consInfo bs` with post-state `CellsObservedOutput`. -/

set_option autoImplicit false

namespace IxCC.Rt.Rc.Proof

open IxCC.Lir
open IxCC.X86 (Memory Driver)
open IxCC.X86.Exe.Bytes (byteWord nilWord layList)
open IxCC.Rt.Proof (WordAt ListRel addr_toNat firByteList ownTables)
open IxCC.Rt.Rc (maxClass maxCount classWords classBytes dynamicHeader)
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot SlotKind freeHeadAddress
  bumpAddress limitAddress bumpAddress_eq limitAddress_eq)
open IxCC.Rt.Rc.Array
open IxCC.Cfg.Rc.Native
open IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge
open IxCC.Cfg.Rc.Proof.Array
open IxCC.Cfg.Rc.Proof.Array.Cells
open IxCC.Recheck.RcReplay
open IxCC.Sem (Result Sim ClockMono)

/-! ## Section 1: `ProgSim` & `Lir.eval` transfer for `wrapCellsBytesProgram` -/

/-- Decomposition of an accepted `wrapCellsBytesProgram f = some (prog', entryFn, entrySym)`. -/
theorem wrapCellsBytesProgram_spec {f : CellsFront} {prog' : Program} {entryFn : FunId}
    {entrySym : String} (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym)) :
    ∃ rootFn r0Fn sym rf,
      f.cfg.base.exports[0]? = some rootFn ∧
      f.lowered.runtime.roots[0]? = some (r0Fn, sym) ∧
      rootFn ≠ f.lowered.runtime.init ∧
      rootFn ≠ f.lowered.drop ∧
      f.fir.exports[0]? = some rootFn ∧
      (∀ op ∈ Rt.NatCells.natPrims, f.slow.entry op ≠ some rootFn) ∧
      f.lowered.runtime.program.funcs[rootFn]? = some rf ∧
      rf.params.length = 1 ∧ rf.results = 1 ∧
      entryFn = f.lowered.runtime.program.funcs.size ∧
      entrySym = bytesSymbol sym ∧
      prog'.funcs.size = f.lowered.runtime.program.funcs.size + 1 ∧
      prog'.funcs[entryFn]? = some
        (if cellsUsesNativeBytes f.src f.checked then
          bytesArrEntry entrySym (Cfg.Rc.ArrayNative.arrOpWrapperId f.layout 10) rootFn
         else
          bytesListEntry entrySym rootFn) ∧
      (∀ g, g < f.lowered.runtime.program.funcs.size →
        prog'.funcs[g]? = f.lowered.runtime.program.funcs[g]?) ∧
      prog'.funcs[rootFn]? = some rf ∧
      prog'.check = .ok () := by
  unfold wrapCellsBytesProgram at hw
  cases hce : f.cfg.base.exports[0]? with
  | none => simp [hce] at hw
  | some rootFn =>
    cases hrr : f.lowered.runtime.roots[0]? with
    | none => simp [hce, hrr] at hw
    | some p0 =>
      rcases p0 with ⟨r0Fn, sym⟩
      simp only [hce, hrr] at hw
      by_cases hbad : (rootFn == f.lowered.runtime.init || rootFn == f.lowered.drop ||
          f.fir.exports[0]? != some rootFn ||
          Rt.NatCells.natPrims.any (fun op => f.slow.entry op == some rootFn)) = true
      · simp [hbad] at hw
      · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hw
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, List.any_eq_true, not_or, not_exists,
          not_and] at hbad
        obtain ⟨⟨⟨hneInit, hneDrop⟩, hfir0⟩, hnotLib⟩ := hbad
        have hfir0' : f.fir.exports[0]? = some rootFn := Classical.byContradiction hfir0
        cases hrf : f.lowered.runtime.program.funcs[rootFn]? with
        | none => simp [hrf] at hw
        | some rf =>
          simp only [hrf] at hw
          by_cases hpr : (rf.params.length == 1 && rf.results == 1) = true
          · simp only [hpr, ↓reduceIte] at hw
            simp only [Bool.and_eq_true, beq_iff_eq] at hpr
            split at hw
            · rename_i hchk
              simp only [Option.some.injEq, Prod.mk.injEq] at hw
              obtain ⟨rfl, rfl, rfl⟩ := hw
              have hltRoot : rootFn < f.lowered.runtime.program.funcs.size :=
                (Array.getElem?_eq_some_iff.mp hrf).1
              refine ⟨rootFn, r0Fn, sym, rf, rfl, rfl, hneInit, hneDrop, hfir0', hnotLib, hrf,
                hpr.1, hpr.2, rfl, rfl, by simp, ?_, ?_, ?_, hchk⟩
              · exact Array.getElem?_push_size
              · intro g hglt
                rw [Array.getElem?_push_lt hglt, Array.getElem?_eq_getElem hglt]
              · rw [Array.getElem?_push_lt hltRoot, ← Array.getElem?_eq_getElem hltRoot]
                exact hrf
            · cases hw
          · simp [hpr] at hw

/-- `wrapCellsBytesProgram` simulates the original lowered cells program identically at every
pre-existing function `g`. -/
theorem wrapCellsBytesProgram_progSim {f : CellsFront} {prog' : Program} {entryFn : FunId}
    {entrySym : String} (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym))
    (g : FunId) :
    ProgSim { f.lowered.runtime.program with main := g } { prog' with main := g } (fun _ => Eq) := by
  obtain ⟨_, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, hother, -, -⟩ :=
    wrapCellsBytesProgram_spec hw
  refine ⟨rfl, ?_⟩
  intro h F hF
  have hlt : h < f.lowered.runtime.program.funcs.size := (Array.getElem?_eq_some_iff.mp hF).1
  exact ⟨F, (hother h hlt).trans hF, Lir.funcSim_refl F⟩

/-- Exact `Lir.eval` equality between `f.lowered.runtime.program` and `prog'` at any pre-existing
function `g` whenever the original does not go stuck. -/
theorem wrapCellsBytesProgram_eval_transfer {f : CellsFront} {prog' : Program} {entryFn : FunId}
    {entrySym : String} (hw : wrapCellsBytesProgram f = some (prog', entryFn, entrySym))
    (g : FunId) (clock : Nat) (words : List Word) (mem : Memory) (ctx : Word)
    (hreg : Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx ≠ .stuck) :
    Lir.eval { prog' with main := g } clock words mem ctx =
      Lir.eval { f.lowered.runtime.program with main := g } clock words mem ctx :=
  program_eval_transfer (wrapCellsBytesProgram_progSim hw g) clock words mem ctx hreg

/-! ## Section 2: Empty-heap `nc` conversion & `layList_cells_init` -/

/-- Empty-heap `Gen.AllocatorReady` is independent of the `Own.Heap` `natCells` flag. -/
theorem allocatorReady_empty_nc {nc₁ nc₂ : Bool} {mem : Memory} {ctx base bump limit : Word}
    (h : Gen.AllocatorReady maxClass ({} : Own.Heap nc₁) (fun _ => none) mem (fun _ => 0)
      ctx base bump limit [] (fun _ => [])) :
    Gen.AllocatorReady maxClass ({} : Own.Heap nc₂) (fun _ => none) mem (fun _ => 0)
      ctx base bump limit [] (fun _ => []) where
  idle :=
    { balance := fun _ => by simp [Own.Rc.dynCount, Own.Heap.cell?, Own.Rc.edgeCount, Own.Rc.total, Procs.cursorTokens, Procs.flattenPending, Own.Rc.refsIn]
      live := ⟨fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc,
               fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc,
               fun _ _ _ _ _ _ _ _ hc => by simp [Own.Heap.cell?] at hc⟩
      partition :=
        { bounds := h.idle.partition.bounds
          valid := h.idle.partition.valid
          bounded := h.idle.partition.bounded
          disjoint := h.idle.partition.disjoint
          accounted := h.idle.partition.accounted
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
      cursors_placed := fun earlier _ _ hm => by cases earlier <;> simp at hm
      pending_exact := fun _ hs => by cases hs
      free_exact := fun _ hs => by cases hs
      free_distinct := fun _ => List.nodup_nil
      free_placed := fun _ _ hm => by cases hm
      free_chains := fun _ => trivial
      free_heads := h.idle.free_heads
      head_writable := h.idle.head_writable
      head_fit := h.idle.head_fit
      context_fit := h.idle.context_fit
      head_disjoint := fun _ _ _ _ hs => by cases hs }
  context_lower := h.context_lower
  context_before := h.context_before
  bump_aligned := h.bump_aligned
  bump_word := h.bump_word
  limit_word := h.limit_word
  bump_writable := h.bump_writable
  arena_access := h.arena_access

/-- Counted-cells (`Own.Heap true`) variant of `LayListRc.layList_rc_init`. -/
theorem layList_cells_init {D : Driver} {mem0 : Memory} {base limit : Word}
    (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    let bump' : Word := base + UInt64.ofNat (24 * bs.length)
    bump'.toNat = base.toNat + 24 * bs.length ∧
    bump'.toNat ≤ limit.toNat ∧
    bump'.toNat % 8 = 0 ∧
    w = (if bs.length = 0 then nilWord else base + UInt64.ofNat (24 * (bs.length - 1))) ∧
    ListAt mem1 w (bs.map byteWord) (revCells base bs.length) ∧
    (∀ i (hi : i < bs.length),
      let c := base + UInt64.ofNat (24 * i)
      WordAt mem1 (c + 8) (byteWord (bs[bs.length - 1 - i]'(by omega))) ∧
      WordAt mem1 (c + 16) (if i = 0 then nilWord else base + UInt64.ofNat (24 * (i - 1)))) ∧
    Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem1 (fun _ => 0)
      D.ctx bump' bump' limit [] (fun _ => []) ∧
    ArrayAllocator mem1 D.ctx bump' bump' limit (fun _ => []) ∧
    (∀ c ∈ revCells base bs.length, SrcApart D.ctx bump' bump' limit (fun _ => []) c 24) ∧
    (∀ a : Word, a.toNat < D.region.toNat + 24 → mem1.bytes a = mem0.bytes a) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, hready1, h8, h9, h10⟩ :=
    layList_rc_init hreg hctxLo (allocatorReady_empty_nc hready0) hlay
  exact ⟨h1, h2, h3, h4, h5, h6, allocatorReady_empty_nc hready1, h8, h9, h10⟩

/-- Step a `bytesArrEntry` call to `wrapFn` and tail-call `rootFn` when `prog'.funcs[rootFn]? = some rf`. -/
private theorem bytesArrEntry_step_call_cells {prog' : Program} {entryFn rootFn wrapFn : FunId}
    {sym : String} {rf : Func} {w : Word} {mem1 : Memory} {ctx : Word}
    (hEntry : prog'.funcs[entryFn]? = some (bytesArrEntry sym wrapFn rootFn))
    (hRoot : prog'.funcs[rootFn]? = some rf)
    (hRootParams : rf.params.length = 1)
    {k' : Nat} {resW : Lir.Outcome}
    (hEvalWrap : Lir.eval { prog' with main := wrapFn } k' [w] mem1 ctx = resW)
    (hWrapRes : (∃ res, resW = .resource res) ∨ (∃ r mem2, resW = .ok ([r], mem2))) :
    (∀ {α : Type} {R : α → (List Word × Memory) → Prop} (src : Nat → Sem.Result α),
      Sem.Sim R id src (fun k => Lir.eval { prog' with main := entryFn } k [w] mem1 ctx)) ∨
    (∃ r mem2, resW = .ok ([r], mem2) ∧
      Sem.Sim Eq id
        (fun k => Lir.eval { prog' with main := rootFn } k [r] mem2 ctx)
        (fun k => Lir.eval { prog' with main := entryFn } k [w] mem1 ctx)) := by
  have hInitEntry : State.initial { prog' with main := entryFn } [w] mem1 ctx =
      some { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] } := by
    simp [State.initial, enter, hEntry, bytesArrEntry, bindParams]
  cases hWrapInit : State.initial { prog' with main := wrapFn } [w] mem1 ctx with
  | none =>
    simp only [Lir.eval, hWrapInit] at hEvalWrap
    rcases hWrapRes with ⟨_, h⟩ | ⟨_, _, h⟩ <;> rw [← hEvalWrap] at h <;> cases h
  | some sWrap =>
    have hEnterWrap : ∃ frWrap, enter prog' wrapFn [w] = some frWrap ∧
        sWrap = { mem := mem1, ctx, stack := [frWrap] } := by
      unfold State.initial at hWrapInit
      change ((enter prog' wrapFn [w]).bind fun fr => some { mem := mem1, ctx, stack := [fr] }) = some sWrap at hWrapInit
      cases he : enter prog' wrapFn [w] with
      | none => rw [he] at hWrapInit; cases hWrapInit
      | some frW =>
        rw [he] at hWrapInit
        simp only [Option.bind_some, Option.some.injEq] at hWrapInit
        exact ⟨frW, rfl, hWrapInit.symm⟩
    obtain ⟨frWrap, hEnterW, hsWrap⟩ := hEnterWrap
    have hCallStep : semStep { prog' with main := entryFn }
        (State.mk mem1 ctx [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
        .next (State.mk mem1 ctx
          (frWrap :: [{ fn := entryFn, label := 0, pos := 1,
                        env := ({} : Env).insert 0 w, dsts := [1] }])) true := by
      have hBlk : (bytesArrEntry sym wrapFn rootFn).blocks[0]? =
          some { body := #[.call [1] wrapFn [.v 0]], term := .tail rootFn [.v 1] } := rfl
      have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by
        simp [evalArgs, Arg.eval]
      have hEnt : enter { prog' with main := entryFn } wrapFn [w] = some frWrap := hEnterW
      unfold semStep Lir.step
      simp only [hEntry, hBlk]
      simp [hArgs, hEnt, Step.toSem]
    have hReachWrap : Sem.Reaches (semStep prog') sWrap k' resW := by
      have hr : Sem.Reaches (semStep { prog' with main := wrapFn }) sWrap k'
          (Lir.eval { prog' with main := wrapFn } k' [w] mem1 ctx) :=
        (Lir.runs_eval hWrapInit) k'
      rw [hEvalWrap] at hr
      exact hr
    rcases hWrapRes with ⟨res, hres⟩ | ⟨r, mem2, hok⟩
    · left
      subst hres
      have hLift : Sem.Reaches (semStep { prog' with main := entryFn })
          { mem := mem1, ctx,
            stack := frWrap :: [{ fn := entryFn, label := 0, pos := 1,
                                  env := ({} : Env).insert 0 w, dsts := [1] }] }
          k' (.resource res) := by
        rw [hsWrap] at hReachWrap
        exact reaches_frame_fail hReachWrap (by simp) _
      intro α R src
      refine sim_of_reaches_resource hInitEntry (c := k' + 1) (r := res) (fun k => ?_) src
      rw [show k + (k' + 1) = (k + k') + 1 by omega]
      exact .charge hCallStep (hLift.mono (by intro h; cases h) (by omega))
    · right
      subst hok
      have hBindRet : bindParams (({} : Env).insert 0 w) [1] [r] =
          some ((({} : Env).insert 0 w).insert 1 r) := by
        simp [bindParams]
      rw [hsWrap] at hReachWrap
      obtain ⟨cCall, _, hStarCall⟩ := reaches_frame_ok hReachWrap (by simp)
        { fn := entryFn, label := 0, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] } [] hBindRet
      obtain ⟨p0, hp0⟩ : ∃ p0, rf.params = [p0] := by
        cases hps : rf.params with
        | nil => simp [hps] at hRootParams
        | cons x xs =>
          cases xs with
          | nil => exact ⟨x, rfl⟩
          | cons _ _ => simp [hps] at hRootParams
      have hBindRoot : bindParams {} rf.params [r] = some (({} : Env).insert p0 r) := by
        simp [hp0, bindParams]
      have hTail := star_tail1 (p := { prog' with main := entryFn })
        (fn := entryFn) (lbl := 0) (f := bytesArrEntry sym wrapFn rootFn)
        (gFunc := rf)
        (blk := { body := #[.call [1] wrapFn [.v 0]], term := .tail rootFn [.v 1] })
        (g := rootFn) (arg := .v 1) (val := r)
        (env := (({} : Env).insert 0 w).insert 1 r)
        (calleeEnv := ({} : Env).insert p0 r) (mem := mem2) (ctx := ctx)
        hEntry rfl rfl (by simp [Arg.eval]) hRoot hBindRoot
      have hInitRoot : State.initial { prog' with main := rootFn } [r] mem2 ctx =
          some { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 r }] } := by
        simp [State.initial, enter, hRoot, hBindRoot]
      have hStarFull : Sem.Star (semStep { prog' with main := entryFn })
          { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
          (1 + cCall + 1)
          { mem := mem2, ctx, stack := [{ fn := rootFn, label := 0, pos := 0, env := ({} : Env).insert p0 r }] } := by
        have h1 : Sem.Star (semStep { prog' with main := entryFn })
            { mem := mem1, ctx, stack := [{ fn := entryFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
            (cCall + 1)
            { mem := mem2, ctx, stack := [{ fn := entryFn, label := 0, pos := 1, env := (({} : Env).insert 0 w).insert 1 r }] } :=
          .charge hCallStep hStarCall
        simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using h1.trans hTail
      exact ⟨r, mem2, rfl, sim_of_star_to_initial hInitEntry hInitRoot hStarFull⟩

/-! ## Section 3: Array-using (`cellsUsesNativeBytes = true`) counted-cells bridge -/

private theorem den_byteLits_cells {H : Own.Heap true} :
    ∀ bs : List UInt8,
      Sem.Forall2 (Own.Proof.Den H) (bs.map fun b => Own.RVal.lit (.nat b.toNat))
        (bs.map fun b => Fir.Val.lit (.nat b.toNat))
  | [] => .nil
  | b :: bs => .cons (Own.Proof.den_lit H (.nat b.toNat)) (den_byteLits_cells bs)

private theorem allBoxed_byteLits_cells {H : Own.Heap true} {addresses : AddressMap} {mem : Memory} :
    ∀ bs : List UInt8,
      ∀ v ∈ bs.map fun b => Own.RVal.lit (.nat b.toNat),
        RawW.AllBoxed (arrRepModel H addresses mem) v := by
  intro bs v hv
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv
  exact .atom rfl rfl

private theorem alloc_cell_none_cells {H : Own.Heap true} {mode : Own.AllocPol} {body : Own.Body}
    {l : Nat} (hlt : H.size < l) :
    (H.alloc mode body).2.cell? l = none := by
  unfold Own.Heap.alloc Own.Heap.cell?
  apply Array.getElem?_eq_none
  rw [Array.size_push]
  unfold Own.Heap.size at hlt
  omega

/-- Single-cell unified heap invariant at `Own.Heap true` for a freshly allocated non-empty boxed
byte array at location `0`, address `b`, class `cls`, capacity `cap`, with `refs = 1` and empty
free lists. -/
private theorem singleArrCell_ready_cells {mem : Memory} {ctx base bump limit b : Word}
    {cls cap : Nat} {bs : List UInt8}
    (hne : 0 < bs.length)
    (hcell : ArrCell mem b 1 cls cap .boxed (bs.map byteWord))
    (halloc : ArrayAllocator mem ctx base bump limit (fun _ => []))
    (hloc : Allocated base bump (fun _ => []) b (classBytes cls))
    (hstep : ∀ x, base.toNat ≤ x → x < bump.toNat → b.toNat ≤ x ∧ x < b.toNat + classBytes cls) :
    let H : Own.Heap true :=
      (({} : Own.Heap true).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩).2
    let addresses : AddressMap := fun l => if l = 0 then some b else none
    UnifiedAllocatorReady H addresses mem (fun l => if l = 0 then 1 else 0)
      ctx base bump limit [⟨b, cls, .live 0⟩] (fun _ => []) := by
  intro H addresses
  have hHcell : ∀ l, H.cell? l =
      if l = 0 then some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun b => .lit (.nat b.toNat)⟩)
      else none := by
    intro l
    cases l with
    | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
    | succ k => exact alloc_cell_none_cells (H := ({} : Own.Heap true)) (by simp [Own.Heap.size])
  have hcls1 : 1 ≤ cls := by have := hcell.shell.cls_lo; unfold minArrayClass at this; omega
  have hclsMax : cls ≤ maxClass := hcell.shell.cls_hi
  have hedge : ∀ l, Own.Rc.edgeCount H l = 0 := by
    intro l
    have h0 : Own.Rc.refsIn l (bs.map fun b => Own.RVal.lit (.nat b.toNat)) = 0 :=
      Own.Plain.refsIn_zero_of_avoid fun v hv => by
        obtain ⟨b, _, rfl⟩ := List.mem_map.mp hv; intro h; cases h
    show Own.Rc.total (Own.Rc.fieldRefs l) ((({} : Own.Heap true).alloc .rc _).2.cells).toList = 0
    simp [Own.Heap.alloc, Own.Rc.total, Own.Rc.fieldRefs, h0]
  refine
    { idle :=
        { balance := fun k => by
            cases k with
            | zero => simp [Own.Rc.dynCount, hHcell 0, hedge 0, unifiedCursorTokens, Own.Rc.refsIn]
            | succ k => simp [Own.Rc.dynCount, hHcell (k + 1), hedge (k + 1), unifiedCursorTokens, Own.Rc.refsIn]
          fields_live := fun l refs body child hc hmem => by
            rw [hHcell l] at hc
            split at hc
            · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨_, _, rfl⟩ := hc
              obtain ⟨b', _, hb'⟩ := List.mem_map.mp hmem
              cases hb'
            · cases hc
          bounds := ⟨halloc.base_le_bump, halloc.bump_le_limit, halloc.limit_fit⟩
          slot_valid := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨hcls1, hclsMax, hcell.shell.aligned, hcell.shell.nonzero, hloc.1, hloc.2.1⟩
          slot_disjoint := fun i j si sj hi hj hij => by
            cases i <;> cases j
            · exact absurd rfl hij
            · simp at hj
            · simp at hi
            · simp at hi
          slot_accounted := fun n h1 h2 =>
            ⟨⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, hstep n h1 h2⟩
          slot_live := fun s hs l hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
            exact ⟨1, _, by rw [hHcell 0]; rfl, rfl,
              .arr (by simp) (by simpa using hne) .boxed trivial cap
                (bs.map byteWord) hcell (arrElemRel_byteWords addresses bs)⟩
          placed := fun l refs mode body hc => by
            rw [hHcell l] at hc
            split at hc
            · rename_i hl; subst hl
              simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
              obtain ⟨rfl, rfl, rfl⟩ := hc
              exact ⟨rfl, ⟨b, cls, .live 0⟩, List.mem_singleton.mpr rfl, rfl⟩
            · cases hc
          slot_pending := fun s hs _ _ _ hk => by
            simp only [List.mem_singleton] at hs; subst hs; cases hk
          cursors := trivial
          cursor_distinct := List.nodup_nil
          cursors_placed := by intro earlier _ _ h; cases earlier <;> simp at h
          pending_exact := fun s hs _ _ _ => by
            simp only [List.mem_singleton] at hs; subst hs
            constructor
            · intro h; cases h
            · rintro ⟨earlier, _, _, h, _⟩; cases earlier <;> simp at h
          free_exact := fun s hs => by
            simp only [List.mem_singleton] at hs; subst hs
            exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
          free_distinct := fun _ => List.nodup_nil
          free_placed := by intro _ _ h; cases h
          free_chains := fun _ => trivial
          free_heads := halloc.free_heads
          head_writable := halloc.head_writable
          context_lower := halloc.context_lower
          context_fit := halloc.context_fit
          context_before := halloc.context_before }
      bump_aligned := halloc.bump_aligned
      bump_word := halloc.bump_word
      limit_word := halloc.limit_word
      bump_writable := halloc.bump_writable
      arena_access := halloc.arena_access }

/-- Transfer a `Lir.eval` result from `cellsPtrEqStage ... main` to `f.lowered.runtime.program`
at `target = wrapFn`, using `cells_ptrEq_inlined_eval_sim`. -/
private theorem cellsStage_ofList_fns {F : Fir.Program} {P : Cfg.Rc.Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {rs : List (Fir.FunId × String)} {ll : ListLayout} (wrapFn : Nat) :
    let raw := cellsPtrEqStage F P pairs borrows slow rs wrapFn ll
    let l := layoutOf P
    let s := Cfg.Rc.ArrayNative.staticFns l
    raw.funcs[Cfg.Rc.ArrayNative.arrOpWrapperId l 10]? = some (wrapOfList s.boxed) ∧
    raw.funcs[s.boxed.ofList]? = some (Ops.ofList s.boxed.ops .boxed) ∧
    Rt.Rc.Array.FnsOk raw s.boxed.ops .boxed := by
  intro raw l s
  let srcFuncs := (List.range P.base.size).map
    (cellsPtrEqSource F P pairs borrows slow)
  have hlen : srcFuncs.length = l.sourceCount := by simp [srcFuncs, l, layoutOf]
  have hWrapOk := arrRaw_wrapperOk (l := l) (funcs := srcFuncs) hlen wrapFn ll
  have hRawEq : raw = cellsRawProgram l (consumed P pairs) rs srcFuncs wrapFn ll := rfl
  obtain ⟨wrapFn', wf', hEqId, hEqWf, hRawWrap⟩ := hWrapOk.wrapperBoxed .ofList (by decide)
  have hWrapIdEq : wrapFn' = Cfg.Rc.ArrayNative.arrOpWrapperId l 10 := by
    simp only [Cfg.Rc.ArrayNative.arrStaticOpId, arrOpIndex, Option.map_some, Option.some.injEq] at hEqId
    exact hEqId.symm
  subst hWrapIdEq
  have hWfEq : wf' = wrapOfList s.boxed :=
    Option.some.inj (by simpa [arrOpWrapperFunc, s] using hEqWf.symm)
  subst hWfEq
  rw [hRawEq]
  refine ⟨cellsRawProgram_of_public hRawWrap rfl,
    cellsRawProgram_of_public hWrapOk.ofList rfl,
    { inc := cellsRawProgram_of_public hWrapOk.fns.inc rfl
      dec := cellsRawProgram_of_public hWrapOk.fns.dec rfl
      classFor := cellsRawProgram_of_public hWrapOk.fns.classFor rfl
      classWords := cellsRawProgram_of_public hWrapOk.fns.classWords rfl
      alloc := cellsRawProgram_of_public hWrapOk.fns.alloc rfl
      copy := cellsRawProgram_of_public hWrapOk.fns.copy rfl
      incs := cellsRawProgram_of_public hWrapOk.fns.incs rfl }⟩

/-- **Counted-cells array-using (`cellsUsesNativeBytes = true`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `bytesArrEntry` in
`wrapCellsBytesProgram f` simulates `Fir.run f.fir` on `[firByteArr bs]` with post-state
`CellsObservedOutput`. -/
theorem bytesArrEntry_sim_fir_cells {cfg : Recheck.Config} {ll : ListLayout}
    {f : CellsFront} {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    (hgen : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg)
    (harr : cellsUsesNativeBytes f.src f.checked = true)
    {prog' : Program} {entryFn : FunId} {entrySym : String}
    (hwrap : wrapCellsBytesProgram f = some (prog', entryFn, entrySym))
    {rootFn : FunId} (hcfg0 : f.cfg.base.exports[0]? = some rootFn)
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
    {D : Driver} (hreg : D.ctx = D.region + 64) (hctxLo : 64 ≤ D.ctx.toNat)
    {mem0 : Memory} {base limit : Word} {regionBytes : Nat}
    (hready0 : Gen.AllocatorReady maxClass ({} : Own.Heap true) (fun _ => none) mem0 (fun _ => 0)
      D.ctx base base limit [] (fun _ => []))
    (hextent : limit.toNat - base.toNat ≤ regionBytes)
    {bs : List UInt8} {bytes' : Word → UInt8} {w : Word}
    (hlay : layList D mem0.bytes bs = some (bytes', w)) :
    let mem1 : Memory := ⟨bytes', mem0.readable, mem0.writable⟩
    let bump' : Word := base + UInt64.ofNat (24 * bs.length)
    ∃ clockMap : Nat → Nat,
      Sem.Sim (CellsObservedOutput f.cfg pairs D.ctx bump' limit regionBytes)
        clockMap
        (fun clock => Fir.run f.fir clock rootFn [firByteArr bs])
        (fun clock => Lir.eval { prog' with main := entryFn } clock [w] mem1 D.ctx) := by
  intro mem1 bump'
  obtain ⟨rootFn', _, sym, rf, hcfg0', _, _, _, hfir0', hnotLib, hrf, hrfParams, _, _, _, _,
    hEntryFunc, _, hRoot', _⟩ := wrapCellsBytesProgram_spec hwrap
  rw [hcfg0] at hcfg0'; cases hcfg0'
  simp only [harr, ↓reduceIte] at hEntryFunc
  have hExported : rootFn ∈ f.fir.exports := List.mem_of_getElem? hfir0'
  have hUser : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true :=
    userSet_of_export hExported hnotLib
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, _, hlist1, _, hready1, halloc1, hapart, _⟩ :=
    layList_cells_init hreg hctxLo hready0 hlay
  let wrapFn := Cfg.Rc.ArrayNative.arrOpWrapperId (layoutOf f.cfg) 10
  have hLayoutEq : f.layout = layoutOf f.cfg := rfl
  rw [hLayoutEq] at hEntryFunc
  let rs := Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg)
  let raw := cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow rs wrapFn ll
  obtain ⟨hRawWrap0, hRawOfList0, hRawFns0⟩ :=
    cellsStage_ofList_fns (F := f.fir) (P := f.cfg) (pairs := pairs)
      (borrows := f.admittedOwn.borrows) (slow := f.slow) (rs := rs) (ll := ll) wrapFn
  have hRawWrap' : raw.funcs[wrapFn]? = some (wrapOfList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed) := hRawWrap0
  have hRawOfList : raw.funcs[(Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ofList]? =
      some (Ops.ofList (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ops .boxed) := hRawOfList0
  have hRawFns : Rt.Rc.Array.FnsOk raw (Cfg.Rc.ArrayNative.staticFns (layoutOf f.cfg)).boxed.ops .boxed := hRawFns0
  have hRawMain : raw.main = wrapFn := rfl
  have hprogExact := (cells_lowerPublic_exact adm hlow).1
  have hRawSim : Sem.Sim Eq (Cfg.Rc.ArrayInline.arrLoweredClock f.lowered.runtime.program)
      (fun clock => Lir.eval raw clock [w] mem1 D.ctx)
      (fun clock => Lir.eval { f.lowered.runtime.program with main := wrapFn } clock [w] mem1 D.ctx) :=
    cells_ptrEq_inlined_eval_sim adm.lowered.1 hprogExact wrapFn [w] mem1 D.ctx
  have hWrapXfer : ∀ k, Lir.eval { f.lowered.runtime.program with main := wrapFn } k [w] mem1 D.ctx ≠ .stuck →
      Lir.eval { prog' with main := wrapFn } k [w] mem1 D.ctx =
        Lir.eval { f.lowered.runtime.program with main := wrapFn } k [w] mem1 D.ctx :=
    fun k hreg' => wrapCellsBytesProgram_eval_transfer hwrap wrapFn k [w] mem1 D.ctx hreg'
  have hRootXfer : ∀ r m k, Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m D.ctx ≠ .stuck →
      Lir.eval { prog' with main := rootFn } k [r] m D.ctx =
        Lir.eval { f.lowered.runtime.program with main := rootFn } k [r] m D.ctx :=
    fun r m k hreg' => wrapCellsBytesProgram_eval_transfer hwrap rootFn k [r] m D.ctx hreg'
  cases bs with
  | nil =>
    cases hlist1 with
    | nil hwOdd =>
      have hRawOk : Lir.eval raw 0 [w] mem1 D.ctx = .ok ([1], mem1) := by
        have hInitRaw : State.initial raw [w] mem1 D.ctx =
            some (State.mk mem1 D.ctx [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) := by
          simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
        have hStep1 : semStep raw (State.mk mem1 D.ctx [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }]) =
            .next (State.mk mem1 D.ctx [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) false := by
          simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval, hwOdd, takeEdge, evalArgs, bindParams, Step.toSem]
        have hStep2 : semStep raw (State.mk mem1 D.ctx [{ fn := wrapFn, label := 1, pos := 0, env := ({} : Env).insert 0 w }]) =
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
      · rcases bytesArrEntry_step_call_cells hEntryFunc hRoot' hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hr1, hm1] at hok
        rcases bytesArrEntry_step_call_cells hEntryFunc hRoot' hrfParams hok (.inr ⟨1, mem1, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          have hUniq : ∀ v ∈ Own.Plain.selectUniqueVals (f.admittedOwn.borrows.getD rootFn [])
              (f.admittedOwn.uniqs.getD rootFn ([], false)).1 [Own.RVal.ctor0 (Fir.arrInfo 0)],
              Own.Plain.UniqVal f.fir.ctors ({} : Own.Heap true) (fun _ => 0)
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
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
              rw [Cfg.Rc.generate_ctors hgen] at hno
              simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hno
              obtain ⟨c, hc, hck⟩ := hmem
              exact absurd hck (hno c hc)
          have hHold0 : Own.Rc.holdRoots (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) =
              fun _ => 0 := by
            obtain ⟨hEq, _, _⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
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
                (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]))
              D.ctx bump' bump' limit [] (fun _ => []) := by
            rw [hHold0]
            exact hready1.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
          have hbn0 : bump'.toNat = base.toNat := by simp [bump']
          have hCellsHeap : CellsHeapState f.cfg pairs ({} : Own.Heap true) (fun _ => none) mem1 (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)])
              D.ctx bump' bump' limit regionBytes [] (fun _ => []) :=
            CellsHeapState.of_arr
              ⟨hReadyUni, Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, by rw [hbn0]; exact hextent⟩
              (PackedLitsAt.of_noArr fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
          have hBal : Own.Rc.Balance ({} : Own.Heap true) (fun _ => 0)
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [Own.RVal.ctor0 (Fir.arrInfo 0)]) := by
            intro l
            have h0 := congrFun hHold0 l
            simp only [Own.Rc.holdRoots, Nat.zero_add] at h0
            simp [Own.Rc.dynCount, Own.Heap.cell?, Own.Rc.edgeCount, Own.Rc.total, h0]
          have hBrw : ∀ v ∈ Own.Plain.selectBorrowedVals (f.admittedOwn.borrows.getD rootFn []) [.ctor0 (Fir.arrInfo 0)],
              Own.Plain.ReachableFrom ({} : Own.Heap true) (fun _ => 0) v := by
            intro v hv
            obtain ⟨_, hbrwT, hbrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.ctor0 (Fir.arrInfo 0))
            cases hhd : (f.admittedOwn.borrows.getD rootFn []).headD false with
            | true =>
              rw [(hbrwT hhd).2.1] at hv
              simp only [List.mem_singleton] at hv; subst hv
              exact .imm (by simp [Own.Plain.ImmVal])
            | false => rw [(hbrwF hhd).2.1] at hv; cases hv
          have hAllBox : ∀ v ∈ [Own.RVal.ctor0 (Fir.arrInfo 0)],
              RawW.AllBoxed (arrRepModel ({} : Own.Heap true) (fun _ => none) mem1) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            exact .arr (k := none) (xs := []) (by simp [arrRepModel]) (fun _ h => by cases h) (fun _ h => by cases h)
          have hRepEmpty : ListRel (fun v w => valueWord (fun _ => none) v = some w)
              [Own.RVal.ctor0 (Fir.arrInfo 0)] [1] :=
            .cons (by simp [valueWord, Rt.ctor0Word, Fir.arrInfo, Fir.CtorInfo.arity]) .nil
          have hEntrySim := cells_public_entry_eval_sim adm hlow entries hExported hUser sourceLookup
            (.cons (Own.Proof.den_ctor0 ({} : Own.Heap true) (Fir.arrInfo 0)) .nil) hBal hBrw hUniq
            hRepEmpty
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; exact .inr rfl)
            hAllBox (by simp [hparam1]) hCellsHeap
          have hProgSim := eval_transfer_sim (hRootXfer 1 mem1) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => hret.toObserved⟩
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
        some { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] } := by
      simp [State.initial, enter, hRawMain, hRawWrap', wrapOfList, bindParams]
    have hWrapToBlock2 : Sem.Star (semStep raw)
        { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
        0
        { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 2, pos := 0, env := ({} : Env).insert 0 w }] } := by
      refine .free ?_ (.refl _)
      simp [semStep, Lir.step, hRawWrap', wrapOfList, Procs.v, Procs.i, Procs.to, Arg.eval, hwEven, takeEdge, evalArgs, bindParams, Step.toSem]
    by_cases hFits : bs.length ≤ ElemKind.boxed.maxCap ∧
        AllocRoom bump' limit (fun _ => []) .boxed bs.length
    · obtain ⟨hCap, hRoom⟩ := hFits
      obtain ⟨b, mem2, bump2, lists2, hRetOf, hCell, hAlloc2, hLoc, _, _, _, hStep⟩ :=
        ofList_boxed_step hRawOfList hRawFns halloc1 hlist1 hapart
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
      · rcases bytesArrEntry_step_call_cells hEntryFunc hRoot' hrfParams hres (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h
      · rw [hrEq, hm2Eq] at hok
        rcases bytesArrEntry_step_call_cells hEntryFunc hRoot' hrfParams hok (.inr ⟨b, mem2, rfl⟩) with
          hSimFail | ⟨r', m2', heqOk, hCallSim⟩
        · exact ⟨id, hSimFail _⟩
        · simp only [Sem.Result.ok.injEq, Prod.mk.injEq, List.cons.injEq, and_true] at heqOk
          obtain ⟨rfl, rfl⟩ := heqOk
          let H : Own.Heap true :=
            (({} : Own.Heap true).alloc .rc ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩).2
          let addresses : AddressMap := fun l => if l = 0 then some b else none
          let ext : Nat → Nat := if (f.admittedOwn.borrows.getD rootFn []).headD false
            then fun l => Own.Rc.refsIn l [.loc 0] else fun _ => 0
          obtain ⟨hHoldEq, hBrwT, hBrwF⟩ := single_arg_ownership (f.admittedOwn.borrows.getD rootFn []) (.loc 0)
          have hHold1 : Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) =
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
          have hReadyUni0 := singleArrCell_ready_cells hne hCell hAlloc2 hLoc hStepAcc
          have hReadyUni : UnifiedAllocatorReady H addresses mem2
              (Own.Rc.holdRoots ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]))
              D.ctx bump' bump2 limit [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) := by
            rw [hHold1]; exact hReadyUni0
          have hHcell : ∀ l, H.cell? l = if l = 0 then
              some (.live 1 .dyn ⟨Fir.arrInfo bs.length, bs.map fun x => .lit (.nat x.toNat)⟩) else none := by
            intro l
            cases l with
            | zero => exact Own.Proof.alloc_cell .rc ({} : Own.Heap true) _
            | succ k => exact alloc_cell_none_cells (H := ({} : Own.Heap true)) (by simp [Own.Heap.size])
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
          have hLiveBox : LiveArrKind addresses mem2 0 .boxed :=
            LiveArrKind.of_arrCell (by simp [addresses]) hCell
          have hPacked : PackedLitsAt H addresses mem2 := by
            intro l w rc m body hc _ hpk
            rw [hHcell l] at hc
            split at hc
            · rename_i hl0; subst hl0
              cases LiveArrKind.unique hLiveBox hpk
            · cases hc
          have hbnArr : bump'.toNat = base.toNat + 24 * bs.length := hbumpNat
          have hCellsHeap : CellsHeapState f.cfg pairs H addresses mem2 ext
              (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0])
              D.ctx bump' bump2 limit regionBytes [⟨b, allocClass .boxed bs.length, .live 0⟩] (fun _ => []) :=
            CellsHeapState.of_arr ⟨hReadyUni, hHeapOk, hCtorOk, by omega⟩ hPacked
          have hBal : Own.Rc.Balance H ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [.loc 0]) := by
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
          have hDen0 : Own.Proof.Den H (.loc 0) (firByteArr bs) := by
            have hNotNat : Own.natCellAt true Own.AllocPol.rc.mode
                ⟨Fir.arrInfo bs.length, bs.map fun b => Own.RVal.lit (.nat b.toNat)⟩ = none := by
              cases bs' with
              | nil =>
                simp only [bs, List.length_singleton, List.map_singleton, Own.natCellAt,
                  Own.natCell?, ite_eq_right_iff, and_imp]
                intro hc _
                have htag := congrArg Fir.CtorInfo.tag hc
                simp [Fir.arrInfo, Own.natInfo] at htag
              | cons _ _ => rfl
            simpa [H, Own.Heap.alloc, firByteArr] using
              Own.Proof.den_allocN .rc ({} : Own.Heap true) (Fir.arrInfo bs.length)
                (den_byteLits_cells bs) hNotNat
          have hDen : Sem.Forall2 (Own.Proof.Den H) [.loc 0] [firByteArr bs] :=
            .cons hDen0 .nil
          have hAllBox : ∀ v ∈ [Own.RVal.loc 0], RawW.AllBoxed (arrRepModel H addresses mem2) v := by
            intro v hv; simp only [List.mem_singleton] at hv; subst hv
            have hKind : cellShapeElemKind addresses mem2 0 = .boxed :=
              cellShapeElemKind_of_liveArrKind hLiveBox
            refine .arr (k := some .boxed) (xs := bs.map fun x => .lit (.nat x.toNat)) ?_
              (fun _ hk => Option.some.inj hk.symm) (allBoxed_byteLits_cells bs)
            simp only [arrRepModel, hHcell 0, List.length_map, beq_self_eq_true, ↓reduceIte, hKind]
          have hRepArr : ListRel (fun v w => valueWord addresses v = some w) [.loc 0] [b] :=
            .cons (by simp [valueWord, addresses]) .nil
          have hEntrySim := cells_public_entry_eval_sim adm hlow entries hExported hUser sourceLookup
            hDen hBal hBrw hUniq hRepArr
            (fun v hv => by simp only [List.mem_singleton] at hv; subst hv; trivial)
            hAllBox (by simp [hparam1]) hCellsHeap
          have hProgSim := eval_transfer_sim (hRootXfer b mem2) hEntrySim
          have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hCallSim
          exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => hret.toObserved⟩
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
        have hRefOf := ofList_refuses hRawOfList hRawFns halloc1 hlist1
          (by simpa only [bs, List.length_map] using hbsLt64)
          (by simpa only [bs, List.length_map] using hRefused)
          [{ fn := wrapFn, label := 2, pos := 1, env := ({} : Env).insert 0 w, dsts := [1] }] 0
        simp only [List.length_map, Nat.zero_add] at hRefOf
        have hR : Sem.Reaches (semStep raw)
            { mem := mem1, ctx := D.ctx, stack := [{ fn := wrapFn, label := 0, pos := 0, env := ({} : Env).insert 0 w }] }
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
        rcases bytesArrEntry_step_call_cells hEntryFunc hRoot' hrfParams hFailProg (.inl ⟨res, rfl⟩) with
          hSimFail | ⟨_, _, h, _⟩
        · exact ⟨id, hSimFail _⟩
        · cases h

/-! ## Section 4: Array-free (`cellsUsesNativeBytes = false`) counted-cells bridge -/

/-- Inductive dynamic-RC `Own.Heap true` and head `Own.RVal` representing `bs : List UInt8`. -/
def listHeapCells (nilInfo consInfo : Fir.CtorInfo) : List UInt8 → Own.Heap true × Own.RVal
  | [] => ({}, .ctor0 nilInfo)
  | b :: bs =>
    let (H, tail) := listHeapCells nilInfo consInfo bs
    let (v, H') := H.alloc .rc ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    (H', v)

private theorem listHeapCells_spec (nilInfo consInfo : Fir.CtorInfo) (hConsAr : consInfo.arity = 2) :
    ∀ bs : List UInt8,
      let (H, v) := listHeapCells nilInfo consInfo bs
      H.size = bs.length ∧
      v = (if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1)) ∧
      (∀ l, H.cell? l = if h : l < bs.length then
        some (.live 1 .dyn ⟨consInfo,
          [.lit (.nat (bs[bs.length - 1 - l]'(by omega)).toNat),
           if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none) ∧
      Own.Rc.HeapOk H ∧
      Own.Proof.Den H v (firByteList nilInfo consInfo bs) ∧
      (∀ l, Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0)
  | [] => by
    refine ⟨rfl, rfl, fun l => by simp [Own.Heap.cell?], Own.Rc.heapOk_empty,
      Own.Proof.den_ctor0 ({} : Own.Heap true) nilInfo,
      fun l => by simp [Own.Rc.edgeCount, Own.Rc.total]⟩
  | b :: bs => by
    obtain ⟨hsz, hv, hcell, hok, hden, hedge⟩ := listHeapCells_spec nilInfo consInfo hConsAr bs
    simp only [listHeapCells]
    let H := (listHeapCells nilInfo consInfo bs).1
    let tail := (listHeapCells nilInfo consInfo bs).2
    let body : Own.Body := ⟨consInfo, [.lit (.nat b.toNat), tail]⟩
    have hAllocSz : (H.alloc .rc body).2.size = H.size + 1 := Own.Proof.alloc_size .rc H body
    have hAllocFst : (H.alloc .rc body).1 = .loc H.size := Own.Proof.alloc_fst .rc H body
    have hAllocCell : ∀ l, (H.alloc .rc body).2.cell? l =
        if l = H.size then some (.live 1 .dyn body) else H.cell? l := by
      intro l
      by_cases hlt : l < H.size
      · have hne : l ≠ H.size := by omega
        rw [ite_eq_right (fun h => absurd h hne)]
        unfold Own.Heap.alloc Own.Heap.cell?
        exact (Array.getElem?_push_lt hlt).trans (Array.getElem?_eq_getElem hlt).symm
      · by_cases heq : l = H.size
        · subst heq; simp only [↓reduceIte]; exact Own.Proof.alloc_cell .rc H body
        · rw [ite_eq_right (fun h => absurd h heq)]
          have hnone1 : (H.alloc .rc body).2.cell? l = none := alloc_cell_none_cells (by omega)
          have hnone2 : H.cell? l = none := Array.getElem?_eq_none (by unfold Own.Heap.size at hlt; omega)
          exact hnone1.trans hnone2.symm
    have hCellNew : ∀ l, (H.alloc .rc body).2.cell? l =
        if h : l < (b :: bs).length then
          some (.live 1 .dyn ⟨consInfo,
            [.lit (.nat ((b :: bs)[(b :: bs).length - 1 - l]'(by omega)).toNat),
             if l = 0 then .ctor0 nilInfo else .loc (l - 1)]⟩)
        else none := by
      intro l
      rw [hAllocCell l, hsz]
      by_cases heq : l = bs.length
      · subst heq
        simp only [List.length_cons, ↓reduceIte, Nat.lt_succ_self, ↓reduceDIte, Nat.add_sub_cancel,
          Nat.sub_self, List.getElem_cons_zero]
        congr 1
        simp only [body, Own.Cell.live.injEq, Own.Body.mk.injEq, List.cons.injEq, true_and, and_true]
        change tail = _
        have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
        rw [hv']
      · rw [ite_eq_right (fun h => absurd h heq)]
        have hc' : H.cell? l = if h : l < bs.length then _ else none := hcell l
        rw [hc']
        by_cases hlt : l < bs.length
        · have hlt' : l < (b :: bs).length := by simp; omega
          rw [dite_eq_left hlt, dite_eq_left hlt']
          have hidx : (b :: bs)[(b :: bs).length - 1 - l]'(by omega) = bs[bs.length - 1 - l]'(by omega) := by
            have he : (b :: bs).length - 1 - l = (bs.length - 1 - l) + 1 := by simp; omega
            simp only [he, List.getElem_cons_succ]
          rw [hidx]
        · have hlt' : ¬ (l < (b :: bs).length) := by simp; omega
          rw [dite_eq_right hlt, dite_eq_right hlt']
    have hOkNew : Own.Rc.HeapOk (H.alloc .rc body).2 := by
      intro l rc m bd hc
      rw [hAllocCell l] at hc
      by_cases heq : l = H.size
      · rw [ite_eq_left heq] at hc
        simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
        obtain ⟨rfl, rfl, rfl⟩ := hc
        refine ⟨rfl, Nat.zero_lt_one, by simp [body, hConsAr], by simp [body, hConsAr], fun child hmem => ?_⟩
        simp only [body, List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h2
        · cases h1
        · have hv0 : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
          rw [hv0] at h2
          split at h2
          · cases h2
          · cases h2; rw [heq, hsz]; omega
      · rw [ite_eq_right (fun h => absurd h heq)] at hc
        exact hok l rc m bd hc
    have hDenNew : Own.Proof.Den (H.alloc .rc body).2 (H.alloc .rc body).1
        (firByteList nilInfo consInfo (b :: bs)) :=
      Own.Proof.den_allocN .rc H consInfo
        (.cons (Own.Proof.den_lit H (.nat b.toNat)) (.cons hden .nil)) rfl
    have hEdgeNew : ∀ l, Own.Rc.edgeCount (H.alloc .rc body).2 l = if l + 1 < (b :: bs).length then 1 else 0 := by
      intro l
      have hStepEdge : Own.Rc.edgeCount (H.alloc .rc body).2 l =
          Own.Rc.edgeCount H l + Own.Rc.refsIn l body.fields := by
        show Own.Rc.total (Own.Rc.fieldRefs l) (H.cells.push (.live 1 .dyn body)).toList =
          Own.Rc.total (Own.Rc.fieldRefs l) H.cells.toList + Own.Rc.refsIn l body.fields
        rw [Array.toList_push, Own.Rc.total_append]
        simp [Own.Rc.total, Own.Rc.fieldRefs]
      rw [hStepEdge]
      have hedge' : Own.Rc.edgeCount H l = if l + 1 < bs.length then 1 else 0 := hedge l
      have hv' : tail = if bs.length = 0 then .ctor0 nilInfo else .loc (bs.length - 1) := hv
      rw [hedge']
      have hlitNe : Own.RVal.lit (.nat b.toNat) ≠ .loc l := fun h => by cases h
      have hrefsBody : Own.Rc.refsIn l body.fields =
          if bs.length ≠ 0 ∧ l = bs.length - 1 then 1 else 0 := by
        simp only [body, Own.Rc.refsIn, hv', hlitNe, ↓reduceIte, Nat.zero_add, Nat.add_zero]
        by_cases h0 : bs.length = 0
        · simp [h0]
        · by_cases hl : l = bs.length - 1
          · subst hl; simp [h0]
          · have hne : Own.RVal.loc (bs.length - 1) ≠ .loc l := fun h => hl (Own.RVal.loc.inj h).symm
            simp [h0, hl, hne]
      rw [hrefsBody, List.length_cons]
      by_cases h0 : bs.length = 0
      · simp [h0]
      · by_cases hl : l = bs.length - 1
        · subst hl
          have h1 : ¬ (bs.length - 1 + 1 < bs.length) := by omega
          have h2 : bs.length - 1 + 1 < bs.length + 1 := by omega
          simp [h0, h1, h2]
        · have hiff : (l + 1 < bs.length) ↔ (l + 1 < bs.length + 1) := by omega
          simp [hiff, hl]
    exact ⟨by rw [hAllocSz, hsz]; rfl, by rw [hAllocFst, hsz]; simp, hCellNew, hOkNew, hDenNew, hEdgeNew⟩

/-- **Counted-cells array-free (`cellsUsesNativeBytes = false`) `--stdin` entry bridge.**
After `cx_init` and `X86.Exe.Bytes.layList`, executing `bytesListEntry` in
`wrapCellsBytesProgram f` re-stamps all `List.cons` headers to `dynamicHeader 2 3 1 1` and
simulates `Fir.run f.fir` on `[firByteList nilInfo consInfo bs]` with post-state
`CellsObservedOutput`. -/
theorem bytesListEntry_sim_fir_cells {cfg : Recheck.Config} {ll : ListLayout}
    {f : CellsFront} {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission f.fir f.admittedOwn.bodies f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs
      ll f.slow main pairs functions)
    (hlow : Cfg.Rc.ArrayInline.lowerPublic { names := cfg.names } f.fir f.admittedOwn.bodies
      f.cfg f.admittedOwn.borrows f.admittedOwn.uniqs ll true f.slow = .ok f.lowered)
    (hgen : Cfg.Rc.generate f.fir f.admittedOwn.bodies = some f.cfg)
    (hnoArr : cellsUsesNativeBytes f.src f.checked = false)
    {prog' : Program} {entryFn : FunId} {entrySym : String}
    (hwrap : wrapCellsBytesProgram f = some (prog', entryFn, entrySym))
    {rootFn : FunId} (hcfg0 : f.cfg.base.exports[0]? = some rootFn)
    {sourceFunction : Fir.Fun} (sourceLookup : f.fir.fun? rootFn = some sourceFunction)
    (hparam1 : sourceFunction.params.length = 1)
    (entries : EntriesCover (cellsTablesOf f.fir f.cfg pairs f.slow).slow
      (cellsPtrEqStage f.fir f.cfg pairs f.admittedOwn.borrows f.slow
        (Cfg.Rc.ArrayInline.cellsUserRoots f.slow (Spec.rootsOf { names := cfg.names } f.cfg))
        rootFn ll)
      (ownTables (cellsTablesOf f.fir f.cfg pairs f.slow).base)
      (ArrBodyCtorOk (arrTablesOf f.cfg pairs)))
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
  obtain ⟨rootFn', _, sym, rf, hcfg0', _, _, _, hfir0', hnotLib, hrf, hrfParams, _, _, _, _,
    hEntryFunc, _, hRoot', _⟩ := wrapCellsBytesProgram_spec hwrap
  rw [hcfg0] at hcfg0'; cases hcfg0'
  simp only [hnoArr, Bool.false_eq_true, ↓reduceIte] at hEntryFunc
  have hExported : rootFn ∈ f.fir.exports := List.mem_of_getElem? hfir0'
  have hUser : (Cfg.Rc.NatCells.userSet f.fir f.slow).contains rootFn = true :=
    userSet_of_export hExported hnotLib
  obtain ⟨hbumpNat, hbumpLe, hbumpAl, hwEq, hlist1, hfields1, hready1, _, _, _⟩ :=
    layList_cells_init hreg hctxLo hready0 hlay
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
    have hBlk0 : (bytesListEntry entrySym rootFn).blocks[0]? = some { term := .jump { target := 1, args := [.v 0] } } := rfl
    have hBlk1 : (bytesListEntry entrySym rootFn).blocks[1]? =
        some { params := [1], term := .br .tnz .w64 (.v 1) (.imm 1) { target := 3 } { target := 2 } } := rfl
    have hArgs : evalArgs (({} : Env).insert 0 w) [.v 0] = some [w] := by simp [evalArgs, Arg.eval]
    unfold semStep Lir.step
    simp only [pE, hEntryFunc, hBlk0]
    simp [takeEdge, hArgs, hBlk1, bindParams, Step.toSem]
  obtain ⟨mem2, e3, hFrameStamp, hHdrs2, h0e3, hStarLoop⟩ :=
    stampList_star (p := pE) hEntryFunc hbAl0 (ctx := D.ctx) (w0 := w) bs w mem1 ((({} : Env).insert 0 w).insert 1 w)
      hfit63 haccCells hlist1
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
    (f := bytesListEntry entrySym rootFn) (gFunc := rf)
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
  let H := (listHeapCells nilInfo consInfo bs).1
  let v := (listHeapCells nilInfo consInfo bs).2
  obtain ⟨hHsz, hvForm, hHcell, hHeapOk, hDenV, hEdge⟩ := listHeapCells_spec nilInfo consInfo hConsArity bs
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
  have hConsClass : Gen.classOf consInfo = 3 := by
    simp [Gen.classOf, hConsLayout]; rfl
  have hConsBytes : Gen.cellBytesOf consInfo = 24 := by
    simp [Gen.cellBytesOf, hConsClass]; rfl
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
  have hBal : Own.Rc.Balance H ext (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v]) := by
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
    refine ⟨hFrameStamp.wordAt hH1 (by rw [h8i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h8i] at h1 h2; omega,
      hFrameStamp.wordAt hT1 (by rw [h16i]; omega) fun x h1 h2 ⟨j, hj, lo, hi'⟩ => by rw [h16i] at h1 h2; omega⟩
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
    rw [← Cfg.Rc.generate_ctors hgen] at hofKey
    have hEqInfo : info = nilInfo := Option.some.inj (hofKey.symm.trans hNilKey)
    subst hEqInfo; exact hNilArity
  have hUniqV : (f.admittedOwn.borrows.getD rootFn []).headD false = false →
      Own.Plain.UniqVal f.fir.ctors H ext
        (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v]) v := by
    intro hhd
    rw [hvForm']
    split
    · intro _ info hofKey
      exact hNilOfKey info hofKey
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
      exact hUniqV hhd
  have hRepV : valueWord addresses v = some w := by
    rw [hvForm', hwEq]
    split
    · simp only [valueWord, Rt.ctor0Word, hNilTag, hNilArity, nilWord, beq_self_eq_true]
      rfl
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
  have hNoArr : ∀ l rc m b, H.cell? l = some (.live rc m b) → b.ctor.key ≠ .arr := by
    intro l rc m b hc
    rw [hHcell l] at hc
    split at hc
    · simp only [Option.some.injEq, Own.Cell.live.injEq] at hc
      obtain ⟨rfl, rfl, rfl⟩ := hc
      exact hConsNotArr
    · cases hc
  have hCellsHeap : CellsHeapState f.cfg pairs H addresses mem2 ext
      (Own.Plain.selectOwnedVals (f.admittedOwn.borrows.getD rootFn []) [v])
      D.ctx base bump' limit regionBytes slots (fun _ => []) :=
    CellsHeapState.of_arr
      ⟨hReady2.toUnified hNoArr, hHeapOk, hArrCtorOk, hextent⟩
      (PackedLitsAt.of_noArr fun l rc m b hc harr =>
        hNoArr l rc m b hc (by rw [harr]; rfl))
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
  have hEntrySim := cells_public_entry_eval_sim adm hlow entries hExported hUser sourceLookup
    (.cons hDenV .nil) hBal hBrw hUniq (.cons hRepV .nil) hArrValOk hAllBox
    (by simp [hparam1]) hCellsHeap
  have hProgSim := eval_transfer_sim (wrapCellsBytesProgram_eval_transfer hwrap rootFn · [w] mem2 D.ctx) hEntrySim
  have hComp := Sem.Sim.comp (Lir.eval_mono _ [w] mem1 D.ctx) hProgSim hEntryToRootSim
  exact ⟨_, hComp.mono fun logical out ⟨_, hret, rfl⟩ => hret.toObserved⟩

end IxCC.Rt.Rc.Proof
