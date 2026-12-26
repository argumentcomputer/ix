import IxCC.Cfg.Rc.Proof.Array.CellsAdmission
import IxCC.Cfg.Rc.Proof.Array.CellsConsumed
import IxCC.Cfg.Rc.Proof.Array.CellsLowered
import IxCC.Cfg.Rc.Proof.Array.InlineRuntime
import IxCC.Cfg.Rc.Proof.PtrEq

/-! # The cells program before inlining (`cellsSourceStage`)

An accepted cells `lowerPublic` (`ArrayInline.lowerPublic … true slow`) builds its program as

* the source functions `Rt.NatCells.functions` lowers (each `Rt.NatCells.function`: the blocks of
  `functionRaw'` under `funTables`, `libraryStops` on a library function, pruned, split), then the
  runtime procedures of `ArrayNative.rawProgram`;
* `ArrayInline.finishProgram` (fast paths in the source functions, the specialised release) and
  `splitCriticalEdges` over that (`cellsBase`);
* the root wrappers and placed exports of `NatCells.wrapRoots` (`cellsRootFuncs`), then `cx_drop`.

`cellsSourceStage` is the same program with every source function before pruning and splitting
(`cellsRawSource`: the blocks `funBlocks R f raw`), with no fast path inlined and no edge split.
Its function ids are those of the lowered program, so its source functions are the ones the
cursor lemmas talk about (`cellsStage_user`, `cellsStage_cursor`) and its runtime procedures are
those of the array route (`cellsRawProgram_arrRuntimeFuncs`).

* `cells_lowerPublic_stage`: the shape of an accepted program (`cellsBase ++ cellsRootFuncs ++
  [cx_drop]`), and its lookups (`cellsLowered_get_lt`, `cellsLowered_rootWrapper`,
  `cellsLowered_placed`, `cellsLowered_drop`).
* `cells_inlined_eval_sim` (`CellsStageSim.lean`): the lowered program, entered at any function,
  simulates the stage entered there, at the clock `ArrayInline.arrLoweredClock` (pruning, source
  edge split, `ArrayInline.inlineProgram_sim_clock`, `FastDecArr.install_sim_clock`, final edge
  split; the appended functions are left alone by every pass). `cells_accepted_eval_sim` instantiates it
  at an accepted compile. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Array (ListLayout)
open IxCC.Rt.Lower (reachable pruneWith reachClosed)

/-! ## The appended functions -/

/-- The arity `NatCells.wrapRoots` gives the root `f` of the consumed program `C`. -/
def rootArity (C : Cfg.Program) (f : Fir.FunId) : Nat :=
  ((C.fun? f).map (·.params.length)).getD 0

/-- The functions `NatCells.wrapRoots l C rs` appends: the root wrapper of each root of `rs`,
then the placed export of each. -/
def cellsRootFuncs (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String)) :
    List Lir.Func :=
  (NatCells.wrapRoots l C rs { funcs := #[], main := 0 }).funcs.toList

theorem wrapRoots_funcs (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (p : Lir.Program) :
    (NatCells.wrapRoots l C rs p).funcs = p.funcs ++ (cellsRootFuncs l C rs).toArray := by
  simp [cellsRootFuncs, NatCells.wrapRoots]

theorem wrapRoots_main (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (p : Lir.Program) : (NatCells.wrapRoots l C rs p).main = p.funcs.size := rfl

theorem cellsRootFuncs_length (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String)) :
    (cellsRootFuncs l C rs).length = 2 * rs.length := by
  simp [cellsRootFuncs, NatCells.wrapRoots]
  omega

/-- The `i`-th appended function is the root wrapper of the `i`-th root. -/
theorem cellsRootFuncs_wrapper {l : Layout} {C : Cfg.Program} {rs : List (Fir.FunId × String)}
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    (cellsRootFuncs l C rs)[i]? =
      some (Rt.NatCells.rootWrapper (ArrayNative.packedOpsFns l .w64).alloc f (rootArity C f) s) := by
  have hlt : i < rs.length := (List.getElem?_eq_some_iff.1 hi).1
  simp only [cellsRootFuncs, NatCells.wrapRoots, Array.empty_append, Array.toList_append]
  rw [List.getElem?_append_left (by simpa using hlt)]
  simp [hi, rootArity]

/-- The `(rs.length + i)`-th appended function is the placed export of the `i`-th root. -/
theorem cellsRootFuncs_placed {l : Layout} {C : Cfg.Program} {rs : List (Fir.FunId × String)}
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    (cellsRootFuncs l C rs)[rs.length + i]? =
      some (NatCells.placedExport f (rootArity C f) s) := by
  simp only [cellsRootFuncs, NatCells.wrapRoots, Array.empty_append, Array.toList_append]
  rw [List.getElem?_append_right (by simp)]
  simp [hi, rootArity]

/-! ## The stage -/

/-- The functions after the source functions of a cells program: the runtime procedures of the
array route (`ArrayNative.rawProgram`), the appended root functions, and `cx_drop`. -/
def cellsRuntimeFunctions (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (ll : ListLayout := {}) : List Lir.Func :=
  ArrayNative.wrappers l ++ ArrayNative.procedures l ++
    [Rt.Procs.cxInit, Rt.Procs.natPow, Rt.Procs.natGcd] ++
    ArrayNative.arrayProcs l ll ++ ArrayNative.arrReuseProcs l ++
    (cellsRootFuncs l C rs ++ [Public.dropWrapper l.decProc])

/-- A cells program before inlining and the final edge split: the source functions `funcs`, the
runtime procedures, the appended root functions and `cx_drop`. -/
def cellsRawProgram (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (funcs : List Lir.Func) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  { ArrayNative.rawProgram l funcs main ll with
    funcs := (ArrayNative.rawProgram l funcs main ll).funcs ++
      (cellsRootFuncs l C rs ++ [Public.dropWrapper l.decProc]).toArray }

theorem cellsRawProgram_funcs (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (funcs : List Lir.Func) (main : Nat) {ll : ListLayout} :
    (cellsRawProgram l C rs funcs main ll).funcs.toList = funcs ++ cellsRuntimeFunctions l C rs ll := by
  simp [cellsRawProgram, ArrayNative.rawProgram, cellsRuntimeFunctions, List.append_assoc]

@[simp] theorem cellsRawProgram_main (l : Layout) (C : Cfg.Program)
    (rs : List (Fir.FunId × String)) (funcs : List Lir.Func) (main : Nat) {ll : ListLayout} :
    (cellsRawProgram l C rs funcs main ll).main = main := rfl

theorem cellsRawProgram_get (l : Layout) (C : Cfg.Program) (rs : List (Fir.FunId × String))
    (funcs : List Lir.Func) (main f : Nat) {ll : ListLayout} :
    (cellsRawProgram l C rs funcs main ll).funcs[f]? =
      if f < funcs.length then funcs[f]? else (cellsRuntimeFunctions l C rs ll)[f - funcs.length]? := by
  rw [← Array.getElem?_toList, cellsRawProgram_funcs]
  split
  · next hf => exact List.getElem?_append_left hf
  · next hf => exact List.getElem?_append_right (Nat.le_of_not_lt hf)

/-- **The cells stage**: the program of a cells compile with the source function `f` given by
`source f`, no fast path inlined and no edge split, entered at `main`. -/
def cellsSourceStage (P : Program) (pairs : List (Nat × Cfg.Fun)) (rs : List (Fir.FunId × String))
    (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  cellsRawProgram (layoutOf P) (consumed P pairs) rs ((List.range P.base.size).map source) main ll

theorem cellsSourceStage_get (P : Program) (pairs : List (Nat × Cfg.Fun))
    (rs : List (Fir.FunId × String)) (source : Nat → Lir.Func) (main f : Nat) {ll : ListLayout} :
    (cellsSourceStage P pairs rs source main ll).funcs[f]? =
      if f < P.base.size then some (source f)
      else (cellsRuntimeFunctions (layoutOf P) (consumed P pairs) rs ll)[f - P.base.size]? := by
  rw [cellsSourceStage, cellsRawProgram_get]
  simp only [List.length_map, List.length_range]
  split
  · next hf => simp [hf]
  · rfl

/-- The function `f` of `C` as `Rt.NatCells.function R f · .internal` lays it out before pruning
and splitting: the blocks `funBlocks R f raw` of `functionRaw'` under `funTables R f`. -/
def cellsRawSource (R : Rt.NatCells.CellTables) (C : Cfg.Program) (f : Nat) : Lir.Func :=
  match C.fun? f with
  | none => default
  | some fd => match Rt.NatCells.functionRaw' (funTables R f) f fd with
    | .error _ => default
    | .ok (params, raw) =>
      { name := s!"f{f}", params, results := 1, blocks := (funBlocks R f raw).toArray,
        conv := .internal }

/-- `cellsRawSource` pruned, before the edge split. -/
def cellsPrunedSource (R : Rt.NatCells.CellTables) (C : Cfg.Program) (f : Nat) : Lir.Func :=
  match C.fun? f with
  | none => default
  | some fd => match Rt.NatCells.functionRaw' (funTables R f) f fd with
    | .error _ => default
    | .ok (params, raw) =>
      { name := s!"f{f}", params, results := 1,
        blocks := (pruneWith (reachable (funBlocks R f raw)) (funBlocks R f raw)).toArray,
        conv := .internal }

/-- The stage of the cells lowering under the tables `R`. -/
abbrev cellsStage (R : Rt.NatCells.CellTables) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (rs : List (Fir.FunId × String)) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  cellsSourceStage P pairs rs (cellsRawSource R (consumed P pairs)) main ll

/-- Fresh register base chosen for `PtrEq` instrumentation of cells source function `f`,
using the pruned+split function so it matches `PtrEq.instrumentFuncs` verbatim. -/
def cellsPtrEqBase (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (f : Nat) : Lir.VReg :=
  Inline.freshBase ((cellsPrunedSource (cellsTablesOf F P pairs slow) (consumed P pairs) f).splitCriticalEdges)

/-- Unpruned cells source function `f` with the `PtrEq` entry guard prepended when `f` is in
`cellsPtrEqPlan F P borrows slow`. -/
def cellsPtrEqSource (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (f : Nat) : Lir.Func :=
  PtrEq.instrumentAtBase (layoutOf P) (cellsPtrEqPlan F P borrows slow)
    (cellsPtrEqBase F P pairs slow f) f
    (cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f)

/-- Pruned cells source function `f` with the `PtrEq` entry guard prepended (before edge splitting). -/
def cellsPtrEqPrunedSource (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (f : Nat) : Lir.Func :=
  PtrEq.instrumentAtBase (layoutOf P) (cellsPtrEqPlan F P borrows slow)
    (cellsPtrEqBase F P pairs slow f) f
    (cellsPrunedSource (cellsTablesOf F P pairs slow) (consumed P pairs) f)

/-- The `PtrEq`-instrumented stage of a cells compile. -/
abbrev cellsPtrEqStage (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow)
    (rs : List (Fir.FunId × String)) (main : Nat) (ll : ListLayout := {}) : Lir.Program :=
  cellsSourceStage P pairs rs (cellsPtrEqSource F P pairs borrows slow) main ll

/-- Every library function is excluded from `cellsPtrEqPlan`. -/
theorem cellsPtrEqPlan_library_none {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow}
    {f : Nat} (hlib : (cellsTablesOf F P pairs slow).slow.library f = true) :
    PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = none := by
  cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f with
  | none => rfl
  | some e =>
    exfalso
    obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
    obtain ⟨hfid', _, _, _, hisLib, _⟩ := PtrEq.buildEntry?_spec hbuild
    have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
    rw [hcfEq] at hisLib
    exact absurd (hisLib.symm.trans hlib) (by decide)

/-- On any library function, `cellsPtrEqSource` agrees identically with `cellsRawSource`. -/
theorem cellsPtrEqSource_of_library {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {borrows : Own.Plain.BorrowSigs} {slow : Rt.NatCells.NatSlow} {f : Nat}
    (hlib : (cellsTablesOf F P pairs slow).slow.library f = true) :
    cellsPtrEqSource F P pairs borrows slow f =
      cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f := by
  simp [cellsPtrEqSource, PtrEq.instrumentAtBase, cellsPtrEqPlan_library_none hlib]

/-- Any `Own.Plain.Code` body whose erasure contains a syntactic self-tail call `.tcall self _`
produces a Cfg block containing an edge targeting block `0`. -/
theorem impl_codeHasSelfTail_edge0 {limit slotBase : Nat} {ctors : List Lam.CtorInfo}
    {fd : Cfg.Fun} {self : Fir.FunId} :
    ∀ {body : Own.Plain.Code} {J : Cfg.Lower.JScope} {cur : Cfg.BlockId}
      {params : List (Fir.Var × Own.PSig)} {acc : List Cfg.Instr} {next first : Nat},
      Cfg.Proof.Impl fd.block? self J cur params acc next (skeleton limit first body ctors slotBase) →
      PtrEq.codeHasSelfTail self (Own.Plain.eraseCode body) = true →
      ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
  | .ret _, _, _, _, _, _, _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | .jmp _ _, _, _, _, _, _, _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | .trap, _, _, _, _, _, _, _, h => by simp [Own.Plain.eraseCode, PtrEq.codeHasSelfTail] at h
  | .tcall g as, _, _, _, _, _, _, himpl, h => by
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, beq_iff_eq] at h
    subst h
    simp only [skeleton, Cfg.Proof.Impl, Cfg.Proof.tcallTerm, ↓reduceIte, Cfg.Fun.block?] at himpl
    exact ⟨_, List.mem_of_getElem? himpl, { target := 0, args := as, back := true },
      by simp [Cfg.Term.edges], rfl⟩
  | .bind _ _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .act _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .reset _ _ _ _ _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .reuse _ _ _ _ _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .dropSlot _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .ensureUnique _ _ k, _, _, _, _, _, _, himpl, h =>
    impl_codeHasSelfTail_edge0 (body := k) himpl h
  | .jp _ _ _ _ b k, _, _, _, _, _, _, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with hb | hk
    · exact impl_codeHasSelfTail_edge0 (body := b) himpl.2 hb
    · exact impl_codeHasSelfTail_edge0 (body := k) himpl.1 hk
  | .case _ alts d, _, _, _, _, _, _, himpl, h => by
    simp only [skeleton, Cfg.Proof.Impl] at himpl
    simp only [Own.Plain.eraseCode, PtrEq.codeHasSelfTail, Bool.or_eq_true] at h
    rcases h with halts | hd
    · exact implArms_altsHasSelfTail_edge0 himpl.2.1 halts
    · cases d with
      | none => simp [Own.Plain.eraseOpt, PtrEq.optHasSelfTail] at hd
      | some c => exact impl_codeHasSelfTail_edge0 (body := c) himpl.2.2 hd
where
  implArms_altsHasSelfTail_edge0 {J : Cfg.Lower.JScope} :
      ∀ {alts : List Own.Plain.Alt} {next first : Nat},
        Cfg.Proof.ImplArms fd.block? self J next (skeletonAlts limit first alts ctors slotBase) →
        PtrEq.altsHasSelfTail self (Own.Plain.eraseAlts alts) = true →
        ∃ b ∈ fd.blocks, ∃ e ∈ b.term.edges, e.target = 0
    | [], _, _, _, h => by simp [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail] at h
    | .mk _ b :: rest, _, _, himpl, h => by
      simp only [skeletonAlts, Cfg.Proof.ImplArms] at himpl
      simp only [Own.Plain.eraseAlts, PtrEq.altsHasSelfTail, Bool.or_eq_true] at h
      rcases h with hb | hr
      · exact impl_codeHasSelfTail_edge0 (body := b) himpl.1 hb
      · exact implArms_altsHasSelfTail_edge0 himpl.2 hr

private theorem mapM_mem_fwd {α β ε : Type} {g : α → Except ε β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM g = .ok ys →
      ∀ {x}, x ∈ xs → ∃ y ∈ ys, g x = .ok y
  | [], _, _, _, h => nomatch h
  | a :: as, ys, h, x, hx => by
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases ha : g a with
    | error e => simp [ha] at h
    | ok b =>
      simp only [ha] at h
      cases hrest : as.mapM g with
      | error e => simp [hrest] at h
      | ok bs =>
        simp only [hrest, pure, Except.pure, Except.ok.injEq] at h
        subst ys
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨b, List.mem_cons_self .., ha⟩
        · obtain ⟨y, hy, hgy⟩ := mapM_mem_fwd hrest hmem
          exact ⟨y, List.mem_cons_of_mem _ hy, hgy⟩

private theorem consumeFunction_block_fwd {P : Program} {l : Layout} {L : Raw.ArrLayout} {f : Nat}
    {fd act : Cfg.Fun} {uniqSets : ArrayUniq.ProgramUniqSets} {allowReuse natCells : Bool}
    (h : ArrayNative.consumeFunction P l L f fd uniqSets allowReuse natCells = .ok act)
    {b0 : Cfg.Block} (hb0 : b0 ∈ fd.blocks) :
    ∃ b ∈ act.blocks, b.term = b0.term := by
  unfold ArrayNative.consumeFunction at h
  cases hbs : fd.blocks.mapM (fun blk => do
      let body ← blk.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells)
      pure { blk with body }) with
  | error _ => rw [hbs] at h; cases h
  | ok blocks =>
    rw [hbs] at h
    simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at h
    subst act
    obtain ⟨cb, hcbMem, hcbEq⟩ := mapM_mem_fwd hbs hb0
    cases hm : b0.body.mapM (fun i => ArrayNative.consume P l L f i uniqSets allowReuse natCells) with
    | error _ =>
      rw [hm] at hcbEq
      simp [bind, Except.bind] at hcbEq
    | ok cbody =>
      rw [hm] at hcbEq
      simp only [bind, Except.bind, pure, Except.pure, Except.ok.injEq] at hcbEq
      exact ⟨cb, hcbMem, by rw [← hcbEq]⟩

/-- Any function of an admitted cells compile whose FIR body has `codeHasSelfTail = true` lowers
to an unmerged Cfg function (`mergedOf consumedFd = false`) whose raw LIR function satisfies
`PtrEq.isLoopEntry = true`. -/
theorem cellsAdmission_codeHasSelfTail_isLoopEntry {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {main : Nat} {pairs : List (Nat × Cfg.Fun)} {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    {f : Nat} {fdF : Fir.Fun} {consumedFd : Cfg.Fun}
    (hf : f < P.base.size)
    (hfdF : F.fun? f = some fdF)
    (hcons : (consumed P pairs).fun? f = some consumedFd)
    (hself : PtrEq.codeHasSelfTail f fdF.body = true) :
    Rt.Proof.mergedOf consumedFd = false ∧
    PtrEq.isLoopEntry (cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f) = true := by
  have hgen := checkScopedProgramN_generate adm.scopedProgram
  have hfF : f < F.size := by rw [← generate_size hgen]; exact hf
  obtain ⟨body, _, bodyLookup, erased, _, _⟩ := checked_body_shape adm.scopedProgram hfdF
  obtain ⟨origFd, _, origLookup, _, _, _, _, _⟩ :=
    checked_entry_blockN adm.scopedProgram hfF hfdF bodyLookup
  obtain ⟨origFd', origLookup', receipt⟩ := consumeAll_fun adm.consuming hcons
  have hsame : origFd' = origFd := Option.some.inj (origLookup'.symm.trans origLookup)
  subst origFd'
  obtain ⟨fdEntry, _, lkpEntry, _, srcEntry, bodyEntry, srcLkpE, bodyLkpE, hlowering, _, _⟩ :=
    generate_entry (checkScopedProgramN_generate adm.scopedProgram) hfF
  have hfdEq : fdEntry = origFd := Option.some.inj (lkpEntry.symm.trans origLookup)
  have hsrcEq : srcEntry = fdF := Option.some.inj (srcLkpE.symm.trans hfdF)
  have hbodyEq : bodyEntry = body := Option.some.inj (bodyLkpE.symm.trans bodyLookup)
  rw [hfdEq, hsrcEq, hbodyEq] at hlowering
  have himpl : Cfg.Proof.Impl origFd.block? f [] 0
      ((Own.immFun fdF).params.zip (Own.immFun fdF).sig.params) [] 1
      (skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars) := by
    rw [hlowering]
    exact Cfg.Proof.function_impl f { Own.immFun fdF with
      body := skeleton F.size (fdF.vars + Own.Plain.slotBound body) body F.ctors fdF.vars
      vars := fdF.vars + Own.Plain.slotBound body + actionCount body }
  obtain ⟨b, hbMem, e0, he0Mem, he0Tgt⟩ :=
    impl_codeHasSelfTail_edge0 himpl (erased.symm ▸ hself)
  obtain ⟨cb, hcbMem, hcbTerm⟩ := consumeFunction_block_fwd receipt hbMem
  have hmerged : Rt.Proof.mergedOf consumedFd = false := by
    unfold Rt.Proof.mergedOf
    have hany : (consumedFd.blocks.any fun blk => blk.term.edges.any fun x => x.target == 0) = true :=
      List.any_eq_true.mpr ⟨cb, hcbMem,
        List.any_eq_true.mpr ⟨e0, hcbTerm ▸ he0Mem, by simp [he0Tgt]⟩⟩
    simp [hany]
  refine ⟨hmerged, ?_⟩
  obtain ⟨fd', target, hfd', hfunction, -⟩ :=
    (functionsCells_spec adm.lowered.1).2 (i := f) (f := f) (by simp [hf])
  have hfdSame : fd' = consumedFd := Option.some.inj (hfd'.symm.trans hcons)
  subst fd'
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  obtain ⟨b0, -, hb0⟩ := functionCells'_head hraw
  have hrawSrc : cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f =
      { name := s!"f{f}", params, results := 1,
        blocks := (funBlocks (cellsTablesOf F P pairs slow) f raw).toArray, conv := .internal } := by
    simp [cellsRawSource, hcons, hraw]
  rw [hrawSrc]
  obtain ⟨starts, hL, hung⟩ := functionCells'_lowered_unguarded hraw s!"f{f}" .internal
  obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
  rcases hent with ⟨hmT, _, _⟩ | ⟨_, hblk0, _, _, _, hlenP⟩ | ⟨pa', pb', hbr, h3 | h4⟩ | hlg
  · rw [hmerged] at hmT; cases hmT
  · have ho0Eq : o0 = 1 := by
      unfold Rt.NatCells.functionRaw' at hraw
      cases hb' : consumedFd.blocks.head? with
      | none => simp [hb', throw, throwThe, MonadExceptOf.throw] at hraw
      | some b0' =>
        simp only [hb', bind, Except.bind] at hraw
        cases hm' : Rt.Lower.misordered consumedFd with
        | some _ => simp [hm', throw, throwThe, MonadExceptOf.throw] at hraw
        | none =>
          simp only [hm'] at hraw
          have hmg' : (!consumedFd.blocks.any fun b => b.term.edges.any fun x => x.target == 0) = false := hmerged
          simp only [hmg', Bool.false_eq_true, ↓reduceIte] at hraw
          cases hc' : Rt.NatCells.chunksRaw f (funTables (cellsTablesOf F P pairs slow) f)
              (Rt.Lower.useCounts consumedFd) false consumedFd.blocks.zipIdx
              (max consumedFd.vars (Rt.Lower.maxVar consumedFd + 1) + b0'.params.length) with
          | error _ => simp [hc'] at hraw
          | ok p =>
            obtain ⟨cs, _⟩ := p
            simp only [hc'] at hraw
            cases hno0' : (cs.headD []).all (fun b => b.term.noLoc0) with
            | false =>
              rw [hno0'] at hraw
              simp [throw, throwThe, MonadExceptOf.throw] at hraw
            | true =>
              rw [hno0'] at hraw
              simp only [↓reduceIte, pure, Except.pure] at hraw
              cases hr' : Rt.Lower.resolveChunks f (Rt.Lower.chunkStarts 1 cs).1 cs.zipIdx with
              | error _ => simp [hr'] at hraw
              | ok bodyL =>
                simp only [hr', Except.ok.injEq, Prod.mk.injEq] at hraw
                obtain ⟨rfl, rfl⟩ := hraw
                obtain ⟨hlenCs, _⟩ := chunksCells_spec (k := 0) hc'
                have h0Cs : 0 < cs.length := by rw [hlenCs]; exact (List.getElem?_eq_some_iff.mp hb0).1
                have hgd : (Rt.Lower.chunkStarts 1 cs).1.getD 0 1 = 1 := by
                  simp [Src.NatMap.getD, Rt.Proof.chunkStarts_get, h0Cs, Rt.Proof.chunkOff]
                simp only [List.getElem?_toArray, List.cons_append, List.nil_append,
                  List.getElem?_cons_zero, Option.some.injEq, hgd] at hblk0
                have ht := congrArg Lir.Block.term hblk0
                simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
                exact ht.1.symm
    subst ho0Eq
    rcases hL.head hb0 ho0 with ⟨tb, htb1, htbP⟩ | ⟨_, _, hlg, _⟩
    · have htbLen : tb.params.length = params.length := by
        rw [htbP]; simp [Rt.Proof.headParams, hmerged, hlenP]
      unfold funBlocks
      split
      · apply PtrEq.isLoopEntry_of (b1 := libStopBlock tb)
        · simp only [List.getElem?_toArray] at hblk0 ⊢
          rw [libraryStops_getElem?, hblk0]; rfl
        · simp only [List.getElem?_toArray] at htb1 ⊢
          rw [libraryStops_getElem?, htb1]; rfl
        · unfold libStopBlock; split <;> exact htbLen
      · exact PtrEq.isLoopEntry_of hblk0 htb1 htbLen
    · exact False.elim (hung.2 consumedFd b0 hb0 hlg)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0, h3.2.1]; decide) hbr)
  · exact False.elim (hung.1 pa' pb' (by rw [ho0]; intro h; cases h; have := h4.2.2.1; omega) hbr)
  · exact False.elim (hung.2 consumedFd b0 hb0 hlg)

/-- Prepending the 2-block `PtrEq` entry guard (non-loop case) to a `LoweredCells` function
preserves `LoweredCells` with every block start shifted by `+ 2`. -/
theorem loweredCells_instrumentFuncAtBase {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg pa pb : Lir.VReg}
    (hL : LoweredCells R f fd orig starts)
    (hung : LoweredCells.Unguarded orig starts)
    (hne : orig.blocks.isEmpty = false)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hnoLoop : PtrEq.isLoopGuard e orig = false) :
    LoweredCells R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig) (starts.map (· + 2)) := by
  obtain ⟨h0, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem? l e baseReg orig hne hdrop hnoLoop
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, _⟩ := hL.chunk hb
    · refine ⟨off + 2, C, fr, stF,
        ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff]; rfl, fun _ _ => by omega, .inl rfl⟩,
        PtrEq.holds_instrumentFuncAtBase hne hdrop hnoLoop hH, hfr, hrun, hext, hno, fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1 : starts.get? i with
    | none => simp [h1] at hi
    | some vi =>
      cases h2 : starts.get? j with
      | none => simp [h2] at hj
      | some vj =>
        simp only [h1, Option.map_some, Option.some.injEq] at hi
        simp only [h2, Option.map_some, Option.some.injEq] at hj
        have hle := hL.mono h1 h2 hij
        omega
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · refine .inl ⟨PtrEq.shiftBlock tb, ?_, htp⟩
        rw [hk vi, htb]; rfl
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    refine ⟨o0 + 2, by rw [PtrEq.natMap_get?_map, ho0]; rfl, .inr (.inr (.inl ⟨pa, pb, h0, ?_⟩))⟩
    rcases hent with ⟨hm, rfl, hp⟩ | ⟨hm, hjb, hpos, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · exact .inl ⟨hm, rfl, by simpa [PtrEq.instrumentFuncAtBase_params] using hp⟩
    · refine .inr ⟨hm, ?_, by omega, by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen⟩
      rw [hk 0, hjb]
      simp [PtrEq.shiftBlock, Inline.relabelTerm, Inline.relabelEdge, PtrEq.instrumentFuncAtBase_params]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)

/-- Installing the loop-header `PtrEq` guard at Block `1` on an unmerged self-tail-recursive
`LoweredCells` function preserves `LoweredCells` with `starts` mapped via `PtrEq.shiftLoopTarget`
and `LoopGuardAt` holding at Block `0`/`1`. -/
theorem loweredCells_instrumentFuncAtBase_loop {R : Rt.NatCells.CellTables} {f : Nat} {fd : Cfg.Fun}
    {orig : Lir.Func} {starts : Src.NatMap Nat} {l : Layout} {e : PtrEq.PtrEqEntry}
    {baseReg pa pb : Lir.VReg}
    (hL : LoweredCells R f fd orig starts)
    (hung : LoweredCells.Unguarded orig starts)
    (hmerged : Rt.Proof.mergedOf fd = false)
    (hloop : PtrEq.isLoopGuard e orig = true)
    (hlenP : orig.params.length = e.prefixLen + 2)
    (hdrop : orig.params.drop e.prefixLen = [pa, pb])
    (hbase : ∀ p ∈ orig.params, p < baseReg) :
    LoweredCells R f fd (PtrEq.instrumentFuncAtBase l e baseReg orig)
      (starts.map PtrEq.shiftLoopTarget) := by
  obtain ⟨h0, h1, _, hk⟩ := PtrEq.instrumentFuncAtBase_blocks_getElem?_loop l e baseReg orig hloop hdrop
  obtain ⟨horig0, _, _, _⟩ := PtrEq.isLoopEntry_spec (Bool.and_eq_true _ _ |>.mp hloop).2
  have hlgAt : ∀ {b0 : Cfg.Block}, fd.blocks[0]? = some b0 →
      starts.get? 0 = some 1 ∧
      LoopGuardAt fd (PtrEq.instrumentFuncAtBase l e baseReg orig) b0 (starts.map PtrEq.shiftLoopTarget) := by
    intro b0 hb0
    obtain ⟨o0, ho0, hent⟩ := hL.entry hb0
    rcases hent with ⟨hmT, _, _⟩ | ⟨_, hjb, _, hnd, hsup, hlen⟩ | ⟨pa', pb', hbr', h3⟩ | hlg
    · rw [hmerged] at hmT; cases hmT
    · rw [horig0, Option.some.injEq] at hjb
      have ht := congrArg Lir.Block.term hjb
      simp only [Lir.Term.jump.injEq, Lir.Edge.mk.injEq] at ht
      have ho0Eq : o0 = 1 := ht.1.symm
      subst ho0Eq
      have hstarts0 : (starts.map PtrEq.shiftLoopTarget).get? 0 = some 1 := by
        rw [PtrEq.natMap_get?_map, ho0]; rfl
      have hsupBase : Rt.Proof.supOf fd ≤ baseReg := by
        have hpos : 0 < orig.params.length := by omega
        have hp0Mem : orig.params[0] ∈ orig.params := List.getElem_mem hpos
        exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hsup _ hp0Mem) (hbase _ hp0Mem))
      let gparams := (List.range orig.params.length).map (baseReg + ·)
      refine ⟨ho0, hmerged, hstarts0, by simpa [PtrEq.instrumentFuncAtBase_params] using h0,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hnd,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hsup,
        by simpa [PtrEq.instrumentFuncAtBase_params] using hlen,
        e.prefixLen, gparams, baseReg + e.prefixLen, baseReg + e.prefixLen + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h1⟩
      · exact List.Pairwise.map _ (fun a b h heq => h (by simp at heq; omega)) List.nodup_range
      · intro p hp
        simp only [gparams, List.mem_map, List.mem_range] at hp
        obtain ⟨k, _, rfl⟩ := hp; omega
      · intro q hq p hp
        simp only [PtrEq.instrumentFuncAtBase_params] at hp
        simp only [gparams, List.mem_map, List.mem_range] at hq
        obtain ⟨k, _, rfl⟩ := hq
        exact Nat.lt_of_lt_of_le (hbase p hp) (Nat.le_add_right _ _)
      · simp [gparams, hlen]
      · simp [gparams, hlenP]
      · simp [gparams, show e.prefixLen < orig.params.length by omega]
      · simp [gparams, show e.prefixLen + 1 < orig.params.length by omega, Nat.add_assoc]
    · exfalso
      have hne0 : starts.get? 0 ≠ some 0 := by
        rw [ho0]; intro h; cases h
        rcases h3 with ⟨_, h2, _⟩ | ⟨_, _, h2, _, _, _⟩ <;> omega
      exact hung.1 pa' pb' hne0 hbr'
    · exact False.elim (hung.2 fd b0 hb0 hlg)
  have hshiftMono : ∀ {a b : Nat}, a ≤ b → PtrEq.shiftLoopTarget a ≤ PtrEq.shiftLoopTarget b := by
    intro a b hab
    unfold PtrEq.shiftLoopTarget
    by_cases ha : a ≤ 1
    · simp only [ha, ↓reduceIte]
      by_cases hb : b ≤ 1
      · simp only [hb, ↓reduceIte]; exact hab
      · simp only [hb, ↓reduceIte]; exact Nat.le_trans hab (Nat.le_add_right b 2)
    · have hb : ¬ b ≤ 1 := fun h => ha (Nat.le_trans hab h)
      simp only [ha, hb, ↓reduceIte]; exact Nat.add_le_add_right hab 2
  refine ⟨hL.edges, ?_, ?_, ?_, ?_⟩
  · intro i b hb
    obtain ⟨off, C, fr, stF, ⟨eoff, hoff, hge2, rfl | ⟨rfl, _, _, hlg⟩⟩, hH, hfr, hrun, hext, hno, hno0⟩ := hL.chunk hb
    · cases i with
      | zero =>
        obtain ⟨hs0, hlg⟩ := hlgAt hb
        rw [hs0] at hoff; cases hoff
        refine ⟨3, C, fr, stF,
          ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, fun _ h => absurd h (Nat.lt_irrefl 0),
            .inr ⟨rfl, rfl, rfl, hlg⟩⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (Nat.le_refl 1) (fun _ => hno0 hmerged rfl),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
      | succ i' =>
        have hge2' : 2 ≤ off := hge2 hmerged (Nat.zero_lt_succ i')
        have hsh : PtrEq.shiftLoopTarget off = off + 2 := by
          simp only [PtrEq.shiftLoopTarget, show ¬ (off ≤ 1) by omega, ↓reduceIte]
        refine ⟨off + 2, C, fr, stF,
          ⟨off + 2, by rw [PtrEq.natMap_get?_map, hoff, Option.map_some, hsh],
            fun _ _ => by omega, .inl rfl⟩,
          PtrEq.holds_instrumentFuncAtBase_loop hloop hdrop hH (by omega) (fun h1 => by omega),
          hfr, hrun, hext, hno, fun _ h1 => by omega⟩
    · exact False.elim (hung.2 fd b hb hlg)
  · intro i j oi oj hi hj hij
    rw [PtrEq.natMap_get?_map] at hi hj
    cases h1' : starts.get? i with
    | none => simp [h1'] at hi
    | some vi =>
      cases h2' : starts.get? j with
      | none => simp [h2'] at hj
      | some vj =>
        simp only [h1', Option.map_some, Option.some.injEq] at hi
        simp only [h2', Option.map_some, Option.some.injEq] at hj
        subst hi hj
        exact hshiftMono (hL.mono h1' h2' hij)
  · intro i b oi hb hoi
    rw [PtrEq.natMap_get?_map] at hoi
    cases hs : starts.get? i with
    | none => simp [hs] at hoi
    | some vi =>
      simp only [hs, Option.map_some, Option.some.injEq] at hoi
      subst hoi
      rcases hL.head hb hs with ⟨tb, htb, htp⟩ | ⟨rfl, _, hlg, _⟩
      · cases i with
        | zero =>
          obtain ⟨hs0, hlg⟩ := hlgAt hb
          rw [hs0] at hs; cases hs
          refine .inr ⟨rfl, rfl, hlg, PtrEq.shiftLoopBlock tb, ?_, htp⟩
          rw [hk 1 (Nat.le_refl 1), htb]; rfl
        | succ i' =>
          obtain ⟨off, _, _, _, ⟨eoff, hoff, hge2, rfl | ⟨hc0, _, _, _⟩⟩, _⟩ := hL.chunk hb
          · rw [hs] at hoff; cases hoff
            have hge2' : 2 ≤ vi := hge2 hmerged (Nat.zero_lt_succ i')
            have hsh : PtrEq.shiftLoopTarget vi = vi + 2 := by
              simp only [PtrEq.shiftLoopTarget, show ¬ (vi ≤ 1) by omega, ↓reduceIte]
            refine .inl ⟨PtrEq.shiftLoopBlock tb, ?_, htp⟩
            rw [hsh, hk vi (by omega), htb]; rfl
          · cases hc0
      · exact False.elim (hung.2 fd b hb hlg)
  · intro b0 hb0
    obtain ⟨hs0, hlg⟩ := hlgAt hb0
    exact ⟨1, by rw [PtrEq.natMap_get?_map, hs0]; rfl, .inr (.inr (.inr hlg))⟩

/-! ## The source functions of the stage -/

section
variable {R : Rt.NatCells.CellTables} {P : Program} {pairs : List (Nat × Cfg.Fun)}
  {rs : List (Fir.FunId × String)} {functions : List Lir.Func} {ll : ListLayout}

/-- **A source function of the stage**: the blocks `funBlocks R f raw` of `functionRaw'` under
`funTables R f`. -/
theorem cellsStage_source
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) :
    ∃ fd params raw, (consumed P pairs).fun? f = some fd ∧
      Rt.NatCells.functionRaw' (funTables R f) f fd = .ok (params, raw) ∧
      (cellsStage R P pairs rs main ll).funcs[f]? =
        some { name := s!"f{f}", params, results := 1,
               blocks := (funBlocks R f raw).toArray, conv := .internal } := by
  obtain ⟨fd, F, hfd, hfunction, -⟩ :=
    (functionsCells_spec hfn).2 (i := f) (f := f) (by simp [hf])
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  refine ⟨fd, params, raw, hfd, hraw, ?_⟩
  rw [cellsStage, cellsSourceStage_get, ite_eq_left hf]
  simp [cellsRawSource, hfd, hraw]

/-- **A user function of the stage is laid out by `functionRaw' R`** (`LoweredCells`). -/
theorem cellsStage_user
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) (user : R.slow.library f = false) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsStage R P pairs rs main ll).funcs[f]? = some function ∧
      LoweredCells R f fd function starts := by
  obtain ⟨fd, params, raw, hfd, hraw, lookup⟩ := cellsStage_source (rs := rs) (ll := ll) hfn main hf
  have tables : funTables R f = R := by simp [funTables, user]
  have blocks : funBlocks R f raw = raw := by simp [funBlocks, user]
  rw [tables] at hraw
  rw [blocks] at lookup
  obtain ⟨starts, layout⟩ := functionCells'_lowered hraw s!"f{f}" .internal
  exact ⟨fd, _, starts, hfd, lookup, layout⟩

/-- **A cursor at the head of every block of a user function of the stage.** -/
theorem cellsStage_cursor
    (hfn : Rt.NatCells.functions R (consumed P pairs) (List.range P.base.size) = .ok functions)
    (main : Nat) {f : Nat} (hf : f < P.base.size) (user : R.slow.library f = false) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsStage R P pairs rs main ll).funcs[f]? = some function ∧
      LoweredCells R f fd function starts ∧
      ∀ {i : Nat} {block : Cfg.Block}, fd.blocks[i]? = some block →
        ∃ offset, starts.get? i = some offset ∧
          ∀ (sourceEnv : Own.Env) (targetEnv : Lir.Env),
            CellsCursor R (consumed P pairs) (cellsStage R P pairs rs main ll)
              { fn := f, blk := i, rest := block.body, env := sourceEnv }
              { fn := f, label := offset, pos := 0, env := targetEnv } := by
  obtain ⟨fd, params, raw, hfd, hraw, lookup⟩ := cellsStage_source (rs := rs) (ll := ll) hfn main hf
  have tables : funTables R f = R := by simp [funTables, user]
  have blocks : funBlocks R f raw = raw := by simp [funBlocks, user]
  rw [tables] at hraw
  rw [blocks] at lookup
  obtain ⟨starts, layout, hung⟩ := functionCells'_lowered_unguarded hraw s!"f{f}" .internal
  refine ⟨fd, _, starts, hfd, lookup, layout, fun {i block} hblock => ?_⟩
  obtain ⟨offset, -, -, -, ⟨eoff, start, _, rfl | ⟨rfl, _, _, hlg⟩⟩, -⟩ := layout.chunk hblock
  · exact ⟨offset, start, fun sourceEnv targetEnv =>
      CellsCursor.head hfd lookup layout hblock start (fun hi => by subst hi; exact hung.2 fd block hblock)
        sourceEnv targetEnv⟩
  · exact False.elim (hung.2 fd block hblock hlg)

end

/-! ## The runtime procedures of the stage -/

theorem gen_alloc_conv (L : Rt.Rc.CellLayout) : (Rt.Rc.Gen.alloc L).conv = .internal := by
  unfold Rt.Rc.Gen.alloc
  split
  · rfl
  · split <;> rfl

/-- A function of `rawPublicArrProgram` other than `cx_drop` (any function of internal
convention) is at the same id in `cellsRawProgram`. -/
theorem cellsRawProgram_of_public {l : Layout} {C : Cfg.Program} {rs : List (Fir.FunId × String)}
    {funcs : List Lir.Func} {main : Nat} {ll : ListLayout} {x : Nat} {G : Lir.Func}
    (h : (rawPublicArrProgram l funcs main ll).funcs[x]? = some G) (internal : G.conv = .internal) :
    (cellsRawProgram l C rs funcs main ll).funcs[x]? = some G := by
  simp only [rawPublicArrProgram] at h
  have hlt := (Array.getElem?_eq_some_iff.mp h).1
  rw [Array.size_push] at hlt
  have hx : x < (ArrayNative.rawProgram l funcs main ll).funcs.size := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt | heq
    · exact hlt
    · exfalso
      subst heq
      rw [Array.getElem?_push_size, Option.some.injEq] at h
      subst h
      simp [Public.dropWrapper] at internal
  rw [Array.getElem?_push_lt hx] at h
  simp only [cellsRawProgram]
  rw [Array.getElem?_append_left hx, Array.getElem?_eq_getElem hx]
  exact h

theorem cellsRawProgram_size_ge {l : Layout} {C : Cfg.Program} {rs : List (Fir.FunId × String)}
    {funcs : List Lir.Func} (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout) :
    l.sourceCount ≤ (cellsRawProgram l C rs funcs main ll).funcs.size := by
  rw [← Array.length_toList, cellsRawProgram_funcs, List.length_append]
  omega

/-- The stage's runtime procedures are those `ArrayInline.inlineProgram` expects. -/
theorem cellsRawProgram_arrRuntimeFuncs {l : Layout} {C : Cfg.Program}
    {rs : List (Fir.FunId × String)} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs l (cellsRawProgram l C rs funcs main ll) :=
  let hr := rawPublicArrProgram_arrRuntimeFuncs (l := l) hlen main ll
  { incWrap := cellsRawProgram_of_public hr.incWrap rfl
    decWrap := cellsRawProgram_of_public hr.decWrap rfl
    incProc := cellsRawProgram_of_public hr.incProc rfl
    decProc := cellsRawProgram_of_public hr.decProc rfl
    allocWrap := fun i c hc => cellsRawProgram_of_public (hr.allocWrap i c hc) rfl
    allocProc := fun i c hc => cellsRawProgram_of_public (hr.allocProc i c hc) (gen_alloc_conv _)
    wrapEmpty := cellsRawProgram_of_public hr.wrapEmpty rfl
    wrapSize := cellsRawProgram_of_public hr.wrapSize rfl
    opsSize := cellsRawProgram_of_public hr.opsSize rfl
    wrapGet := fun k => cellsRawProgram_of_public (hr.wrapGet k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    wrapSet := fun k => cellsRawProgram_of_public (hr.wrapSet k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    wrapPush := fun k => cellsRawProgram_of_public (hr.wrapPush k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    opsGet := fun k => cellsRawProgram_of_public (hr.opsGet k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    opsSet := fun k => cellsRawProgram_of_public (hr.opsSet k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    opsPush := fun k => cellsRawProgram_of_public (hr.opsPush k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    wrapSetUniq := fun k => cellsRawProgram_of_public (hr.wrapSetUniq k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    wrapEnsureUniq := fun k => cellsRawProgram_of_public (hr.wrapEnsureUniq k) (by
      cases k with
      | boxed => rfl
      | packed pw => cases pw <;> rfl)
    wrapPushUniq := fun pw => cellsRawProgram_of_public (hr.wrapPushUniq pw) (by cases pw <;> rfl)
    opsPushUniq := fun pw => cellsRawProgram_of_public (hr.opsPushUniq pw) (by cases pw <;> rfl)
    sourceBound := cellsRawProgram_size_ge hlen main ll }

/-- The stage's constructor `reset`/`reuse` procedures are those `ArrayInline.inlineProgram`
expects. -/
theorem cellsRawProgram_arrReuseRuntimeFuncs {l : Layout} {C : Cfg.Program}
    {rs : List (Fir.FunId × String)} {funcs : List Lir.Func}
    (hlen : funcs.length = l.sourceCount) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrReuseRuntimeFuncs l (cellsRawProgram l C rs funcs main ll) :=
  let hr := rawPublicArrProgram_arrReuseRuntimeFuncs (l := l) hlen main ll
  { incProc := cellsRawProgram_of_public hr.incProc rfl
    decProc := cellsRawProgram_of_public hr.decProc rfl
    allocProc := fun i c hc => cellsRawProgram_of_public (hr.allocProc i c hc) (gen_alloc_conv _)
    isUniqueProc := cellsRawProgram_of_public hr.isUniqueProc rfl
    resetWrap := fun i c cls hc hcls => cellsRawProgram_of_public (hr.resetWrap i c cls hc hcls) rfl
    resetUWrap := fun i c cls hc hcls =>
      cellsRawProgram_of_public (hr.resetUWrap i c cls hc hcls) rfl
    reuseWrap := fun i c cls hc hcls => cellsRawProgram_of_public (hr.reuseWrap i c cls hc hcls) rfl
    reuseUWrap := fun i c cls hc hcls =>
      cellsRawProgram_of_public (hr.reuseUWrap i c cls hc hcls) rfl
    sourceBound := cellsRawProgram_size_ge hlen main ll }

theorem cellsSourceStage_arrRuntimeFuncs (P : Program) (pairs : List (Nat × Cfg.Fun))
    (rs : List (Fir.FunId × String)) (source : Nat → Lir.Func) (main : Nat) (ll : ListLayout := {}) :
    ArrayInline.ArrRuntimeFuncs (layoutOf P) (cellsSourceStage P pairs rs source main ll) :=
  cellsRawProgram_arrRuntimeFuncs (by simp [layoutOf]) main ll

/-! ## An accepted cells program -/

/-- **The program of an accepted cells `lowerPublic`**: `cellsBase` over the lowered source
functions, then the root functions of the exported roots `rs`, then `cx_drop`; `main` is the
first root wrapper. -/
theorem cells_lowerPublic_stage {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ main pairs functions rs,
      CellsAdmission F bodies P borrows uniqs ll slow main pairs functions ∧
      rs.Sublist (rootsOf config P) ∧
      lowered.runtime.program.funcs =
        (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs ++
          (cellsRootFuncs (layoutOf P) (consumed P pairs) rs ++
            [Public.dropWrapper (layoutOf P).decProc]).toArray ∧
      lowered.runtime.program.main = (cellsBase P functions main ll).funcs.size ∧
      lowered.runtime.roots = NatCells.wrappedRoots (cellsBase P functions main ll).funcs.size rs ∧
      lowered.runtime.init = (layoutOf P).init ∧
      lowered.drop = (cellsBase P functions main ll).funcs.size + 2 * rs.length := by
  obtain ⟨original, native, rfl, _⟩ := cells_lowerPublic_parts accepted
  obtain ⟨main, pairs, functions, rs, adm, sub, hprog, hroots, hinit, -⟩ :=
    cells_lowerNative_parts native
  have hsz := cellsBase_inst_size F P borrows slow functions main ll
  refine ⟨main, pairs, functions, rs, adm, sub, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [Public.Spec.assemble, hprog, wrapRoots_funcs]
    rw [← Array.toList_inj]
    simp
  · simp only [Public.Spec.assemble, hprog, wrapRoots_main, hsz]
  · simpa only [Public.Spec.assemble] using hroots
  · simpa only [Public.Spec.assemble] using hinit
  · simp only [Public.Spec.assemble, hprog, wrapRoots_funcs, Array.size_append,
      List.size_toArray, cellsRootFuncs_length, hsz]

section
variable {prog : Lir.Program} {B : Lir.Program} {T : List Lir.Func}

theorem cellsLowered_get_lt (hprog : prog.funcs = B.funcs ++ T.toArray) {f : Nat}
    (hf : f < B.funcs.size) : prog.funcs[f]? = B.funcs[f]? := by
  rw [hprog, Array.getElem?_append_left hf]

theorem cellsLowered_get_ge (hprog : prog.funcs = B.funcs ++ T.toArray) (i : Nat) :
    prog.funcs[B.funcs.size + i]? = T[i]? := by
  rw [hprog, Array.getElem?_append_right (by omega)]
  simp

end

section
variable {prog : Lir.Program} {B : Lir.Program} {l : Layout} {C : Cfg.Program}
  {rs : List (Fir.FunId × String)}

/-- The root wrapper of the `i`-th exported root is at `B.funcs.size + i`. -/
theorem cellsLowered_rootWrapper
    (hprog : prog.funcs = B.funcs ++ (cellsRootFuncs l C rs ++ [Public.dropWrapper l.decProc]).toArray)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    prog.funcs[B.funcs.size + i]? =
      some (Rt.NatCells.rootWrapper (ArrayNative.packedOpsFns l .w64).alloc f (rootArity C f) s) := by
  have hlt : i < (cellsRootFuncs l C rs).length := by
    rw [cellsRootFuncs_length]; have := (List.getElem?_eq_some_iff.1 hi).1; omega
  rw [cellsLowered_get_ge hprog, List.getElem?_append_left hlt]
  exact cellsRootFuncs_wrapper hi

/-- The placed export of the `i`-th exported root is at `B.funcs.size + rs.length + i`. -/
theorem cellsLowered_placed
    (hprog : prog.funcs = B.funcs ++ (cellsRootFuncs l C rs ++ [Public.dropWrapper l.decProc]).toArray)
    {i : Nat} {f : Fir.FunId} {s : String} (hi : rs[i]? = some (f, s)) :
    prog.funcs[B.funcs.size + rs.length + i]? =
      some (NatCells.placedExport f (rootArity C f) s) := by
  have hlt : rs.length + i < (cellsRootFuncs l C rs).length := by
    rw [cellsRootFuncs_length]; have := (List.getElem?_eq_some_iff.1 hi).1; omega
  rw [Nat.add_assoc, cellsLowered_get_ge hprog, List.getElem?_append_left hlt]
  exact cellsRootFuncs_placed hi

/-- `cx_drop` is after the root functions. -/
theorem cellsLowered_drop
    (hprog : prog.funcs = B.funcs ++ (cellsRootFuncs l C rs ++ [Public.dropWrapper l.decProc]).toArray) :
    prog.funcs[B.funcs.size + 2 * rs.length]? = some (Public.dropWrapper l.decProc) := by
  rw [cellsLowered_get_ge hprog, List.getElem?_append_right (by simp [cellsRootFuncs_length]),
    cellsRootFuncs_length]
  simp

end

end IxCC.Cfg.Rc.Proof.Array.Cells
