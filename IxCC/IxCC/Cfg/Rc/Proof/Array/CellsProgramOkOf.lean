import IxCC.Cfg.Rc.Proof.Array.CellsActivation
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsCallArgs
import IxCC.Cfg.Rc.Proof.Ordinary
import IxCC.Cfg.Rc.Proof.CheckN

/-! # The program of a cells compile satisfies `CellsProgramOk` (`IxCC.Cfg.Rc.Proof.Array.Cells`)

`CellsAdmission.programOk`: the stage of an admitted cells compile,
`cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll` (the source functions before
pruning and splitting, the library's overflow stops made heap stops, then the runtime procedures
of the array route, the root functions and `cx_drop`), satisfies every field of `CellsProgramOk`
given the library entries' contracts (`EntriesCover`).

* `LookupMono`, `FnsOk.mono`, `ArrWrapperOk.mono`: the runtime facts carry over to a program that
  keeps every function of internal convention at its id;
* `arrStaticOpId_natCells`, `ArrWrapperOk.congr_wrapId`: the wrapper ids of the cells route
  (`arrStaticOpId … true`) differ from the array route's only at `ofLimbs`, which `ArrWrapperOk`
  does not constrain. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Rc IxCC.Rt.Rc.Array

/-! ## Runtime facts under a larger program -/

/-- `P'` holds every function of internal convention of `P` at the same id. -/
def LookupMono (P P' : Lir.Program) : Prop :=
  ∀ ⦃x : Nat⦄ ⦃G : Lir.Func⦄, P.funcs[x]? = some G → G.conv = .internal → P'.funcs[x]? = some G

theorem FnsOk.mono {P P' : Lir.Program} (hm : LookupMono P P') {t : Ops.Fns} {k : ElemKind}
    (h : FnsOk P t k) : FnsOk P' t k where
  inc := hm h.inc rfl
  dec := hm h.dec rfl
  classFor := hm h.classFor rfl
  classWords := hm h.classWords rfl
  alloc := hm h.alloc rfl
  copy := hm h.copy rfl
  incs := hm h.incs rfl

theorem arrOpWrapperFunc_conv {t : ArrWrapperFns} {ll : ListLayout} {op : Src.ArrOp}
    {wf : Lir.Func} (h : arrOpWrapperFunc t ll op = some wf) : wf.conv = .internal := by
  cases op <;> simp only [arrOpWrapperFunc, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    rfl

theorem packedOpWrapperFunc_conv {t : ArrWrapperFns} {k : ElemKind} {ll : ListLayout}
    {op : Src.ArrOp} {wf : Lir.Func} (h : packedOpWrapperFunc t k ll op = some wf) :
    wf.conv = .internal := by
  cases op <;> simp only [packedOpWrapperFunc, Option.some.injEq, reduceCtorEq] at h <;>
    subst h <;> first | rfl | (cases k <;> rfl)

theorem ArrWrapperOk.mono {P P' : Lir.Program} (hm : LookupMono P P') {t : ArrStaticFns}
    {wrapId : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (h : ArrWrapperOk P t wrapId ll) : ArrWrapperOk P' t wrapId ll where
  fns := FnsOk.mono hm h.fns
  dec := hm h.dec rfl
  size := hm h.size rfl
  get := hm h.get rfl
  set := hm h.set rfl
  push := hm h.push rfl
  pop := hm h.pop rfl
  extract := hm h.extract rfl
  copySlice := hm h.copySlice rfl
  ofList := hm h.ofList rfl
  consCell := hm h.consCell rfl
  toList := hm h.toList rfl
  packedFns pw := FnsOk.mono hm (h.packedFns pw)
  packedDec := h.packedDec
  packedGet pw := hm (h.packedGet pw) rfl
  packedSet pw := hm (h.packedSet pw) rfl
  packedPush pw := hm (h.packedPush pw) rfl
  packedPop pw := hm (h.packedPop pw) rfl
  packedExtract pw := hm (h.packedExtract pw) rfl
  packedCopySlice pw := hm (h.packedCopySlice pw) rfl
  packedOfList pw := hm (h.packedOfList pw) rfl
  packedToList pw := hm (h.packedToList pw) rfl
  wrapperBoxed op hsup := by
    obtain ⟨fn, wf, h1, h2, h3⟩ := h.wrapperBoxed op hsup
    exact ⟨fn, wf, h1, h2, hm h3 (arrOpWrapperFunc_conv h2)⟩
  wrapperPacked pw op := by
    have hp := h.wrapperPacked pw op
    cases op
    all_goals first
      | trivial
      | exact hp
      | (intro hw
         obtain ⟨fn, h1, h2⟩ := hp hw
         exact ⟨fn, h1, hm h2 rfl⟩)
      | (obtain ⟨fn, wf, h1, h2, h3⟩ := hp
         exact ⟨fn, wf, h1, h2, hm h3 (packedOpWrapperFunc_conv h2)⟩)

/-! ## The wrapper ids of the cells route -/

/-- **The cells route resolves the same wrapper as the array route** for every operation but
`ofLimbs`. -/
theorem arrStaticOpId_natCells (l : Layout) (k : ElemKind) {op : Src.ArrOp}
    (hop : op ≠ .ofLimbs) :
    ArrayNative.arrStaticOpId l k op true = ArrayNative.arrStaticOpId l k op := by
  cases k with
  | boxed => rfl
  | packed pw =>
    cases op <;> first | rfl | exact absurd rfl hop

theorem ArrWrapperOk.congr_wrapId {P : Lir.Program} {t : ArrStaticFns}
    {wrapId wrapId' : ElemKind → Src.ArrOp → Option Lir.FunId} {ll : ListLayout}
    (h : ArrWrapperOk P t wrapId ll) (agree : ∀ k op, op ≠ .ofLimbs → wrapId' k op = wrapId k op) :
    ArrWrapperOk P t wrapId' ll :=
  { h with
    wrapperBoxed := fun op hsup => by
      have hne : op ≠ .ofLimbs := by
        rintro rfl
        simp [supportedArrOp] at hsup
      rw [agree _ _ hne]
      exact h.wrapperBoxed op hsup
    wrapperPacked := fun pw op => by
      have hp := h.wrapperPacked pw op
      cases op
      all_goals first
        | trivial
        | simpa only [agree, ne_eq, reduceCtorEq, not_false_eq_true] using hp }

/-! ## Lookups of the stage -/

section
variable {R : Rt.NatCells.CellTables} {P : Program} {pairs : List (Nat × Cfg.Fun)}
  {rs : List (Fir.FunId × String)} {entry : Nat} {ll : ListLayout}

/-- The source functions of the stage are as many as the layout's source functions. -/
theorem cellsStage_sources_length (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) :
    ((List.range P.base.size).map (cellsRawSource R (consumed P pairs))).length =
      (layoutOf P).sourceCount := by
  simp [layoutOf]

/-- The stage holds every internal function of the array route's program over its source
functions. -/
theorem cellsStage_lookupMono :
    LookupMono
      (rawPublicArrProgram (layoutOf P)
        ((List.range P.base.size).map (cellsRawSource R (consumed P pairs))) entry ll)
      (cellsStage R P pairs rs entry ll) :=
  by
  intro _ _ h internal
  exact cellsRawProgram_of_public h internal

end

/-! ## The tables -/

theorem cellsTablesOf_natGcd (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).base.natGcd = (layoutOf P).init + 2 := by
  rw [cellsTablesOf_eq]
  rfl

theorem cellsTablesOf_leafAlloc (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).leafAlloc =
      some (ArrayNative.packedOpsFns (layoutOf P) .w64).alloc := by
  rw [cellsTablesOf_eq]
  rfl

/-! ## The program -/

/-- **A user function of `cellsPtrEqStage`**: laid out by `LoweredCells`, unguarded when
`lookupEntry = none`, and `PtrEq.instrumentFuncAtBase` of the raw function when `some e`. -/
theorem cellsPtrEqStage_user {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {rs : List (Fir.FunId × String)}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (entry : Nat) {f : Nat} (hf : f < P.base.size)
    (user : (cellsTablesOf F P pairs slow).slow.library f = false) :
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧
      (cellsPtrEqStage F P pairs borrows slow rs entry ll).funcs[f]? = some function ∧
      LoweredCells (cellsTablesOf F P pairs slow) f fd function starts ∧
      (PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = none →
        LoweredCells.Unguarded function starts) ∧
      (∀ e, PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f = some e →
        ∃ orig base,
          orig.blocks.isEmpty = false ∧
          (∀ p ∈ orig.params, p < base) ∧
          (e.hasSelfTail = true → PtrEq.isLoopEntry orig = true) ∧
          function = PtrEq.instrumentFuncAtBase (layoutOf P) e base orig) := by
  obtain ⟨fd, Fsplit, hfd, hfunction, -⟩ :=
    (functionsCells_spec adm.lowered.1).2 (i := f) (f := f) (by simp [hf])
  obtain ⟨params, raw, hraw, -, -⟩ := functionCells_spec hfunction
  have tables : funTables (cellsTablesOf F P pairs slow) f = cellsTablesOf F P pairs slow := by
    simp [funTables, user]
  have blocks : funBlocks (cellsTablesOf F P pairs slow) f raw = raw := by
    simp [funBlocks, user]
  have hrawR : Rt.NatCells.functionRaw' (cellsTablesOf F P pairs slow) f fd = .ok (params, raw) := by
    rw [← tables]; exact hraw
  obtain ⟨starts, layout, hung⟩ := functionCells'_lowered_unguarded hrawR s!"f{f}" .internal
  let rawFn : Lir.Func :=
    { name := s!"f{f}", params, results := 1, blocks := raw.toArray, conv := .internal }
  have hrawSrc : cellsRawSource (cellsTablesOf F P pairs slow) (consumed P pairs) f = rawFn := by
    simp [cellsRawSource, hfd, hraw, blocks, rawFn]
  have hrawNe : rawFn.blocks.isEmpty = false := by
    have hne := functionCells'_ne_nil hrawR
    cases hrawL : raw with
    | nil => exact absurd hrawL hne
    | cons _ _ => simp [rawFn, hrawL]
  have hbaseGt : ∀ p ∈ rawFn.params, p < cellsPtrEqBase F P pairs slow f := by
    intro p hp
    have hpr : (cellsPrunedSource (cellsTablesOf F P pairs slow) (consumed P pairs) f).splitCriticalEdges.params =
        rawFn.params := by
      have hsp : ∀ G : Lir.Func, G.splitCriticalEdges.params = G.params := fun G => by
        unfold Lir.Func.splitCriticalEdges; dsimp only; split <;> rfl
      rw [hsp]; simp [cellsPrunedSource, hfd, hraw, rawFn]
    exact PtrEq.freshBase_gt_param _ (hpr ▸ hp)
  have hlookup : (cellsPtrEqStage F P pairs borrows slow rs entry ll).funcs[f]? =
      some (cellsPtrEqSource F P pairs borrows slow f) := by
    rw [cellsPtrEqStage, cellsSourceStage_get, ite_eq_left hf]
  cases he : PtrEq.lookupEntry (cellsPtrEqPlan F P borrows slow) f with
  | none =>
    have hEq : cellsPtrEqSource F P pairs borrows slow f = rawFn := by
      simp [cellsPtrEqSource, PtrEq.instrumentAtBase, he, hrawSrc]
    refine ⟨fd, rawFn, starts, hfd, hEq ▸ hlookup, layout, fun _ => hung, ?_⟩
    intro e' he'
    cases he'
  | some e =>
    have hEq : cellsPtrEqSource F P pairs borrows slow f =
        PtrEq.instrumentFuncAtBase (layoutOf P) e (cellsPtrEqBase F P pairs slow f) rawFn := by
      simp [cellsPtrEqSource, PtrEq.instrumentAtBase, he, hrawSrc]
    obtain ⟨_, _, hfidEq, cand, _, hbuild⟩ := PtrEq.lookupEntry_buildPlan_spec he
    obtain ⟨hfid', hpfx', _, _, _, _, _, fdF, _, _, _, _, _, _, hfdFLkp, hlenFdF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hhasSelf⟩ :=
      PtrEq.buildEntry?_spec hbuild
    have hcfEq : cand.fid = f := hfid'.symm.trans hfidEq
    have hfdF' : F.fun? f = some fdF := hcfEq ▸ hfdFLkp
    have hparamsEqF : fd.params.length = fdF.params.length := by
      simpa using congrArg List.length (consumed_params adm hfdF' hfd)
    have hrawParamsLen : rawFn.params.length = fd.params.length := by
      obtain ⟨b0, hhead, hb0⟩ := functionCells'_head hrawR
      obtain ⟨_, _, h1 | h2 | ⟨_, _, _, h3 | h4⟩ | hlg⟩ := layout.entry hb0
      · simp only [Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
        exact congrArg List.length h1.2.2
      · simp only [Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
        exact h2.2.2.2.2.2
      · simp only [Cfg.Fun.params, hhead, Option.map_some, Option.getD_some]
        exact congrArg List.length h3.2.2
      · simp only [Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
        exact h4.2.2.2.2.2
      · simp only [Cfg.Fun.params, hhead, Option.map_some, Option.getD_some, List.length_map]
        exact hlg.2.2.2.2.2.1
    have hlenE : rawFn.params.length = e.prefixLen + 2 := by rw [hrawParamsLen, hparamsEqF, hlenFdF, hpfx']
    obtain ⟨pa, pb, hdrop, _, _⟩ := PtrEq.drop_eq_pair_getElem? hlenE
    have hselfLoop : e.hasSelfTail = true → Rt.Proof.mergedOf fd = false ∧ PtrEq.isLoopEntry rawFn = true := by
      intro hst
      have hcodeSelf : PtrEq.codeHasSelfTail f fdF.body = true := by
        rw [← hcfEq, ← hhasSelf]; exact hst
      have ⟨hm, hle⟩ := cellsAdmission_codeHasSelfTail_isLoopEntry adm hf hfdF' hfd hcodeSelf
      exact ⟨hm, hrawSrc ▸ hle⟩
    cases hst : e.hasSelfTail with
    | false =>
      have hnoLoop : PtrEq.isLoopGuard e rawFn = false := by simp [PtrEq.isLoopGuard, hst]
      refine ⟨fd, PtrEq.instrumentFuncAtBase (layoutOf P) e (cellsPtrEqBase F P pairs slow f) rawFn,
        starts.map (· + 2), hfd, hEq ▸ hlookup,
        loweredCells_instrumentFuncAtBase layout hung hrawNe hdrop hnoLoop, ?_, ?_⟩
      · intro h; cases h
      · intro e' he'
        cases he'
        exact ⟨rawFn, cellsPtrEqBase F P pairs slow f, hrawNe, hbaseGt,
          (fun h => by rw [hst] at h; cases h), rfl⟩
    | true =>
      obtain ⟨hmerged, hleRaw⟩ := hselfLoop hst
      have hloop : PtrEq.isLoopGuard e rawFn = true := by simp [PtrEq.isLoopGuard, hst, hleRaw]
      refine ⟨fd, PtrEq.instrumentFuncAtBase (layoutOf P) e (cellsPtrEqBase F P pairs slow f) rawFn,
        starts.map PtrEq.shiftLoopTarget, hfd, hEq ▸ hlookup,
        loweredCells_instrumentFuncAtBase_loop layout hung hmerged hloop hlenE hdrop hbaseGt, ?_, ?_⟩
      · intro h; cases h
      · intro e' he'
        cases he'
        exact ⟨rawFn, cellsPtrEqBase F P pairs slow f, hrawNe, hbaseGt, fun _ => hleRaw, rfl⟩

/-- The `PtrEq`-instrumented stage of an admitted cells compile satisfies `CellsPtrEqOk`. -/
theorem CellsAdmission.ptrEqOk {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) :
    CellsPtrEqOk F P pairs borrows slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) where
  userLayout := fun _ hf user => cellsPtrEqStage_user (rs := rs) adm entry hf user

/-- **The `PtrEq`-instrumented stage of an admitted cells compile satisfies `CellsProgramOk`**,
given the contracts of the library entries (`EntriesCover`). -/
theorem CellsAdmission.programOk {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) {ok : Own.Body → Prop}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      (ownTables (cellsTablesOf F P pairs slow).base) ok) :
    CellsProgramOk F P pairs slow (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      ok := by
  have hlen : ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)).length =
      (layoutOf P).sourceCount := by simp [layoutOf]
  have hm : LookupMono
      (rawPublicArrProgram (layoutOf P)
        ((List.range P.base.size).map (cellsPtrEqSource F P pairs borrows slow)) entry ll)
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) :=
    fun _ _ h internal => cellsRawProgram_of_public h internal
  have runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P)
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) :=
    cellsSourceStage_arrRuntimeFuncs P pairs rs _ entry ll
  have wrap : ArrWrapperOk (cellsPtrEqStage F P pairs borrows slow rs entry ll)
      (ArrayNative.staticFns (layoutOf P))
      (fun k op => ArrayNative.arrStaticOpId (layoutOf P) k op true) ll :=
    ArrWrapperOk.congr_wrapId (ArrWrapperOk.mono hm (arrRaw_wrapperOk hlen entry ll))
      fun k _ hop => arrStaticOpId_natCells (layoutOf P) k hop
  have htables := generate_tables (checkScopedProgramN_generate adm.scopedProgram)
  have hctorsEq : P.base.ctors = F.ctors := congrArg Own.Tables.ctors htables
  have hknownEq : P.base.known = F.known := congrArg Own.Tables.known htables
  have hlcMatch : ListCtorsMatch ll (Fir.listCtors F.ctors F.known) := by
    intro nilC consC hEq
    have hlcEq : Fir.listCtors P.base.ctors P.base.known = some (nilC, consC) := by
      rw [hctorsEq, hknownEq, hEq]
    have hneNone : (Fir.listCtors P.base.ctors P.base.known).isNone = false := by
      rw [hlcEq]; rfl
    have hm' : ArrayNative.listLayoutMatches P.base.ctors P.base.known ll = true := by
      have hlm := adm.listMatch
      simp only [hneNone, Bool.and_false, Bool.false_or] at hlm
      exact hlm
    obtain ⟨n', c', hlc', hmat', -, -⟩ :=
      listLayoutMatches_spec (pairs := pairs) adm.listLayoutOk hm'
    rw [hlcEq] at hlc'
    cases hlc'
    exact hmat' nilC consC rfl
  refine
    { user := fun f hf user => by
        obtain ⟨fd, fn, st, hfd, hfn, hL, -⟩ := cellsPtrEqStage_user (rs := rs) adm entry hf user
        exact ⟨fd, fn, st, hfd, hfn, hL⟩
      runtime
      reuse := cellsRawProgram_arrReuseRuntimeFuncs hlen entry ll
      entries
      gcd := by
        rw [cellsTablesOf_natGcd]
        exact hm (arrRaw_natGcd hlen entry ll) rfl
      incWrap := fun inc hinc => by
        simp only [cellsTablesOf_slow, cellsSlow, Option.some.injEq] at hinc
        subst hinc
        exact ⟨(layoutOf P).incProc, runtime.incWrap, runtime.incProc⟩
      uniqWrap := fun uq huq => by
        simp only [cellsTablesOf_slow, cellsSlow, Option.some.injEq] at huq
        subst huq
        exact ⟨_, _, ll, wrap, runtime.wrapEnsureUniq (.packed .w64)⟩
      leaf := ⟨((ArrayNative.staticFns (layoutOf P)).packed .w64).ops,
        cellsTablesOf_leafAlloc F P pairs slow, wrap.packedFns .w64⟩
      wrappers := ⟨ll, adm.listLayoutOk, hlcMatch, wrap⟩
      ofLimbs := hm ((arrRaw_arrayProc hlen entry 127 (by omega) ll).trans rfl) rfl
      freeLeaf := hm (arrRaw_freeLeaf hlen entry ll) rfl }

/-! ## The entries bundle -/

/-- **The entries bundle of a cells compile from its entries' contracts**: the increment and
uniqueness procedures are present in every cells compile (`cellsSlow`), so `EntriesCover` asks
only the contract of each library entry the compile has. -/
theorem cellsEntriesCover {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp : Lir.Program} {ok : Own.Body → Prop}
    (contracts : ∀ op ∈ Rt.NatCells.natPrims, ∀ g, slow.entry op = some g →
      (op ∈ decLeafPrims →
        EntryDecOk lp g op (ownTables (cellsTablesOf F P pairs slow).base) ok) ∧
      (op ∉ decLeafPrims → EntryOk lp g op ok)) :
    EntriesCover (cellsTablesOf F P pairs slow).slow lp
      (ownTables (cellsTablesOf F P pairs slow).base) ok where
  entry := contracts
  inc := by rw [cellsTablesOf_slow]; rfl
  unique := by rw [cellsTablesOf_slow]; rfl

/-- **The entries bundle of a cells compile without library entries** holds outright. -/
theorem cellsEntriesCover_of_none {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {lp : Lir.Program}
    {ok : Own.Body → Prop} (none : ∀ op, slow.entry op = none) :
    EntriesCover (cellsTablesOf F P pairs slow).slow lp
      (ownTables (cellsTablesOf F P pairs slow).base) ok :=
  cellsEntriesCover fun op _ g hg => by rw [none op] at hg; cases hg

end IxCC.Cfg.Rc.Proof.Array.Cells
