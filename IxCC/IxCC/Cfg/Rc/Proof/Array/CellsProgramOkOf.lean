import IxCC.Cfg.Rc.Proof.Array.CellsActivation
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

/-- **The stage of an admitted cells compile satisfies `CellsProgramOk`**, given the contracts of
the library entries (`EntriesCover`). -/
theorem CellsAdmission.programOk {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) {ok : Own.Body → Prop}
    (entries : EntriesCover (cellsTablesOf F P pairs slow).slow
      (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      (ownTables (cellsTablesOf F P pairs slow).base) ok) :
    CellsProgramOk F P pairs slow (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      ok := by
  have hlen := cellsStage_sources_length (cellsTablesOf F P pairs slow) P pairs
  have hm := cellsStage_lookupMono (R := cellsTablesOf F P pairs slow) (P := P) (pairs := pairs)
    (rs := rs) (entry := entry) (ll := ll)
  have runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P)
      (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll) :=
    cellsSourceStage_arrRuntimeFuncs P pairs rs _ entry ll
  have wrap : ArrWrapperOk (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll)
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
    { user := fun f hf user => cellsStage_user (rs := rs) (ll := ll) adm.lowered.1 entry hf user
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
