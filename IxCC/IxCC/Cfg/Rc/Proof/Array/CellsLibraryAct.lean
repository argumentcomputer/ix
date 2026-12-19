import IxCC.Cfg.Rc.Proof.Array.CellsStageLibrary
import IxCC.Cfg.Rc.Proof.Array.CellsResultLib
import IxCC.Cfg.Rc.Proof.Array.CellsProgramOkOf
import IxCC.Cfg.Rc.Proof.Array.CellsAdmissionFacts
import IxCC.Cfg.Rc.Proof.Array.CellsRawResult
import IxCC.Cfg.Rc.Proof.Array.CellsBindContinue
import IxCC.Cfg.Rc.Proof.Array.CellsArgResult
import IxCC.Cfg.Rc.Proof.Array.CellsCtlResult
import IxCC.Cfg.Rc.Proof.Array.CellsEntryResult
import IxCC.Cfg.Rc.Proof.Array.CellsPhysical
import IxCC.Rt.Proof.Check

/-! # Library activations and stop transfer for the cell lowering

`cellsStageRaw` lowers each library function `f` (`(NatCells.libSet F slow).contains f = true`)
under `libTablesOf F P pairs slow := libraryTables (cellsTablesOf F P pairs slow)`, where every
slow entry is `none`, and `cellsStage_libStopped` turns every `fail .natOverflow` block inside a
library function into `fail .heap` (`FailsHeap.of_libStopped`).

* `LibConsumedCursor`, `LibFrameState`, `LibProgramOk`, `LibActivation`: the library counterparts
  of `CellsActivation` over the raw stage `lp'`, carrying `inLib` and `NatCells.AllBinds
  NatCells.PrimOk` across continuations and join declarations.
* `CellsAdmission.libProgramOk`: every admitted cells compile satisfies `LibProgramOk` on
  `cellsStageRaw` and `cellsStage` with no `EntriesCover` premise.
* `libOverflow_failsHeap`, `lib_check_br_star`, `lib_check_ovf_star`, `lib_check_mulOvf_star`:
  lifting overflow stops in library functions of `lp'` to `FailsHeap lp`.
* `lib_bind_frame`, `lib_bind_continue`, `LibActivation.declare`, `lib_declare_result`,
  `lib_entry_activation`: activation transport and library function entry. -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Cfg.Rc.Proof.Physical.Bridge IxCC.Cfg.Rc.Proof.Physical.Bridge.RawW
open IxCC.Rt IxCC.Rt.Proof IxCC.Rt.Lower IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Array
open IxCC.Lir (Word VReg)
open IxCC.X86 (Memory)
open IxCC.Src (NatMap)
open IxCC.Own (RVal Heap Body Cell AllocPol)
open IxCC.Own.Rc
open IxCC.Own.Plain (Ctx JCtx checkCode)

/-! ## Library tables -/

/-- The cell tables used to lower every library function of a cells compile. -/
abbrev libTablesOf (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) : Rt.NatCells.CellTables :=
  libraryTables (cellsTablesOf F P pairs slow)

theorem libTablesOf_funTables {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f : Nat}
    (hlib : (cellsTablesOf F P pairs slow).slow.library f = true) :
    funTables (cellsTablesOf F P pairs slow) f = libTablesOf F P pairs slow := by
  simp [funTables, hlib, libTablesOf]

theorem library_true_of_lib {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f : Nat}
    (hlib : (NatCells.libSet F slow).contains f = true) :
    (cellsTablesOf F P pairs slow).slow.library f = true :=
  hlib

theorem cellsLib_true_of_lib {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {f : Nat} (hf : f < P.base.size)
    (hlib : (NatCells.libSet F slow).contains f = true) :
    cellsLib (cellsTablesOf F P pairs slow) P.base.size f = true := by
  simp [cellsLib, hf, library_true_of_lib hlib]

/-! ## Library frame, program and activation -/

/-- A cell-lowering position of a library function in the raw stage `lp'`. -/
def LibConsumedCursor (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' : Lir.Program) (source : Cfg.Frame) (target : Lir.Frame)
    (uniqSets : ArrayUniq.ProgramUniqSets) : Prop :=
  ∃ rest, source.rest.mapM (fun instr =>
      ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr uniqSets true true) =
        .ok rest ∧
    CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp' { source with rest } target

/-- The frame of an activation of a library function in `lp'`. -/
structure LibFrameState (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' : Lir.Program) (addresses : AddressMap)
    (H : Own.Heap true) (bound : Nat) (function : Cfg.Fun) (source : Cfg.Frame)
    (target : Lir.Frame) (uniqSets : ArrayUniq.ProgramUniqSets) : Prop where
  lookup : (consumed P pairs).fun? source.fn = some function
  cursor : LibConsumedCursor F P pairs slow lp' source target uniqSets
  env : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses bound source
    target.env
  bounded : Own.Plain.EnvBounded H.size source.env
  compatible : ArrFusedCtorOk (arrTablesOf P pairs)
    (Rt.Proof.Fused (libTablesOf F P pairs slow).base function) source.env
  fused : ∀ block, function.blocks[source.blk]? = some block →
    FusedDoneCells (libTablesOf F P pairs slow) function block H source
  tested : ∀ block, function.blocks[source.blk]? = some block →
    TestedWord (libTablesOf F P pairs slow) function block addresses source target.env

/-- What library simulation reads of the raw stage `lp'` and the stop-rewritten stage `lp`. -/
structure LibProgramOk (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' lp : Lir.Program) : Prop where
  libStopped : LibStopped lp' lp (cellsLib (cellsTablesOf F P pairs slow) P.base.size)
  libFun : ∀ f, f < P.base.size → (cellsTablesOf F P pairs slow).slow.library f = true →
    ∃ fd function starts, (consumed P pairs).fun? f = some fd ∧ lp'.funcs[f]? = some function ∧
      LoweredCells (libTablesOf F P pairs slow) f fd function starts ∧
      LoweredCells.Unguarded function starts
  runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P) lp'
  reuse : ArrayInline.ArrReuseRuntimeFuncs (layoutOf P) lp'
  leaf : ∃ t : Rt.Rc.Array.Ops.Fns, (libTablesOf F P pairs slow).leafAlloc = some t.alloc ∧
    FnsOk lp' t (.packed .w64)
  wrappers : ∃ ll : ListLayout, ll.ok = true ∧
    ListCtorsMatch ll (Fir.listCtors F.ctors F.known) ∧
    ArrWrapperOk lp' (ArrayNative.staticFns (layoutOf P))
      (fun k op => ArrayNative.arrStaticOpId (layoutOf P) k op true) ll
  ofLimbs : lp'.funcs[ArrayNative.ofLimbsId (layoutOf P)]? =
    some (Rt.Rc.Array.wrapOfLimbs ((ArrayNative.staticFns (layoutOf P)).forKind (.packed .w64)))
  freeLeaf : lp'.funcs[ArrayNative.freeLeafId (layoutOf P)]? = some Rt.Rc.Gen.freeLeaf

/-- An activation of a library function in the raw stage `lp'`. -/
structure LibActivation (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' : Lir.Program) (H : Own.Heap true) (addresses : AddressMap)
    (memory : X86.Memory) (external : Nat → Nat)
    (live : List Fir.Var) (Γ : Ctx) (Δ : JCtx) (sourceEnv : Fir.Env) (ownedEnv : Own.Env)
    (roots : List Own.RVal) (lex : Own.Plain.Joins) (sourceJoins : List Fir.JEntry)
    (ownedJoins : List Own.Plain.JEntry) (code : Own.Plain.Code) (bound : Nat)
    (function : Cfg.Fun) (source : Cfg.Frame) (target : Lir.Frame)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (retUniq : Bool)
    (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (uniqSets : ArrayUniq.ProgramUniqSets) (uniqVars : Src.NatSet)
    (strictCtor0 : Bool) (duns : Own.Plain.DunSigs) (retDun : Bool) (jDuns : Own.Plain.JDun) :
    Prop where
  owned : Own.Plain.OwnedState (Own.Plain.signatures F) H external live Γ sourceEnv ownedEnv roots
    lex Δ sourceJoins ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals
    jUniqs strictCtor0 duns retDun jDuns
  typed : checkCode Δ Γ code borrows uniqs retUniq F.ctors F.known jUniqs strictCtor0 true
    duns retDun jDuns = .ok ()
  layout : At F P source ownedEnv ownedJoins code rslots
  frame : LibFrameState F P pairs slow lp' addresses H bound function source target uniqSets
  shape : CellsShapeState F (cellsL F P) H addresses memory source.fn Γ sourceEnv ownedEnv
    sourceJoins ownedJoins code
  scope : Own.Plain.scopeOk (Own.Plain.signatures F) live (Own.Plain.stackArities sourceJoins)
    (Own.Plain.eraseCode code) = true
  running : target.dsts = []
  noToList : F.hasToList = false → (Own.Plain.eraseCode code).hasToList = false
  joinsNoToList : F.hasToList = false → ∀ je ∈ sourceJoins, je.body.hasToList = false
  uok : ArrayUniq.UOk Γ uniqVars
  uniqSetsOk : ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf) uniqVars
    code
  joinsUniqOk : ∀ je ∈ ownedJoins,
    ArrayUniq.UniqSetsOk uniqs F.ctors jUniqs (uniqSets.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  uniqDecsOk : DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
    uniqVars code
  joinsDecsOk : ∀ je ∈ ownedJoins,
    DropUniq.UniqDecsOkSome uniqs F.ctors jUniqs (uniqSets.decs.getD source.fn .leaf)
      (ArrayUniq.joinEntryUniq je.params (jUniqs.getD je.id [])) je.body
  projNotIn : ProjNotIn Γ uniqVars
  slotsNonArr : SlotsNonArr H Γ rslots
  inLib : (NatCells.libSet F slow).contains source.fn = true
  primOk : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode code)
  joinsPrimOk : ∀ je ∈ sourceJoins, NatCells.AllBinds NatCells.PrimOk je.body

/-- Every library activation's code at `clock` has its `CellsResultAt` in `lp`. -/
def LibPhysicalAtClock (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' lp : Lir.Program) (clock : Nat)
    (borrows : Own.Plain.BorrowSigs) (bodies : Src.NatMap Own.Plain.Code)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs) : Prop :=
  ∀ (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (H : Own.Heap true) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
      duns retDun jDuns →
    CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-- The single-code slice of `LibPhysicalAtClock`. -/
def LibPhysicalCode (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) (lp' lp : Lir.Program) (clock : Nat)
    (sourceJoins : List Fir.JEntry) (code : Own.Plain.Code)
    (borrows : Own.Plain.BorrowSigs) (bodies : Src.NatMap Own.Plain.Code)
    (uniqs : Own.Plain.UniqSigs) (duns : Own.Plain.DunSigs) : Prop :=
  ∀ (H : Own.Heap true) (addresses : AddressMap) (external : Nat → Nat)
    (retUniq : Bool) (priv : Nat → Prop) (rslots : Src.NatMap Own.RVal) (slotVals : List Own.RVal)
    (jUniqs : Own.Plain.JUniq) (retDun : Bool) (jDuns : Own.Plain.JDun) (uniqVars : Src.NatSet)
    (live : List Fir.Var) (Γ : Own.Plain.Ctx) (Δ : Own.Plain.JCtx) (sourceEnv : Fir.Env)
    (ownedEnv : Own.Env) (roots : List Own.RVal) (lex : Own.Plain.Joins)
    (ownedJoins : List Own.Plain.JEntry)
    (sourceFunction : Fir.Fun) (function : Cfg.Fun)
    (source : Cfg.Frame) (target : Lir.Frame) (memory : X86.Memory)
    (context base bump limit : Lir.Word) (regionBytes : Nat)
    (slots : List Slot) (lists : Nat → List Lir.Word) (callers : List Lir.Frame),
    F.fun? source.fn = some sourceFunction →
    LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv ownedEnv
      roots lex sourceJoins ownedJoins code (funcFirst bodies source.fn sourceFunction) function
      source target borrows uniqs retUniq priv rslots slotVals jUniqs
      (arrUniqSetsOf F bodies borrows uniqs true) uniqVars (!Own.Plain.mapHasEnsureUnique bodies)
      duns retDun jDuns →
    CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists →
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock sourceEnv sourceJoins (Own.Plain.eraseCode code))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun

/-! ## `LibProgramOk` for the cells stage -/

theorem cellsStageRaw_sources_length (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) :
    ((List.range P.base.size).map (cellsRawSourceRaw R (consumed P pairs))).length =
      (layoutOf P).sourceCount := by
  simp [layoutOf]

theorem cellsStageRaw_lookupMono (R : Rt.NatCells.CellTables) (P : Program)
    (pairs : List (Nat × Cfg.Fun)) (rs : List (Fir.FunId × String)) (entry : Nat)
    (ll : ListLayout) :
    LookupMono
      (rawPublicArrProgram (layoutOf P)
        ((List.range P.base.size).map (cellsRawSourceRaw R (consumed P pairs))) entry ll)
      (cellsStageRaw R P pairs rs entry ll) := by
  intro _ _ h internal
  exact cellsRawProgram_of_public h internal

/-- Every admitted cells compile satisfies `LibProgramOk` on `cellsStageRaw` and `cellsStage`. -/
theorem CellsAdmission.libProgramOk {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) :
    LibProgramOk F P pairs slow
      (cellsStageRaw (cellsTablesOf F P pairs slow) P pairs rs entry ll)
      (cellsStage (cellsTablesOf F P pairs slow) P pairs rs entry ll) := by
  have hlen := cellsStageRaw_sources_length (cellsTablesOf F P pairs slow) P pairs
  have hm := cellsStageRaw_lookupMono (cellsTablesOf F P pairs slow) P pairs rs entry ll
  have runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P)
      (cellsStageRaw (cellsTablesOf F P pairs slow) P pairs rs entry ll) :=
    cellsStageRaw_arrRuntimeFuncs _ P pairs rs entry ll
  have wrap : ArrWrapperOk (cellsStageRaw (cellsTablesOf F P pairs slow) P pairs rs entry ll)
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
    { libStopped := cellsStage_libStopped (cellsTablesOf F P pairs slow) P pairs rs entry ll
      libFun := fun f hf hlib => by
        obtain ⟨fd, func, starts, hfd, hfunc, hlay, hung⟩ :=
          cellsStageRaw_unguarded (rs := rs) (ll := ll) adm.lowered.1 entry hf
        rw [libTablesOf_funTables hlib] at hlay
        exact ⟨fd, func, starts, hfd, hfunc, hlay, hung⟩
      runtime
      reuse := cellsRawProgram_arrReuseRuntimeFuncs hlen entry ll
      leaf := ⟨((ArrayNative.staticFns (layoutOf P)).packed .w64).ops,
        cellsTablesOf_leafAlloc F P pairs slow, wrap.packedFns .w64⟩
      wrappers := ⟨ll, adm.listLayoutOk, hlcMatch, wrap⟩
      ofLimbs := hm ((arrRaw_arrayProc hlen entry 127 (by omega) ll).trans rfl) rfl
      freeLeaf := hm (arrRaw_freeLeaf hlen entry ll) rfl }

/-- Every admitted cells compile satisfies `LibProgramOk` on `cellsPtrEqStageRaw` and `cellsPtrEqStage`. -/
theorem CellsAdmission.libProgramOk_ptrEq {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {ll : ListLayout} {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (rs : List (Fir.FunId × String)) (entry : Nat) :
    LibProgramOk F P pairs slow
      (cellsPtrEqStageRaw F P pairs borrows slow rs entry ll)
      (cellsPtrEqStage F P pairs borrows slow rs entry ll) := by
  have hlen : ((List.range P.base.size).map (cellsPtrEqSourceRaw F P pairs borrows slow)).length =
      (layoutOf P).sourceCount := by simp [layoutOf]
  have hm : LookupMono
      (rawPublicArrProgram (layoutOf P)
        ((List.range P.base.size).map (cellsPtrEqSourceRaw F P pairs borrows slow)) entry ll)
      (cellsPtrEqStageRaw F P pairs borrows slow rs entry ll) :=
    fun _ _ h internal => cellsRawProgram_of_public h internal
  have runtime : ArrayInline.ArrRuntimeFuncs (layoutOf P)
      (cellsPtrEqStageRaw F P pairs borrows slow rs entry ll) :=
    cellsSourceStage_arrRuntimeFuncs P pairs rs _ entry ll
  have wrap : ArrWrapperOk (cellsPtrEqStageRaw F P pairs borrows slow rs entry ll)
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
    { libStopped := cellsPtrEqStage_libStopped F P pairs borrows slow rs entry ll
      libFun := fun f hf hlib => by
        obtain ⟨fd, func, starts, hfd, hfunc, hlay, hung⟩ :=
          cellsPtrEqStageRaw_lib (rs := rs) (ll := ll) (borrows := borrows) adm.lowered.1 entry hf hlib
        rw [libTablesOf_funTables hlib] at hlay
        exact ⟨fd, func, starts, hfd, hfunc, hlay, hung⟩
      runtime
      reuse := cellsRawProgram_arrReuseRuntimeFuncs hlen entry ll
      leaf := ⟨((ArrayNative.staticFns (layoutOf P)).packed .w64).ops,
        cellsTablesOf_leafAlloc F P pairs slow, wrap.packedFns .w64⟩
      wrappers := ⟨ll, adm.listLayoutOk, hlcMatch, wrap⟩
      ofLimbs := hm ((arrRaw_arrayProc hlen entry 127 (by omega) ll).trans rfl) rfl
      freeLeaf := hm (arrRaw_freeLeaf hlen entry ll) rfl }

/-! ## Lifting library overflow stops to `FailsHeap lp` -/

/-- Any run of `lp'` reaching a `fail .natOverflow` terminator in a library function is a
`FailsHeap` run of `lp`. -/
theorem libOverflow_failsHeap {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {fn lbl pos c : Nat} {F : Lir.Func} {b : Lir.Block}
    (hF : lp'.funcs[fn]? = some F) (hlib : lib fn = true) (hb : F.blocks[lbl]? = some b)
    (hpos : pos = b.body.size) (hterm : b.term = .fail .natOverflow)
    {s : Lir.State} {mem : Memory} {ctx : Word} {ρ : Lir.Env} {rest : List Lir.Frame}
    (hstar : Sem.Star (Lir.semStep lp') s c (Lir.atState mem ctx fn lbl pos ρ rest)) :
    FailsHeap lp s :=
  FailsHeap.of_libStopped hLS hstar
    (Lir.semStep_fail.mpr (Lir.fail_at hF hb hpos hterm)) (by simp [topLib, hlib])

/-- Reaching a chunk block whose terminator is `fail .natOverflow` in a library function of `lp'`
yields `FailsHeap lp`. -/
theorem libOverflow_pblock_failsHeap {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {fn off l c : Nat} {F : Lir.Func} {starts : NatMap Nat}
    {C : List PBlock} {b : PBlock} (hF : lp'.funcs[fn]? = some F) (hlib : lib fn = true)
    (hH : Holds f F off starts C) (hb : C[l]? = some b) (ht : b.term = .fail .natOverflow)
    {s : Lir.State} {mem : Memory} {ctx : Word} {ρ : Lir.Env} {rest : List Lir.Frame}
    (hstar : Sem.Star (Lir.semStep lp') s c
      (Lir.atState mem ctx fn (off + l) b.body.length ρ rest)) :
    FailsHeap lp s := by
  obtain ⟨lb, hlb, -, hbody, hres⟩ := blockAt hH hb
  rw [ht] at hres
  simp only [resolveTerm, pure, Except.pure, Except.ok.injEq] at hres
  have hpos : b.body.length = lb.body.size := by rw [← Array.length_toList, hbody]
  exact libOverflow_failsHeap hLS hF hlib hlb hpos hres.symm hstar

/-- Executing a `CheckSt` guarded by `br c ca cb bad ok` inside a library function of `lp'`:
either `c` is false and execution reaches the continuation block in `lp'`, or `c` is true and the
run stops with `.heap` in `lp`. -/
theorem lib_check_br_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {st : St}
    {ss1 ss2 : List Lir.Stmt} {c : Lir.Cond} {ca cb : Lir.Arg} {f' : Nat}
    (hC : Ext C (CheckSt st .natOverflow ss1 ss2
      (.br c ca cb (loc st.next) (loc (st.next + 1))) f'))
    (hl : Labels st) (ho : Open st) (hnc1 : ∀ s ∈ ss1, s.isCall = false)
    (hnc2 : ∀ s ∈ ss2, s.isCall = false) {ρl ρl1 : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {wa wb : Word} (hx1 : Lir.execList ρl mem ctx ss1 = some (ρl1, mem))
    (hca : ca.eval ρl1 = some wa) (hcb : cb.eval ρl1 = some wb)
    (hok : c.holds .w64 wa wb = false → ∃ ρl', Lir.execList ρl1 mem ctx ss2 = some (ρl', mem)) :
    (∃ ρl' cost, c.holds .w64 wa wb = false ∧ Lir.execList ρl1 mem ctx ss2 = some (ρl', mem) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        cost (Lir.atState mem ctx fn (off + (st.next + 1)) ss2.length ρl' rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcbk, hcp, hcbody⟩⟩ := check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have h1 := Lir.stmts_at (p := lp') (ctx := ctx) (rest := rest) (pre := st.acc.reverse)
    (post := []) hF hlb (by simpa using hbody) hnc1 hx1
  simp only [List.length_reverse] at h1
  have hpos : st.acc.length + ss1.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  cases hz : c.holds .w64 wa wb with
  | false =>
    obtain ⟨ρl', hx2⟩ := hok hz
    have h2 := Lir.br_at (p := lp') (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1) (ρ' := ρl1)
      (e := ⟨off + (st.next + 1), []⟩) (vals := []) (va := wa) (vb := wb) hF hlb hpos hterm.symm
      hca hcb (by simp [hz]) rfl hcbk (by simp [hcp, Lir.bindParams])
    have h3 := Lir.stmts_at (p := lp') (ctx := ctx) (rest := rest) (pre := []) (post := post) hF
      hcbk (by simpa using hcbody) hnc2 hx2
    exact .inl ⟨ρl', _, rfl, hx2, h1.trans ((Lir.star_of_step h2).trans (by simpa using h3))⟩
  | true =>
    have h2 := Lir.br_at (p := lp') (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1) (ρ' := ρl1)
      (e := ⟨off + st.next, []⟩) (vals := []) (va := wa) (vb := wb) hF hlb hpos hterm.symm hca
      hcb (by simp [hz]) rfl hbad rfl
    exact .inr (libOverflow_failsHeap hLS hF hlib hbad rfl rfl (h1.trans (Lir.star_of_step h2)))

/-- Executing a `CheckSt` guarded by `brOvf o x ca cb ok bad` inside a library function of `lp'`. -/
theorem lib_check_ovf_star {f : Fir.FunId} {lp' lp : Lir.Program} {lib : Nat → Bool}
    (hLS : LibStopped lp' lp lib) {ctx : Word} {fn : Nat} {F : Lir.Func} {off : Nat}
    {starts : NatMap Nat} {C : List PBlock} (hF : lp'.funcs[fn]? = some F)
    (hlib : lib fn = true) (hH : Holds f F off starts C) {st : St}
    {ss1 ss2 : List Lir.Stmt} {o : Lir.Ovf} {p : VReg} {ca cb : Lir.Arg} {f' : Nat}
    (hC : Ext C (CheckSt st .natOverflow ss1 ss2
      (.brOvf o p ca cb (loc (st.next + 1)) (loc st.next)) f'))
    (hl : Labels st) (ho : Open st) (hnc1 : ∀ s ∈ ss1, s.isCall = false)
    (hnc2 : ∀ s ∈ ss2, s.isCall = false) {ρl ρl1 : Lir.Env} {mem : Memory} {rest : List Lir.Frame}
    {wa wb : Word} (hx1 : Lir.execList ρl mem ctx ss1 = some (ρl1, mem))
    (hca : ca.eval ρl1 = some wa) (hcb : cb.eval ρl1 = some wb)
    (hok : (o.eval wa wb).2 = false →
      ∃ ρl', Lir.execList (ρl1.insert p (o.eval wa wb).1) mem ctx ss2 = some (ρl', mem)) :
    (∃ ρl' cost, (o.eval wa wb).2 = false ∧
      Lir.execList (ρl1.insert p (o.eval wa wb).1) mem ctx ss2 = some (ρl', mem) ∧
      Sem.Star (Lir.semStep lp') (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest)
        cost (Lir.atState mem ctx fn (off + (st.next + 1)) ss2.length ρl' rest)) ∨
    FailsHeap lp (Lir.atState mem ctx fn (off + st.cur) st.acc.length ρl rest) := by
  obtain ⟨⟨lb, hlb, hbody, hterm⟩, hbad, ⟨cbk, post, hcbk, hcp, hcbody⟩⟩ := check_code hH hC hl ho
  simp only [resolveTerm, resolveEdge, resolveTgt, loc, bind, Except.bind, pure, Except.pure,
    Except.ok.injEq] at hterm
  have h1 := Lir.stmts_at (p := lp') (ctx := ctx) (rest := rest) (pre := st.acc.reverse)
    (post := []) hF hlb (by simpa using hbody) hnc1 hx1
  simp only [List.length_reverse] at h1
  have hpos : st.acc.length + ss1.length = lb.body.size := by
    rw [← Array.length_toList, hbody]; simp
  cases hz : (o.eval wa wb).2 with
  | false =>
    obtain ⟨ρl', hx2⟩ := hok hz
    have h2 := Lir.brOvf_at (p := lp') (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert p (o.eval wa wb).1) (e := ⟨off + (st.next + 1), []⟩) (vals := [])
      (va := wa) (vb := wb) hF hlb hpos hterm.symm hca hcb (by rw [ite_eq_right (by simp [hz])])
      rfl hcbk (by simp [hcp, Lir.bindParams])
    have h3 := Lir.stmts_at (p := lp') (ctx := ctx) (rest := rest) (pre := []) (post := post) hF
      hcbk (by simpa using hcbody) hnc2 hx2
    exact .inl ⟨ρl', _, rfl, hx2, h1.trans ((Lir.star_of_step h2).trans (by simpa using h3))⟩
  | true =>
    have h2 := Lir.brOvf_at (p := lp') (mem := mem) (ctx := ctx) (rest := rest) (ρ := ρl1)
      (ρ' := ρl1.insert p (o.eval wa wb).1) (e := ⟨off + st.next, []⟩) (vals := [])
      (va := wa) (vb := wb) hF hlb hpos hterm.symm hca hcb (by rw [ite_eq_left hz]) rfl hbad rfl
    exact .inr (libOverflow_failsHeap hLS hF hlib hbad rfl rfl (h1.trans (Lir.star_of_step h2)))

/-! ## Activation transport helpers -/

/-- The frame after a non-primitive binding in a library function. -/
theorem lib_bind_frame {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program} {addresses : AddressMap}
    {H : Own.Heap true} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {after : Lir.Frame} {uniqSets : ArrayUniq.ProgramUniqSets} {x : Nat} {r : Own.Rhs}
    {value : Own.RVal} {tail rest' pre : List Cfg.Instr} {block : Cfg.Block}
    (lookup : (consumed P pairs).fun? source.fn = some function)
    (hrest' : tail.mapM (fun instr => ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn
      instr uniqSets true true) = .ok rest')
    (hcur : CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp'
      { source with rest := rest', env := source.env.insert x value } after)
    (henv : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses bound
      { source with rest := rest', env := source.env.insert x value } after.env)
    (blockLookup : function.blocks[source.blk]? = some block)
    (hlast : tail = [] → pre ++ [Cfg.Instr.bind x r] = block.body)
    (hr : ∀ op as, r ≠ .fir (.prim op as))
    (bounded : Own.Plain.EnvBounded H.size source.env) (hvalBnd : Own.Plain.Bounded H.size value)
    (compatible : ArrFusedCtorOk (arrTablesOf P pairs)
      (Rt.Proof.Fused (libTablesOf F P pairs slow).base function) source.env)
    (hvalCtor : ArrValueCtorOk (arrTablesOf P pairs) value) :
    LibFrameState F P pairs slow lp' addresses H bound function
      { source with rest := tail, env := source.env.insert x value } after uniqSets := by
  have hnf : tail = [] → ∀ block', function.blocks[source.blk]? = some block' →
      fusable (libTablesOf F P pairs slow).base (useCounts function) block' = none := by
    intro hempty block' hblock'
    rw [blockLookup] at hblock'
    cases hblock'
    cases hf : fusable (libTablesOf F P pairs slow).base (useCounts function) block with
    | none => rfl
    | some q =>
      obtain ⟨init, c, a, a'⟩ := q
      exact absurd hf (notFusable_of_last (hlast hempty) hr init c a a')
  have hbound' : Own.Plain.EnvBounded H.size (source.env.insert x value) := by
    intro z v hz
    by_cases hzx : z = x
    · subst hzx; rw [Src.NatMap.get?_insert_self] at hz; cases hz; exact hvalBnd
    · rw [Src.NatMap.get?_insert_ne _ _ hzx] at hz; exact bounded z v hz
  refine
    { lookup := lookup
      cursor := ⟨rest', hrest', hcur⟩
      env := henv.withRest tail
      bounded := hbound'
      compatible := compatible.bind x hvalCtor
      fused := fun block' hblock' => ?_
      tested := fun block' hblock' => ?_ }
  · cases tail with
    | nil => exact FusedDoneCells.of_notFusable (hnf rfl block' hblock')
    | cons _ _ => exact FusedDoneCells.of_rest (by simp)
  · cases tail with
    | nil => exact TestedWord.of_notFusable (hnf rfl block' hblock')
    | cons _ _ => exact TestedWord.of_rest (by simp)

/-- Continuation after a binding in a library function, lifting the step's trace in `lp'` through
`LibStopped` to `CellsResultAt` on `lp`. -/
theorem lib_bind_continue {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs}
    {slow : Rt.NatCells.NatSlow} {pairs : List (Nat × Cfg.Fun)}
    {lp' lp : Lir.Program} {clock : Nat} {sourceJoins : List Fir.JEntry}
    {H : Own.Heap true} {addresses : AddressMap} {external : Nat → Nat}
    {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {uniqVars : Src.NatSet} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {ownedJoins : List Own.Plain.JEntry} {sourceFunction : Fir.Fun}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame} {memory : X86.Memory}
    {context base bump limit : Lir.Word} {regionBytes : Nat} {slots : List Slot}
    {lists : Nat → List Lir.Word} {callers : List Lir.Frame}
    {x : Nat} {r : Fir.Rhs} {k : Own.Plain.Code}
    (hLS : LibStopped lp' lp (cellsLib (cellsTablesOf F P pairs slow) P.base.size))
    (next : LibPhysicalCode F P pairs slow lp' lp clock sourceJoins k borrows bodies uniqs
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns)
    (sourceLookup : F.fun? source.fn = some sourceFunction)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.bind x r k)
      (funcFirst bodies source.fn sourceFunction) function source target borrows uniqs retUniq
      priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    {sourceTail : List Cfg.Instr}
    (resume : ∀ v, At F P { source with rest := sourceTail, env := source.env.insert x v }
      (ownedEnv.insert x v) ownedJoins k rslots)
    (bodyScope : Own.Plain.scopeOk (Own.Plain.signatures F) (live ++ [x])
      (Own.Plain.stackArities sourceJoins) (Own.Plain.eraseCode k) = true)
    {value : Fir.Val}
    (hnextCode : ∃ fs : Fir.Shape.FunShapes,
      FsRefines fs ((cellsL F P).cert.fn source.fn) ∧
      CellsCodeOk F (cellsL F P) fs (sourceEnv.insert x value) (Own.Plain.eraseCode k) ∧
      Fir.Shape.EnvOk (cellsL F P).cert Fir.Shape.arrEnc fs (sourceEnv.insert x value))
    {Γ' : Ctx} {owned' : List Own.RVal} {heap' : Own.Heap true}
    {addresses' : AddressMap} {mem' : X86.Memory} {bump' : Lir.Word}
    {slots' : List Slot} {lists' : Nat → List Lir.Word} {v' : Own.RVal} {after : Lir.Frame}
    {cost : Nat}
    (state : Own.Plain.OwnedState (Own.Plain.signatures F) heap' external (live ++ [x]) Γ'
      (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex Δ sourceJoins
      ownedJoins borrows uniqs retUniq F.ctors F.known priv rslots slotVals jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns)
    (typed : checkCode Δ Γ' k borrows uniqs retUniq F.ctors F.known jUniqs
      (!Own.Plain.mapHasEnsureUnique bodies) true
      (Own.Plain.ownSigs F bodies borrows uniqs true).duns retDun jDuns = .ok ())
    (uok : ArrayUniq.UOk Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (projNotIn : ProjNotIn Γ' (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors))
    (slotsNonArr : SlotsNonArr heap' Γ' rslots)
    (havailSub : ∀ z, z ≠ x → Γ'.avail z = true → Γ.avail z = true)
    (heapReady : UnifiedAllocatorReady H addresses memory (Own.Rc.holdRoots external
      (roots ++ slotVals)) context base bump limit slots lists)
    (heapOk : Own.Rc.HeapOk H)
    (heapState : CellsHeapState P pairs heap' addresses' mem' external (owned' ++ slotVals)
      context base bump' limit regionBytes slots' lists')
    (bounded' : Own.Plain.Bounded heap'.size v')
    (compatible' : ¬ Rt.Proof.Fused (libTablesOf F P pairs slow).base function x →
      ArrValueCtorOk (arrTablesOf P pairs) v')
    (hvalOkX : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      (((cellsL F P).cert.fn source.fn).var x) value)
    (hrepOkX : RawW.ValRepOk (cellsL F P).cert (arrRepModel heap' addresses' mem')
      (((cellsL F P).cert.fn source.fn).var x) v')
    (reach : Own.Plain.ReachablePreserved H heap' external)
    (hpriv : Own.Plain.PrivPreserved H heap' priv)
    (history : HeapHistory H.size addresses heap'.size addresses')
    (liveBack : LiveBack H heap')
    (kinds : ArrKindsPreserved H heap' addresses addresses' memory mem')
    (trace : Sem.Star (Lir.semStep lp')
      { mem := memory, ctx := context, stack := target :: callers }
      cost { mem := mem', ctx := context, stack := after :: callers })
    (running : after.dsts = [])
    (cursor' : LibConsumedCursor F P pairs slow lp'
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true))
    (env' : CellsEnvRel (libTablesOf F P pairs slow) (cellsW F P) function addresses'
      (funcFirst bodies source.fn sourceFunction)
      { source with rest := sourceTail, env := source.env.insert x v' } after.env)
    (fused' : ∀ block, function.blocks[source.blk]? = some block →
      FusedDoneCells (libTablesOf F P pairs slow) function block heap'
        { source with rest := sourceTail, env := source.env.insert x v' })
    (tested' : ∀ block, function.blocks[source.blk]? = some block →
      TestedWord (libTablesOf F P pairs slow) function block addresses'
        { source with rest := sourceTail, env := source.env.insert x v' } after.env) :
    CellsResultAt P pairs lp H addresses memory external context base limit regionBytes clock
      { mem := memory, ctx := context, stack := target :: callers } callers
      (Fir.eval F clock (sourceEnv.insert x value) sourceJoins (Own.Plain.eraseCode k))
      F.ctors retUniq priv ((cellsL F P).retWidth source.fn) ((cellsW F P).ret source.fn)
      ((cellsL F P).cert, ((cellsL F P).cert.fn source.fn).ret)
      (!Own.Plain.mapHasEnsureUnique bodies) retDun := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, sub, _⟩ := before.layout
  have hbnd : Own.Plain.EnvBounded H.size ownedEnv := fun z v hz =>
    before.frame.bounded z v (sub z v hz)
  have hprimK : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode k) := by
    cases before.primOk with | bind _ hk => exact hk
  have frame' : LibFrameState F P pairs slow lp' addresses' heap'
      (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after
      (arrUniqSetsOf F bodies borrows uniqs true) :=
    { lookup := before.frame.lookup
      cursor := cursor'
      env := env'
      bounded := (before.frame.bounded.mono history.growth).insert x bounded'
      compatible := arrFusedCtorOk_bind_live before.frame.compatible x compatible'
      fused := fused'
      tested := tested' }
  have shape' := CellsShapeState.bind_update (Γ' := Γ') before.shape heapReady heapOk kinds
    liveBack hbnd hnextCode hvalOkX hrepOkX havailSub
    (fun z v hne hz hv => by
      obtain ⟨v₀, w₀, hv₀, _, hden₀⟩ := state.den z hz
      simp only [Src.NatMap.get?_insert, hne, ↓reduceIte] at hv₀
      have : v₀ = v := Option.some.inj (hv₀.symm.trans hv)
      subst this
      exact ⟨w₀, hden₀⟩)
  have activation : LibActivation F P pairs slow lp' heap' addresses' mem' external
      (live ++ [x]) Γ' Δ (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex
      sourceJoins ownedJoins k (funcFirst bodies source.fn sourceFunction) function
      { source with rest := sourceTail, env := source.env.insert x v' } after borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true)
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors)
      (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
      retDun jDuns :=
    { owned := state
      typed := typed
      layout := resume v'
      frame := frame'
      shape := shape'
      scope := bodyScope
      running := running
      noToList := fun hno => (code_hasToList_bind (before.noToList hno)).2
      joinsNoToList := before.joinsNoToList
      uok := uok
      uniqSetsOk := before.uniqSetsOk.2
      joinsUniqOk := before.joinsUniqOk
      uniqDecsOk := before.uniqDecsOk.bind
      joinsDecsOk := before.joinsDecsOk
      projNotIn := projNotIn
      slotsNonArr := slotsNonArr
      inLib := before.inLib
      primOk := hprimK
      joinsPrimOk := before.joinsPrimOk }
  exact CellsResultAt.prefix (Star.libStopped hLS trace) reach hpriv history liveBack kinds
    (Nat.le_add_right _ _)
    (next heap' addresses' external retUniq priv rslots slotVals jUniqs retDun jDuns
      (ArrayUniq.stepUniqBind uniqVars x r uniqs F.ctors) (live ++ [x]) Γ' Δ
      (sourceEnv.insert x value) (ownedEnv.insert x v') owned' lex ownedJoins
      sourceFunction function { source with rest := sourceTail, env := source.env.insert x v' }
      after mem' context base bump' limit regionBytes slots' lists' callers sourceLookup
      activation heapState)

/-! ## Join declaration -/

/-- A library activation at a join declaration is a library activation of its continuation with
the join point pushed. -/
theorem LibActivation.declare {F : Fir.Program} {P : Program} {pairs : List (Nat × Cfg.Fun)}
    {slow : Rt.NatCells.NatSlow} {lp' : Lir.Program} {H : Own.Heap true}
    {addresses : AddressMap} {memory : X86.Memory} {external : Nat → Nat}
    {live : List Fir.Var} {Γ : Ctx} {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env}
    {roots : List Own.RVal} {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry}
    {ownedJoins : List Own.Plain.JEntry} {j : Fir.JoinId} {params captured : List Fir.Var}
    {rec : Bool} {body cont : Own.Plain.Code} {bound : Nat}
    {function : Cfg.Fun} {source : Cfg.Frame} {target : Lir.Frame}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {retUniq : Bool}
    {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal} {slotVals : List Own.RVal}
    {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.jp j params captured rec body cont) bound
      function source target borrows uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars
      strictCtor0 duns retDun jDuns) :
    LibActivation F P pairs slow lp' H addresses memory external live Γ (Δ.insert j captured)
      sourceEnv ownedEnv roots ((j, live) :: lex)
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont bound function source target borrows uniqs retUniq priv rslots slotVals
      jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns := by
  obtain ⟨hnd, hneed, htyped, hcont⟩ := Own.Plain.checkCode_jp_with before.typed
  have scopeFacts := before.scope
  simp only [Own.Plain.eraseCode, Own.Plain.scopeOk, Bool.and_eq_true, decide_eq_true_eq,
    and_assoc] at scopeFacts
  obtain ⟨hnone, fresh, bodyScope, contScope⟩ := scopeFacts
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk : Fir.Shape.CodeOk F (cellsL F P).cert fs
      (Own.Plain.eraseCode (.jp j params captured rec body cont)) := by
    rcases hco0 with hco | ⟨b, _, alts, d, _, heq, _⟩
    · exact hco
    · simp [Own.Plain.eraseCode] at heq
  simp only [Own.Plain.eraseCode] at hcodeOk
  cases hcodeOk with | jp hpsOk hbodyOk hcontOk =>
  have hflows := before.shape.codeFlows
  simp only [Own.Plain.eraseCode, Fir.ShapeInfer.codeFlowsData, Bool.and_eq_true] at hflows
  have harrC := before.shape.arrCode
  simp only [Own.Plain.eraseCode, Raw.arrCodeConsistent, Bool.and_eq_true] at harrC
  have hnswB : ∀ x,
      (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode body) .leaf).contains x = true →
      (cellsL F P).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_mono F.known (Own.Plain.eraseCode cont) _ x hx)
  have hnswC : ∀ x,
      (Raw.nonNatSwitchVars F.known (Own.Plain.eraseCode cont) .leaf).contains x = true →
      (cellsL F P).varWidth source.fn x = none := fun x hx =>
    before.shape.noSwitchRaw x (nonNatSwitchVars_of_leaf F.known (Own.Plain.eraseCode cont) _ x hx)
  have hprimBP : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode body) ∧
      NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode cont) := by
    cases before.primOk with | jp hb hk => exact ⟨hb, hk⟩
  have hshape' : CellsShapeState F (cellsL F P) H addresses memory source.fn Γ sourceEnv ownedEnv
      ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
         isRec := rec } :: sourceJoins)
      ({ id := j, charged := false, env := ownedEnv, params, body, isRec := rec } :: ownedJoins)
      cont :=
    { codeOk := ⟨fs, href, .inl hcontOk, henvFs⟩
      codeFlows := hflows.2
      arrCode := harrC.2
      noSwitchRaw := hnswC
      envOk := before.shape.envOk
      envRepOk := before.shape.envRepOk
      immEnvRepOk := before.shape.immEnvRepOk
      joinsOk := fun je hje => by
        rcases List.mem_cons.mp hje with rfl | hmem
        · exact ⟨fs, href, hpsOk, hbodyOk, hflows.1, harrC.1, hnswB, henvFs⟩
        · exact before.shape.joinsOk je hmem
      joinsImmRepOk := fun je hje x v hx himm => by
        rcases List.mem_cons.mp hje with rfl | hmem
        · exact before.shape.immEnvRepOk x v hx himm
        · exact before.shape.joinsImmRepOk je hmem x v hx himm }
  refine ⟨before.owned.declare hnd hneed htyped hnone fresh bodyScope, hcont, before.layout.join,
    before.frame, hshape', ?_, before.running,
    fun hno => (code_hasToList_jp (before.noToList hno)).2, ?_,
    before.uok, before.uniqSetsOk.2, ?_, before.uniqDecsOk.jpCont, ?_, before.projNotIn,
    before.slotsNonArr, before.inLib, hprimBP.2, ?_⟩
  · simpa only [Own.Plain.stackArities, List.map_cons] using contScope
  · intro hno je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact (code_hasToList_jp (before.noToList hno)).1
    · exact before.joinsNoToList hno je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqSetsOk.1
    · exact before.joinsUniqOk je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact before.uniqDecsOk.jpBody
    · exact before.joinsDecsOk je hmem
  · intro je hje
    rcases List.mem_cons.mp hje with rfl | hmem
    · exact hprimBP.1
    · exact before.joinsPrimOk je hmem

/-- `.jp j params captured rec body cont` in a library function. -/
theorem lib_declare_result {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
    {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {slow : Rt.NatCells.NatSlow}
    {pairs : List (Nat × Cfg.Fun)} {lp' lp : Lir.Program} {clock : Nat}
    {duns : Own.Plain.DunSigs} {sourceJoins : List Fir.JEntry}
    {j : Fir.JoinId} {params captured : List Fir.Var} {rec : Bool} {body cont : Own.Plain.Code}
    (next : ∀ sourceEnv : Fir.Env,
      LibPhysicalCode F P pairs slow lp' lp clock
        ({ id := j, charged := false, env := sourceEnv, params, body := Own.Plain.eraseCode body,
           isRec := rec } :: sourceJoins) cont borrows bodies uniqs duns) :
    LibPhysicalCode F P pairs slow lp' lp clock sourceJoins (.jp j params captured rec body cont)
      borrows bodies uniqs duns := by
  intro H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns uniqVars live Γ Δ
    sourceEnv ownedEnv roots lex ownedJoins sourceFunction function source target memory context
    base bump limit regionBytes slots lists callers sourceLookup before heap
  show CellsResultAt _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Fir.eval F clock sourceEnv sourceJoins
      (.jp j params rec (Own.Plain.eraseCode body) (Own.Plain.eraseCode cont))) _ _ _ _ _ _ _ _
  rw [Fir.eval_jp]
  exact next sourceEnv H addresses external retUniq priv rslots slotVals jUniqs retDun jDuns
    uniqVars live Γ (Δ.insert j captured) sourceEnv ownedEnv roots ((j, live) :: lex) _
    sourceFunction function source target memory context base bump limit regionBytes slots lists
    callers sourceLookup before.declare heap

/-! ## Consumed block and terminator site -/

theorem LibActivation.consumedBlock {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {fd : Cfg.Fun} {block : Cfg.Block} (lookup : P.base.fun? source.fn = some fd)
    (blockLookup : fd.blocks[source.blk]? = some block) :
    ∃ body, block.body.mapM (fun instr =>
        ArrayNative.consume P (layoutOf P) (cellsL F P) source.fn instr
          (arrUniqSetsOf F bodies borrows uniqs true) true true) = .ok body ∧
      function.blocks[source.blk]? = some { block with body } := by
  obtain ⟨original, originalLookup, receipt⟩ :=
    consumeAll_fun admission.consuming before.frame.lookup
  have originalEqual : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst original
  exact consumeFunction_blockAt receipt blockLookup

theorem LibActivation.term_site {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {code : Own.Plain.Code} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqVars : Src.NatSet}
    {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool} {jDuns : Own.Plain.JDun}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins code bound function source target borrows uniqs
      retUniq priv rslots slotVals jUniqs (arrUniqSetsOf F bodies borrows uniqs true) uniqVars
      strictCtor0 duns retDun jDuns)
    {term : Cfg.Term}
    (hterm : ∀ (fd : Cfg.Fun) (scope : Cfg.Lower.JScope) (params : List (Fir.Var × Own.PSig))
      (acc : List Cfg.Instr) (next first slotBase : Nat),
      Cfg.Proof.Impl fd.block? source.fn scope source.blk params acc next
        (skeleton P.base.size first code F.ctors slotBase) →
      source.rest = Cfg.Proof.spine (skeleton P.base.size first code F.ctors slotBase) →
      source.rest = [] ∧ fd.blocks[source.blk]? = some { params, body := acc.reverse, term }) :
    ∃ b, function.blocks[source.blk]? = some b ∧ b.term = term ∧ source.rest = [] ∧
      CellsCursor (libTablesOf F P pairs slow) (consumed P pairs) lp' source target ∧
      source.fn < P.base.size ∧ EnvSub ownedEnv source.env := by
  obtain ⟨fd, scopeNames, params, acc, next, first, lower, slotBase, lookup, range, layout, cursor,
    sub, -⟩ := before.layout
  obtain ⟨finished, blockLookup⟩ := hterm fd scopeNames params acc next first slotBase layout cursor
  obtain ⟨body, -, consumedBlock⟩ := before.consumedBlock admission lookup blockLookup
  have programSize : P.base.size = F.size :=
    generate_size (checkScopedProgramN_generate admission.scopedProgram)
  obtain ⟨rest, consumeRest, position⟩ := before.frame.cursor
  rw [finished] at consumeRest
  simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at consumeRest
  subst rest
  have hsrc : { source with rest := [] } = source := by cases source; simp_all
  rw [hsrc] at position
  exact ⟨_, consumedBlock, rfl, finished, position, by simpa only [programSize] using range, sub⟩

theorem LibActivation.ret_value {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' : Lir.Program} {H : Own.Heap true} {addresses : AddressMap}
    {memory : X86.Memory} {external : Nat → Nat} {live : List Fir.Var} {Γ : Ctx}
    {Δ : JCtx} {sourceEnv : Fir.Env} {ownedEnv : Own.Env} {roots : List Own.RVal}
    {lex : Own.Plain.Joins} {sourceJoins : List Fir.JEntry} {ownedJoins : List Own.Plain.JEntry}
    {arg : Fir.Arg} {bound : Nat} {function : Cfg.Fun} {source : Cfg.Frame}
    {target : Lir.Frame} {retUniq : Bool} {priv : Nat → Prop} {rslots : Src.NatMap Own.RVal}
    {slotVals : List Own.RVal} {jUniqs : Own.Plain.JUniq} {uniqSets : ArrayUniq.ProgramUniqSets}
    {uniqVars : Src.NatSet} {strictCtor0 : Bool} {duns : Own.Plain.DunSigs} {retDun : Bool}
    {jDuns : Own.Plain.JDun} {context base bump limit : Lir.Word} {regionBytes : Nat}
    {slots : List Slot} {lists : Nat → List Lir.Word}
    (admission : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (before : LibActivation F P pairs slow lp' H addresses memory external live Γ Δ sourceEnv
      ownedEnv roots lex sourceJoins ownedJoins (.ret arg) bound function source target borrows
      uniqs retUniq priv rslots slotVals jUniqs uniqSets uniqVars strictCtor0 duns retDun jDuns)
    (heap : CellsHeapState P pairs H addresses memory external (roots ++ slotVals)
      context base bump limit regionBytes slots lists) :
    ∃ value logical, Own.evalArg ownedEnv arg = some value ∧
      Fir.Arg.eval sourceEnv arg = some logical ∧
      Own.Proof.Den H value logical ∧ Balance H external [value] ∧
      CellsHeapState P pairs H addresses memory external [value]
        context base bump limit regionBytes slots lists ∧
      (∀ k, priv k → value ≠ .loc k) ∧
      (retUniq = true → Own.Plain.UniqVal F.ctors H external [value] value strictCtor0) ∧
      (retDun = true → Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0) ∧
      Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
        ((cellsL F P).cert.fn source.fn).ret logical ∧
      RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses memory)
        ((cellsL F P).cert.fn source.fn).ret value := by
  obtain ⟨hretU, Γ', ht, hcl⟩ := Own.Plain.checkCode_ret before.typed
  have hretD := Own.Plain.checkCode_ret_dun before.typed
  obtain ⟨value, logical, owned₁, ownValue, sourceValue, den, inv₁, refs, hwk⟩ :=
    Own.Plain.takeArg_sem before.owned.takeInv ht
  obtain ⟨toks₁, htok₁, hr₁⟩ := inv₁.roots
  have hnil := Own.Plain.closed_nil htok₁ hcl
  subst hnil
  have ho := Own.Plain.EnvRoots.nil_inv hr₁
  subst ho
  obtain ⟨skeys, hsk, hsr⟩ := before.owned.slotRoots
  have hsnil := (hsk.same hwk.rset).closed_nil (Own.Plain.closed_rset hcl)
  subst hsnil
  have hsv := Own.Plain.EnvRoots.nil_inv hsr
  subst hsv
  have balance : Balance H external [value] := refs.balance (by simpa using before.owned.counts)
  have havArg : ∀ y, arg = .var y → Γ.avail y = true := by
    intro y hy; subst hy
    rcases Own.Plain.Ctx.take_ok ht with ⟨hi, _⟩ | ⟨_, n, hn, _⟩
    · simp [Own.Plain.Ctx.avail_eq, hi]
    · simp [Own.Plain.Ctx.avail_eq, Own.Plain.Ctx.tokens_eq, hn]
  have retNoPriv : ∀ k, priv k → value ≠ .loc k := by
    intro k hk hEq; subst hEq
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue
    | var y => exact before.owned.privNoVar k hk y (havArg y rfl) ownValue
  have uniqRet : retUniq = true →
      Own.Plain.UniqVal F.ctors H external [value] value strictCtor0 := by
    intro hru
    cases arg with
    | lit _ | erased => simp [Own.evalArg] at ownValue; subst ownValue; trivial
    | var y =>
      obtain ⟨_, u', hu', hvu⟩ := before.owned.uniqOk y (hretU hru y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hvu.sameRefs (fun k => by simpa using refs k)
  have dunRet : retDun = true →
      Own.Plain.DeepUniqVal F.ctors H external [value] value strictCtor0 := by
    intro hrd
    cases arg with
    | lit _ | erased =>
      simp only [Own.evalArg, Option.some.injEq] at ownValue; subst ownValue
      exact ⟨trivial, fun _ hr =>
        False.elim (Own.Plain.ReachFromVal.imm_false (fun _ h => by cases h) hr)⟩
    | var y =>
      obtain ⟨u', hu', hdu⟩ := before.owned.dunOk y (hretD hrd y rfl)
      have : u' = value := Option.some.inj (hu'.symm.trans ownValue); subst this
      exact hdu.1.sameRefs (fun k => by simpa using refs k)
  have heap' : CellsHeapState P pairs H addresses memory external [value]
      context base bump limit regionBytes slots lists :=
    ⟨⟨by rw [← holdRoots_sameRefs refs]; simpa using heap.arr.ready, heap.arr.ordered,
      heap.arr.compatible, heap.arr.extent⟩, heap.packed⟩
  have hparts := arrLayoutOk_parts admission.arrLayoutOk
  have hcert : (cellsL F P).cert = (cellsArrL F).cert := cellsL_cert F P
  obtain ⟨fs, href, hco0, henvFs⟩ := before.shape.codeOk
  have hcodeOk := cellsCodeOk_of_nonCase hco0 (fun _ _ _ h => by simp [Own.Plain.eraseCode] at h)
  cases hcodeOk with | ret hargOk =>
  have hretValOk : Fir.Shape.ValOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn source.fn).ret logical := by
    rw [← href.retEq]
    exact Fir.Proof.Shape.argSound henvFs hargOk sourceValue
  have hbox : Fir.ShapeInfer.allBoxedTableOk (cellsL F P).cert
      (Fir.ShapeInfer.allBoxedTable (cellsL F P).cert) = true :=
    (congrArg (fun c : Fir.Shape.ShapeCert =>
      Fir.ShapeInfer.allBoxedTableOk c (Fir.ShapeInfer.allBoxedTable c) = true) hcert).mpr
      hparts.allBoxedOk
  exact ⟨value, logical, ownValue, sourceValue, den, balance, heap', retNoPriv, uniqRet, dunRet,
    hretValOk, href.flowOkRep_sound_rep hbox
      (by rw [← href.retEq]; exact ShapeLeRep.of_le (argOk_le hargOk))
      before.shape.codeFlows (cellsShape_arg_valRepOk before.shape ownValue havArg)⟩

/-! ## Entry of a library function -/

/-- Entering a library function `f` in `lp'` produces a `LibActivation` of its body over its
parameters bound. -/
theorem lib_entry_activation {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code}
    {P : Program} {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
    {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
    {functions : List Lir.Func} {lp' lp : Lir.Program}
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions)
    (progOk : LibProgramOk F P pairs slow lp' lp)
    {f : Nat} {source : Fir.Fun} {H : Own.Heap true} {external : Nat → Nat}
    {addresses : AddressMap} {mem : X86.Memory} {priv : Nat → Prop}
    {values : List Own.RVal} {logical : List Fir.Val} {words : List Lir.Word}
    (sourceLookup : F.fun? f = some source)
    (hlib : (NatCells.libSet F slow).contains f = true)
    (den : Sem.Forall2 (Own.Proof.Den H) values logical)
    (balance : Balance H external (Own.Plain.selectOwnedVals (borrows.getD f []) values))
    (hbrw : ∀ v, v ∈ Own.Plain.selectBorrowedVals (borrows.getD f []) values →
      Own.Plain.ReachableFrom H external v)
    (huniq : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (uniqs.getD f ([], false)).1 values →
      Own.Plain.UniqVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hdun : ∀ v, v ∈ Own.Plain.selectUniqueVals (borrows.getD f [])
        (Own.Plain.zipAnd (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1) values →
      Own.Plain.DunVal F.ctors H external
        (Own.Plain.selectOwnedVals (borrows.getD f []) values) v
        (!Own.Plain.mapHasEnsureUnique bodies))
    (hprivC : Own.Plain.IsoClosed H priv)
    (hprivArgs : ∀ l, priv l → ∀ v, v ∈ values → v ≠ .loc l)
    (hslots : CellSlots addresses ((libTablesOf F P pairs slow).paramWidths f 0) values words)
    (hword : ∀ x v, (x, v) ∈ (source.params.map Prod.fst).zip values →
      (cellsW F P).mem f x = true → NatCells.WordLits.IsWord v)
    (compatible : ∀ v, v ∈ values → ArrValueCtorOk (arrTablesOf P pairs) v)
    (hvalsOk : Fir.Shape.ValsOk (cellsL F P).cert Fir.Shape.arrEnc
      ((cellsL F P).cert.fn f).params logical)
    (hrepsOk : Sem.Forall2 (RawW.ValRepOk (cellsL F P).cert (arrRepModel H addresses mem))
      ((cellsL F P).cert.fn f).params values)
    (arity : values.length = source.params.length)
    (sourceCallers : List (Cfg.Frame × Fir.Var)) (context : Lir.Word) (callers : List Lir.Frame) :
    ∃ (fd : Cfg.Fun) (block : Cfg.Block) (consumedFd : Cfg.Fun) (callee : Lir.Frame)
        (targetEnv : Lir.Env) (offset : Nat) (body : Own.Plain.Code),
      P.base.fun? f = some fd ∧ fd.blocks[0]? = some block ∧
      Own.Plain.eraseCode body = source.body ∧
      Lir.enter lp' f words = some callee ∧
      Sem.Star (Lir.semStep lp')
        { mem, ctx := context, stack := callee :: callers } 0
        (Lir.atState mem context f offset 0 targetEnv callers) ∧
      Cfg.Rc.step P (.call f values sourceCallers H) =
        .next (.run {
          fn := f
          blk := 0
          rest := block.body
          env := Own.bindAll .leaf (source.params.map Prod.fst) values } sourceCallers H) true ∧
      LibActivation F P pairs slow lp' H addresses mem external
        (source.params.map Prod.fst)
        (Ctx.entryWith (source.params.map Prod.fst) (borrows.getD f [])
          (uniqs.getD f ([], false)).1
          ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1)
        .leaf (Fir.bindAll .leaf (source.params.map Prod.fst) logical)
        (Own.bindAll .leaf (source.params.map Prod.fst) values)
        (Own.Plain.selectOwnedVals (borrows.getD f []) values) [] [] [] body
        (funcFirst bodies f source) consumedFd
        { fn := f, blk := 0, rest := block.body,
          env := Own.bindAll .leaf (source.params.map Prod.fst) values }
        { fn := f, label := offset, pos := 0, env := targetEnv } borrows uniqs
        (uniqs.getD f ([], false)).2 priv .leaf []
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
        (arrUniqSetsOf F bodies borrows uniqs true)
        (ArrayUniq.funEntryUniq (source.params.map Prod.fst) (borrows.getD f [])
          (uniqs.getD f ([], false)).1)
        (!Own.Plain.mapHasEnsureUnique bodies) (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf) := by
  have facts := adm.funFacts
  obtain ⟨body, range, bodyLookup, erased, fresh, scope⟩ :=
    checked_body_shape adm.scopedProgram sourceLookup
  obtain ⟨_, _, checkedBodies, _⟩ := checkScopedProgramN_ownedParts adm.scopedProgram
  obtain ⟨body', bodyLookup', _, typed⟩ := checkedBodies f source range sourceLookup
  have sameBody : body' = body := Option.some.inj (bodyLookup'.symm.trans bodyLookup)
  subst sameBody
  have rangeP : f < P.base.size := by
    rw [generate_size (checkScopedProgramN_generate adm.scopedProgram)]; exact range
  obtain ⟨fd, block, lookup, blockLookup, params, length, _, bounds⟩ :=
    checked_entry_blockN adm.scopedProgram range sourceLookup bodyLookup
  obtain ⟨consumedFd, function, starts, consumedLookup, targetLookup, layout, hung⟩ :=
    progOk.libFun f rangeP (library_true_of_lib hlib)
  obtain ⟨original, originalLookup, receipt⟩ := consumeAll_fun adm.consuming consumedLookup
  have sameOriginal : original = fd := Option.some.inj (originalLookup.symm.trans lookup)
  subst sameOriginal
  obtain ⟨entryBody, entryRun, entryBlock⟩ := consumeFunction_blockAt receipt blockLookup
  have wordArity : words.length = ({ block with body := entryBody } : Cfg.Block).params.length :=
    hslots.length_eq.symm.trans (arity.trans length.symm)
  let ps := source.params.map Prod.fst
  let env := Own.bindAll .leaf ps values
  obtain ⟨callee, prior, targetEnv, offset, entered, binding, trace, cursor⟩ :=
    CellsCursor.enter consumedLookup targetLookup layout entryBlock env words wordArity mem context
      callers (fun pa pb _ hne0 hbr0 _ => False.elim (hung.1 pa pb hne0 hbr0))
      (fun hlg _ _ => False.elim (hung.2 consumedFd _ entryBlock hlg))
  have psEq : ({ block with body := entryBody } : Cfg.Block).params.map Prod.fst = ps := params
  rw [psEq] at binding
  have hvw : (libTablesOf F P pairs slow).varWidth f = (cellsL F P).varWidth f :=
    funext (cellsTablesOf_varWidth F P pairs slow f)
  have hpw : (libTablesOf F P pairs slow).paramWidths f 0 =
      ps.map ((libTablesOf F P pairs slow).varWidth f) := by
    rw [hvw]; exact facts.paramWidths f source sourceLookup
  have hslot := paramWord_of_cellSlots (fd := consumedFd) hslots hpw
  have hlenPV : ps.length = values.length := by simp [ps, arity]
  have hb : ∀ x ∈ ps, x < funcFirst bodies f source :=
    fun x hx => functionBounds_params bounds blockLookup x (by rw [params]; exact hx)
  let empty : Cfg.Frame := { fn := f, blk := 0, rest := block.body, env := .leaf }
  obtain ⟨after, hbind, rel⟩ :=
    (CellsEnvRel.empty (R := libTablesOf F P pairs slow) (W := cellsW F P) (fd := consumedFd)
      (addresses := addresses) (bound := funcFirst bodies f source) (fr := empty) rfl
      prior).bindParams hslot hlenPV hslots.length_eq hb
  have sameEnv : after = targetEnv := Option.some.inj (hbind.symm.trans binding)
  subst sameEnv
  have hdefs : (consumedFd.blocks.flatMap Cfg.Check.blockDefs).Nodup :=
    WordDefs.defsNodup_sound
      (WordDefs.programDefsNodup_fun (lowerFunctions_defsNodup adm.lowering) rangeP
        consumedLookup)
  let sourceFrame : Cfg.Frame := { fn := f, blk := 0, rest := block.body, env := env }
  have envRel := rel sourceFrame rfl rfl
    (ImmEnv.bindAll (fun _ _ _ h => by simp [Src.NatMap.get?] at h)
      (fun x hx => immVarsOf_param hdefs entryBlock (by rw [psEq]; exact hx)))
    (FrameWL.bindAll (fr := empty)
      (fun _ _ _ h => by simp [empty, Src.NatMap.get?] at h)
      (fun i x v hx hv hm => hword x v
        (List.mem_of_getElem? (List.getElem?_zip_eq_some.mpr ⟨hx, hv⟩)) hm) rfl rfl)
  obtain ⟨sourceStep, atEntry⟩ := checked_entry_atN adm.scopedProgram range sourceLookup
    bodyLookup lookup blockLookup values arity sourceCallers H
  have hshape := cellsShape_entry (P := P) (bs := borrows.getD f [])
    (us := (uniqs.getD f ([], false)).1)
    (ds := ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1)
    (arrLayoutOk_parts adm.arrLayoutOk) (fun x w h => cellsL_varWidth_sub adm.varsInvNested h)
    sourceLookup erased hvalsOk hrepsOk
  have emptyEntry : block.body = [] → entryBody = [] := fun hnil => by
    rw [hnil] at entryRun
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at entryRun
    exact entryRun.symm
  have hprimOk : NatCells.AllBinds NatCells.PrimOk (Own.Plain.eraseCode body') := by
    rw [erased]
    exact adm.libraryOk.1.prim f source hlib sourceLookup
  refine ⟨original, block, consumedFd, callee, after, offset, body', lookup, blockLookup, erased,
    entered, trace, sourceStep, ?_⟩
  exact
    { owned := Own.Plain.ownedState_entryDun_exact (Own.Plain.signatures F) H external _
        (borrows.getD f []) (uniqs.getD f ([], false)).1
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).1 values logical
        den (by simpa using arity) fresh balance hbrw borrows uniqs (uniqs.getD f ([], false)).2
        F.ctors F.known priv (!Own.Plain.mapHasEnsureUnique bodies) huniq hdun hprivC hprivArgs
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jUniqs.getD f .leaf)
        (Own.Plain.ownSigs F bodies borrows uniqs true).duns
        ((Own.Plain.ownSigs F bodies borrows uniqs true).duns.getD f ([], false)).2
        ((Own.Plain.ownSigs F bodies borrows uniqs true).jDuns.getD f .leaf)
      typed := typed
      layout := atEntry
      frame :=
        { lookup := consumedLookup
          cursor := ⟨entryBody, entryRun, cursor⟩
          env := envRel
          bounded := (Own.Plain.envBounded_empty H.size).bindAll _ (Own.Plain.dens_bounded den)
          compatible := (ArrFusedCtorOk.empty (arrTablesOf P pairs) _).bindAll _ _ compatible
          fused := fun b hb init c a a' hf hr => by
            rw [entryBlock] at hb; cases hb
            exact absurd (emptyEntry hr) (fusable_body_ne_nil hf)
          tested := fun b hb init c a a' hf _ _ hr => by
            rw [entryBlock] at hb; cases hb
            exact absurd (emptyEntry hr) (fusable_body_ne_nil hf) }
      shape := hshape
      scope := scope
      running := rfl
      noToList := fun hno => by rw [erased]; exact program_hasToList_fun hno range sourceLookup
      joinsNoToList := fun _ _ h => nomatch h
      uok := fun _ hx => Or.inr hx
      uniqSetsOk := ArrayUniq.collectProgram_sound F bodies borrows uniqs
        (Own.Plain.ownSigs F bodies borrows uniqs true) range sourceLookup bodyLookup
      joinsUniqOk := fun _ h => nomatch h
      uniqDecsOk := ⟨_, DropUniq.collectAll_sound F bodies borrows uniqs
        (Own.Plain.ownSigs F bodies borrows uniqs true) range sourceLookup bodyLookup⟩
      joinsDecsOk := fun _ h => nomatch h
      projNotIn := ProjNotIn.entryWith _ _ _ _ _
      slotsNonArr := SlotsNonArr.empty
      inLib := hlib
      primOk := hprimOk
      joinsPrimOk := fun _ h => nomatch h }

end IxCC.Cfg.Rc.Proof.Array.Cells
