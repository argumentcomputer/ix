import IxCC.Cfg.Rc.Proof.Array.CellsHeapRel
import IxCC.Cfg.Rc.Proof.Array.CellsLibrary
import IxCC.Cfg.Rc.Proof.Array.CellsEntry
import IxCC.Cfg.Rc.Proof.Array.Inline
import IxCC.Cfg.Rc.Proof.NatCells.LibraryGate
import IxCC.Cfg.Rc.Proof.Physical.PublicInit
import IxCC.Rt.Rc.Proof.Readback.Initial

/-! # What a cells compile checks, and its initial heap (`CellsAdmission`)

`ArrayInline.lowerNative … (natCells := true) slow` lowers the consumed program with
`NatCells.lowerFunctions` under the tables `cellsTablesOf F P pairs slow`
(`NatCells.lowerTables` over the layout `cellsL F P`), and appends the root wrappers of
`NatCells.wrapRoots` after the runtime procedures.

* `CellsAdmission`: exactly the checks that compile runs, at the layout it uses
  (`cellsArrL`, `cellsW`, `cellsL`), with the consumed program `pairs`, the lowered source
  functions `functions` and the first export `main`. `CellsAdmission.of_lowerPublic` obtains it
  from an accepted `lowerPublic`; `cells_lowerNative_parts` also gives the program's shape.
* What the admission gives: the source functions lowered by `Rt.NatCells.functions` under
  `cellsTablesOf` (`CellsAdmission.functions`), the word-defined registers checked
  (`CellsAdmission.wordDefs`), and the library facts (`CellsAdmission.libraryOk`).
* `cx_init` is at `lowered.runtime.init` (`cells_accepted_init`), and running it gives the cells
  relation over the empty heap (`CellsHeapState.init`); placing a root's
  naturals with `Rt.placeNatArgs` keeps the relation (`CellsHeapState.place`). -/

set_option autoImplicit false

namespace IxCC.Cfg.Rc.Proof.Array.Cells

open IxCC IxCC.Cfg.Rc IxCC.Cfg.Rc.Native IxCC.Cfg.Rc.Native.Spec
open IxCC.Rt.Rc.Procs (AddressMap valueWord Slot)
open IxCC.Rt.Rc.Array (ListLayout)

/-! ## The tables of the compile -/

/-- The slow table `lowerFunctions` lowers with: the entries of `slow`, the library they reach,
the increment wrapper and the packed `w64` `ensureUnique` wrapper. -/
def cellsSlow (F : Fir.Program) (P : Program) (slow : Rt.NatCells.NatSlow) :
    Rt.NatCells.NatSlow :=
  { slow with
    library := (NatCells.reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains
    inc := some (layoutOf P).incWrapper
    dec := some (layoutOf P).decWrapper
    freeLeaf := some (ArrayNative.freeLeafId (layoutOf P))
    unique := some (ArrayUniq.ensureUniqId (layoutOf P) (.packed .w64)) }

/-- The cell tables the source functions of a cells compile are lowered with. -/
def cellsTablesOf (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) : Rt.NatCells.CellTables :=
  NatCells.lowerTables F (layoutOf P) (cellsArrL F) (cellsW F P) (consumed P pairs) slow

theorem cellsTablesOf_eq (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    cellsTablesOf F P pairs slow =
      NatCells.cellTables (layoutOf P) (cellsL F P) (consumed P pairs) (cellsSlow F P slow)
        (NatCells.boundedRegs (cellsArrL F) F) (NatCells.boundedRegs63 (cellsArrL F) F) :=
  rfl

theorem cellsTablesOf_slow (F : Fir.Program) (P : Program) (pairs : List (Nat × Cfg.Fun))
    (slow : Rt.NatCells.NatSlow) :
    (cellsTablesOf F P pairs slow).slow = cellsSlow F P slow :=
  rfl

/-- A call whose callee is distinct from `slow.inc`, `slow.dec`, and `slow.freeLeaf` is never
elided as an RC count marker. -/
theorem isElidedRcCall_false_of_ne {R : Rt.NatCells.CellTables} {f g : Nat}
    {as : List Fir.Arg} (hinc : R.slow.inc ≠ some g) (hdec : R.slow.dec ≠ some g)
    (hfree : R.slow.freeLeaf ≠ some g) :
    Rt.NatCells.isElidedRcCall R f g as = false := by
  unfold Rt.NatCells.isElidedRcCall
  rcases as with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest⟩⟩⟩
  · rfl
  · cases a with
    | var _ => simp [hdec, hfree]
    | _ => rfl
  · cases a with
    | var _ => simp [hinc]
    | _ => rfl
  · cases a <;> rfl

/-- A call under `cellsTablesOf` whose callee is distinct from `incWrapper`, `decWrapper`, and
`freeLeafId` is never elided as an RC count marker. -/
theorem isElidedRcCall_cellsTablesOf_of_ne {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f g : Nat}
    {as : List Fir.Arg}
    (hinc : (g : Nat) ≠ (layoutOf P).incWrapper) (hdec : (g : Nat) ≠ (layoutOf P).decWrapper)
    (hfree : (g : Nat) ≠ ArrayNative.freeLeafId (layoutOf P)) :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f g as = false :=
  isElidedRcCall_false_of_ne
    (fun h => hinc (Option.some.inj h).symm)
    (fun h => hdec (Option.some.inj h).symm)
    (fun h => hfree (Option.some.inj h).symm)

/-- A source function call (`g < P.base.size`) is never elided as an RC marker. -/
theorem isElidedRcCall_cellsTablesOf_of_lt {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f g : Nat}
    {as : List Fir.Arg} (hg : g < P.base.size) :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f g as = false := by
  refine isElidedRcCall_cellsTablesOf_of_ne ?_ ?_ ?_
  · exact Nat.ne_of_lt hg
  · exact Nat.ne_of_lt (Nat.lt_succ_of_lt hg)
  · intro h
    have h' : g = (layoutOf P).init + 3 + 117 := h
    simp only [Layout.init, Layout.incProc, layoutOf] at h'
    omega

/-- An `ensureUnique` wrapper call is never elided as an RC marker. -/
theorem isElidedRcCall_cellsTablesOf_ensureUniq {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f : Nat}
    {k : Rt.Rc.Array.ElemKind} {as : List Fir.Arg} :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f
      (ArrayUniq.ensureUniqId (layoutOf P) k) as = false := by
  have hlt5 := ArrayUniq.elemKindIndex_lt k
  refine isElidedRcCall_cellsTablesOf_of_ne ?_ ?_ ?_
  · intro h
    have h' : (layoutOf P).init + 115 + ArrayUniq.elemKindIndex k = (layoutOf P).sourceCount := h
    simp only [Layout.init, Layout.incProc] at h'
    omega
  · intro h
    have h' : (layoutOf P).init + 115 + ArrayUniq.elemKindIndex k =
        (layoutOf P).sourceCount + 1 := h
    simp only [Layout.init, Layout.incProc] at h'
    omega
  · intro h
    have h' : (layoutOf P).init + 115 + ArrayUniq.elemKindIndex k = (layoutOf P).init + 3 + 117 := h
    omega

/-- An allocation wrapper call (`idx < (layoutOf P).ctors.length`) is never elided as an RC
marker. -/
theorem isElidedRcCall_cellsTablesOf_alloc {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f idx : Nat}
    {as : List Fir.Arg} (hidx : idx < (layoutOf P).ctors.length) :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f
      ((layoutOf P).allocWrapper idx) as = false := by
  refine isElidedRcCall_cellsTablesOf_of_ne ?_ ?_ ?_
  · intro h
    have h' : (layoutOf P).sourceCount + 2 + idx = (layoutOf P).sourceCount := h
    omega
  · intro h
    have h' : (layoutOf P).sourceCount + 2 + idx = (layoutOf P).sourceCount + 1 := h
    omega
  · intro h
    have h' : (layoutOf P).sourceCount + 2 + idx = (layoutOf P).init + 3 + 117 := h
    simp only [Layout.init, Layout.incProc] at h'
    omega

/-- Any call at or above `arrReuseBase` (`reset`/`reuse` wrappers) is never elided as an RC
marker. -/
theorem isElidedRcCall_cellsTablesOf_ge_reuse {F : Fir.Program} {P : Program}
    {pairs : List (Nat × Cfg.Fun)} {slow : Rt.NatCells.NatSlow} {f g : Nat}
    {as : List Fir.Arg} (hge : ArrayNative.arrReuseBase (layoutOf P) ≤ g) :
    Rt.NatCells.isElidedRcCall (cellsTablesOf F P pairs slow) f g as = false := by
  have hge' : (layoutOf P).init + 3 + 128 ≤ g := hge
  refine isElidedRcCall_cellsTablesOf_of_ne ?_ ?_ ?_
  · intro h
    have h' : g = (layoutOf P).sourceCount := h
    simp only [Layout.init, Layout.incProc] at hge'
    omega
  · intro h
    have h' : g = (layoutOf P).sourceCount + 1 := h
    simp only [Layout.init, Layout.incProc] at hge'
    omega
  · intro h
    have h' : g = (layoutOf P).init + 3 + 117 := h
    omega

/-! ## The admission -/

/-- **The checks of a cells compile** (`ArrayInline.lowerNative … true slow`), at the layout it
uses: the scoped gate at `natCells := true`, the constructor and list-layout checks, the cell
array layout, the library refusals, the consumption over `cellsL F P` (result `pairs`), the
lowering of the source functions (`NatCells.lowerFunctions`, result `functions`: definitions
unique, word-defined registers checked, packed stores and `toList`s refused, no word boxed at a
tagged position, entries without raw parameters or result), and the first export `main`. -/
structure CellsAdmission (F : Fir.Program) (bodies : Src.NatMap Own.Plain.Code) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (uniqs : Own.Plain.UniqSigs) (ll : ListLayout)
    (slow : Rt.NatCells.NatSlow) (main : Nat) (pairs : List (Nat × Cfg.Fun))
    (functions : List Lir.Func) : Prop where
  scopedProgram : checkScopedProgramN true F bodies P borrows uniqs = true
  noArrCtor : (!P.base.ctors.any (·.key == .arr)) = true
  noArrNatZero : P.base.known.natZero ≠ some .arr
  noArrNatSucc : P.base.known.natSucc ≠ some .arr
  listLayoutOk : ll.ok = true
  listMatch : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
    ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) = true
  switches : Rt.checkSwitches P.base = .ok ()
  exportsHead : P.base.exports.head? = some main
  ctorLayouts : (layoutOf P).ctors.all (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) = true
  arrLayoutOk : Raw.arrLayoutOk F (cellsArrL F) = true
  library : NatCells.libraryRefusal F (cellsArrL F) (cellsW F P) slow = none
  consuming : ArrayNative.consumeAll P (cellsL F P) (arrUniqSetsOf F bodies borrows uniqs true)
    true true = .ok pairs
  lowering : NatCells.lowerFunctions F (layoutOf P) (cellsArrL F) (cellsW F P) (consumed P pairs)
    slow P.base.size = .ok functions

/-- The `PtrEq` instrumentation plan of a cells compile. -/
def cellsPtrEqPlan (F : Fir.Program) (P : Program) (borrows : Own.Plain.BorrowSigs)
    (slow : Rt.NatCells.NatSlow) : List PtrEq.PtrEqEntry :=
  PtrEq.buildPlan F (cellsL F P) borrows
    ((NatCells.reachFrom F (Rt.NatCells.natPrims.filterMap slow.entry)).contains)
    (cellsW F P).ret

/-- The `PtrEq`-instrumented source functions of a cells compile. -/
def cellsInstFuncs (F : Fir.Program) (P : Program) (borrows : Own.Plain.BorrowSigs)
    (slow : Rt.NatCells.NatSlow) (functions : List Lir.Func) : List Lir.Func :=
  PtrEq.instrumentFuncs (layoutOf P) (cellsPtrEqPlan F P borrows slow) functions

@[simp] theorem cellsInstFuncs_length (F : Fir.Program) (P : Program)
    (borrows : Own.Plain.BorrowSigs) (slow : Rt.NatCells.NatSlow) (functions : List Lir.Func) :
    (cellsInstFuncs F P borrows slow functions).length = functions.length :=
  PtrEq.instrumentFuncs_length _ _ _

/-- The program of a cells compile before its root wrappers: the lowered source functions, the
runtime procedures, the source-function fast paths and the specialised release, split. -/
def cellsBase (P : Program) (functions : List Lir.Func) (main : Nat) (ll : ListLayout) :
    Lir.Program :=
  (ArrayInline.finishProgram (layoutOf P) (ArrayNative.rawProgram (layoutOf P) functions main ll)).splitCriticalEdges

theorem cellsBase_size_of_length {P : Program} {f1 f2 : List Lir.Func}
    (hlen : f1.length = f2.length) (main : Nat) (ll : ListLayout) :
    (cellsBase P f1 main ll).funcs.size = (cellsBase P f2 main ll).funcs.size := by
  simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.size_map,
    ArrayInline.finishProgram, FastDecArr.install, ArrayInline.inlineProgram_eq_mapIdx,
    Array.size_mapIdx, ArrayNative.rawProgram, List.size_toArray, List.length_append, hlen]

theorem cellsBase_inst_size (F : Fir.Program) (P : Program) (borrows : Own.Plain.BorrowSigs)
    (slow : Rt.NatCells.NatSlow) (functions : List Lir.Func) (main : Nat) (ll : ListLayout) :
    (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll).funcs.size =
      (cellsBase P functions main ll).funcs.size :=
  cellsBase_size_of_length (cellsInstFuncs_length F P borrows slow functions) main ll

/-- **An accepted cells `lowerNative`**: its checks (`CellsAdmission`) and its program, the root
wrappers of the exported roots `rs` (a sublist of `rootsOf config P`) appended to `cellsBase`
over the `PtrEq`-instrumented source functions. -/
theorem cells_lowerNative_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Rt.Lowered}
    (accepted : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ main pairs functions rs,
      CellsAdmission F bodies P borrows uniqs ll slow main pairs functions ∧
      rs.Sublist (rootsOf config P) ∧
      lowered.program =
        NatCells.wrapRoots (layoutOf P) (consumed P pairs) rs
          (cellsBase P (cellsInstFuncs F P borrows slow functions) main ll) ∧
      lowered.roots = NatCells.wrappedRoots (cellsBase P functions main ll).funcs.size rs ∧
      lowered.init = (layoutOf P).init ∧
      lowered.natPow = (layoutOf P).init + 1 ∧
      lowered.natGcd = (layoutOf P).init + 2 ∧
      lowered.program.check = .ok () := by
  unfold ArrayInline.lowerNative at accepted
  simp only [↓reduceIte, bind, Except.bind, pure, Except.pure] at accepted
  cases hsc : checkScopedProgramN true F bodies P borrows uniqs with
  | false => simp [hsc, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hsc, ↓reduceIte] at accepted
  cases hna : (!P.base.ctors.any (·.key == .arr)) with
  | false => simp [hna, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hna, ↓reduceIte] at accepted
  cases hkn : (P.base.known.natZero != some .arr && P.base.known.natSucc != some .arr) with
  | false => simp [hkn, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hkn, ↓reduceIte] at accepted
  simp only [Bool.and_eq_true, bne_iff_ne] at hkn
  cases hll : ll.ok with
  | false => simp [hll, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hll, ↓reduceIte] at accepted
  cases hlm : ((!F.hasToList && (Fir.listCtors P.base.ctors P.base.known).isNone) ||
      ArrayNative.listLayoutMatches P.base.ctors P.base.known ll) with
  | false => simp [hlm, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hlm, ↓reduceIte] at accepted
  cases hsw : Rt.checkSwitches P.base with
  | error _ => simp [hsw, Except.mapError] at accepted
  | ok u =>
  cases u
  simp only [hsw, Except.mapError] at accepted
  cases hm : P.base.exports.head? with
  | none => simp [hm, throw, throwThe, MonadExceptOf.throw] at accepted
  | some main =>
  simp only [hm] at accepted
  cases hok : (P.base.ctors.filter (fun c => c.arity > 0)).all
      (fun c => (Rt.Rc.CellLayout.ofFields c.arity c.tag).ok) with
  | false => simp [hok, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hok, ↓reduceIte] at accepted
  cases hal : Raw.arrLayoutOk F (ArrayNative.verifiedArrLayoutCells F) with
  | false => simp [hal, throw, throwThe, MonadExceptOf.throw] at accepted
  | true =>
  simp only [hal, ↓reduceIte] at accepted
  cases hlib : NatCells.libraryRefusal F (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F)) slow with
  | some why => simp [hlib, throw, throwThe, MonadExceptOf.throw] at accepted
  | none =>
  simp only [hlib] at accepted
  cases hca : ArrayNative.consumeAll P
      (NatCells.cellsLayout
        (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
          (ArrayNative.verifiedArrLayoutCells F))
        (ArrayNative.verifiedArrLayoutCells F))
      (DropUniq.collectAll F bodies borrows uniqs (Own.Plain.ownSigs F bodies borrows uniqs true))
      true true with
  | error _ => simp [hca] at accepted
  | ok pairs =>
  simp only [hca] at accepted
  cases hfn : NatCells.lowerFunctions F ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
      (ArrayNative.verifiedArrLayoutCells F)
      (WordDefs.checkedWordDefs P.base ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.verifiedArrLayoutCells F))
      { P.base with funs := Src.NatMap.ofList pairs } slow P.base.size with
  | error _ => simp [hfn] at accepted
  | ok funcs =>
  simp only [hfn] at accepted
  split at accepted
  · cases accepted
  next u' hchk =>
  cases u'
  simp only [Except.ok.injEq] at accepted
  subst lowered
  refine ⟨main, pairs, funcs, _, ⟨hsc, hna, hkn.1, hkn.2, hll, hlm, hsw, hm, hok, hal, hlib, hca,
    hfn⟩, ?_, rfl, ?_, rfl, rfl, rfl, hchk⟩
  · first
      | exact List.Sublist.refl _
      | exact List.filter_sublist _
      | exact List.filter_sublist
  · generalize hinst : PtrEq.instrumentFuncs _ _ funcs = instFuncs
    have hlenInst : instFuncs.length = funcs.length := hinst ▸ PtrEq.instrumentFuncs_length _ _ _
    rw [show (ArrayInline.finishProgram ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
        (ArrayNative.rawProgram ⟨P.base.size, P.base.ctors.filter (fun c => c.arity > 0)⟩
          instFuncs main ll)).splitCriticalEdges.funcs.size =
        (cellsBase P funcs main ll).funcs.size from
      cellsBase_size_of_length hlenInst main ll]

/-- **An accepted cells `lowerPublic`** is its `lowerNative` with `cx_drop` appended. -/
theorem cells_lowerPublic_parts {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ original, ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow = .ok original ∧
      lowered = Public.Spec.assemble original (layoutOf P) ∧
      lowered.runtime.program.check = .ok () := by
  unfold ArrayInline.lowerPublic at accepted
  cases hn : ArrayInline.lowerNative config F bodies P borrows uniqs ll true slow with
  | error _ => simp [hn, bind, Except.bind] at accepted
  | ok original =>
    simp only [hn, bind, Except.bind, pure, Except.pure] at accepted
    cases hc : (Public.Spec.assemble original (layoutOf P)).runtime.program.check with
    | error _ =>
      simp [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted; cases accepted
    | ok u =>
      cases u
      simp only [Public.Spec.assemble, layoutOf] at hc
      rw [hc] at accepted
      simp only [Except.ok.injEq] at accepted
      subst lowered
      exact ⟨original, rfl, rfl, hc⟩

/-- **The admission of an accepted cells `lowerPublic`.** -/
theorem CellsAdmission.of_lowerPublic {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered) :
    ∃ main pairs functions, CellsAdmission F bodies P borrows uniqs ll slow main pairs functions := by
  obtain ⟨original, native, -, -⟩ := cells_lowerPublic_parts accepted
  obtain ⟨main, pairs, functions, -, adm, -⟩ := cells_lowerNative_parts native
  exact ⟨main, pairs, functions, adm⟩

/-! ## What the admission gives -/

section
variable {F : Fir.Program} {bodies : Src.NatMap Own.Plain.Code} {P : Program}
  {borrows : Own.Plain.BorrowSigs} {uniqs : Own.Plain.UniqSigs} {ll : ListLayout}
  {slow : Rt.NatCells.NatSlow} {main : Nat} {pairs : List (Nat × Cfg.Fun)}
  {functions : List Lir.Func}

/-- The source functions are lowered by `Rt.NatCells.functions` under `cellsTablesOf`, and there is
one per source function. -/
theorem CellsAdmission.lowered
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    Rt.NatCells.functions (cellsTablesOf F P pairs slow) (consumed P pairs)
      (List.range P.base.size) = .ok functions ∧ functions.length = P.base.size := by
  have h := (NatCells.lowerFunctions_spec adm.lowering).2.2
  exact ⟨h, by simpa using (functions_spec h).1⟩

/-- The word-defined registers pass their check, and no word is boxed at a tagged position. -/
theorem CellsAdmission.wordDefs
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    WordDefs.checkWordDefs (consumed P pairs) (layoutOf P) (cellsArrL F) (cellsW F P) = true ∧
    NatCells.wordBoxingRefusal F (cellsTablesOf F P pairs slow).toRawTables (cellsL F P) (cellsW F P)
      (consumed P pairs) P.base.size = none :=
  let h := NatCells.lowerFunctions_spec adm.lowering
  ⟨h.1, h.2.1⟩

/-- The library facts: `LibraryOk` over the compile's layout, and the library and the program's
side closed under calls. -/
theorem CellsAdmission.libraryOk
    (adm : CellsAdmission F bodies P borrows uniqs ll slow main pairs functions) :
    NatCells.LibraryOk F (cellsArrL F) (cellsW F P) slow ∧
      NatCells.Closed F (NatCells.libSet F slow) ∧ NatCells.Closed F (NatCells.userSet F slow) :=
  ⟨NatCells.libraryRefusal_sound adm.library,
    NatCells.libSet_closed (NatCells.scoped_dense adm.scopedProgram) slow,
    NatCells.userSet_closed (NatCells.scoped_dense adm.scopedProgram) slow⟩

end

/-! ## The initial heap -/

/-- `cx_init` is at `lowered.runtime.init` in an accepted cells program. -/
theorem cells_accepted_init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered) :
    lowered.runtime.program.funcs[lowered.runtime.init]? = some Rt.Procs.cxInit := by
  obtain ⟨original, native, rfl, _⟩ := cells_lowerPublic_parts accepted
  obtain ⟨main, pairs, funcs, rs, adm, -, hprog, -, hinit, -⟩ := cells_lowerNative_parts native
  have hlen : (cellsInstFuncs F P borrows slow funcs).length = (layoutOf P).sourceCount := by
    rw [cellsInstFuncs_length]; exact adm.lowered.2
  generalize cellsInstFuncs F P borrows slow funcs = instFuncs at hprog hlen
  have hbase : (cellsBase P instFuncs main ll).funcs[(layoutOf P).init]? = some Rt.Procs.cxInit := by
    have hge : (layoutOf P).sourceCount ≤ (layoutOf P).init := by
      simp only [Layout.init, Layout.incProc]; omega
    have hraw : (ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs[(layoutOf P).init]? =
        some Rt.Procs.cxInit := by
      have h1 := arrRaw_init (l := layoutOf P) (funcs := instFuncs) hlen main ll
      have hlt : (layoutOf P).init < (ArrayNative.rawProgram (layoutOf P) instFuncs main ll).funcs.size := by
        simp only [ArrayNative.rawProgram, ArrayNative.wrappers, ArrayNative.procedures,
          ArrayNative.arrayProcs, Layout.init, Layout.incProc, List.size_toArray,
          List.length_append, List.length_cons, List.length_nil, List.length_map,
          List.length_zipIdx]
        omega
      rw [rawPublicArrProgram, Array.getElem?_push_lt hlt] at h1
      rw [Array.getElem?_eq_getElem hlt]
      exact h1
    have hneInit : (layoutOf P).init ≠ (layoutOf P).decProc := by
      simp only [Layout.init, Layout.decProc, Layout.incProc]; omega
    have hinl : (ArrayInline.finishProgram (layoutOf P)
        (ArrayNative.rawProgram (layoutOf P) instFuncs main ll)).funcs[(layoutOf P).init]? =
        some Rt.Procs.cxInit := by
      rw [ArrayInline.finishProgram_get_ne (layoutOf P) _ hneInit,
        ArrayInline.inlineProgram_get_ge (layoutOf P) _ hge]
      exact hraw
    simp only [cellsBase, Lir.Program.splitCriticalEdges_eq, Array.getElem?_map, hinl,
      Option.map_some, Public.Spec.cxInit_split]
  have hlt := (Array.getElem?_eq_some_iff.mp hbase).1
  have lookup : original.program.funcs[original.init]? = some Rt.Procs.cxInit := by
    rw [hprog, hinit]
    simp only [NatCells.wrapRoots]
    rw [Array.getElem?_append_left (by simp; omega), Array.getElem?_append_left hlt]
    exact hbase
  exact (Public.Spec.assemble_existing original (layoutOf P)
    (Array.getElem?_eq_some_iff.mp lookup).1).trans lookup

open IxCC.Rt IxCC.Rt.Proof IxCC.Lir IxCC.Rt.Rc IxCC.Rt.Rc.Procs IxCC.Rt.Rc.Procs.Init in
/-- `cx_init` run on a valid region leaves the allocator ready over the empty heap at
`Heap true`, with the arena no larger than the region. -/
theorem cxInit_ready_extent_cells {q : Lir.Program} {g : FunId}
    (hq : q.funcs[g]? = some Procs.cxInit) (hmain : q.main = g)
    {size budget ctx : Word} {mem : X86.Memory}
    (hok : RegionOk ctx size) (hreg : LirRegion mem ctx size) :
    ∃ left mem' base limit,
      (∀ k, Lir.eval q k [size, budget] mem ctx = .ok ([left], mem')) ∧
      InitPost ctx budget mem mem' ∧
      Gen.AllocatorReady maxClass ({ cells := #[] } : Own.Heap true) (fun _ => none) mem'
        (fun _ => 0) ctx base base limit [] (fun _ => []) ∧
      limit.toNat - base.toNat ≤ size.toNat := by
  obtain ⟨left, mem', base, limit, run, post, ready⟩ :=
    Gen.Init.cxInit_ready (nc := true) (cmax := maxClass) hq hmain hok hreg
  rcases cxInit_cases_exact hq hmain size budget ctx mem with ⟨_, bad⟩ | ⟨_, good⟩
  · exact False.elim (bad hok)
  obtain ⟨left', exactMem, exactRun, _, exactEq⟩ := good hreg
  have memEq : mem' = exactMem :=
    congrArg Prod.snd (Sem.Result.ok.inj ((run 0).symm.trans (exactRun 0)))
  have initialized : mem' = initMemory mem ctx size budget := memEq.trans exactEq
  have hc : 64 ≤ ctx.toNat := by
    obtain ⟨_, _, hh⟩ := post.heap
      {ctors := [], known := {}, bools := none, natPow := 0, natGcd := 0}
    exact hh.ctxLo
  have hb : (ctx - 64).toNat = ctx.toNat - 64 := ctx_sub_toNat hc (by decide)
  have hreglim := hok.2.2
  have hfit : ctx.toNat + 576 < 2 ^ 64 := by
    have hmin : 4096 ≤ size.toNat := hok.2.1
    omega
  have expected := initMemory_limit (budget := budget) hok hreg hc hfit
  rw [← initialized] at expected
  have actual := ready.limit_word
  rw [limitAddress_eq] at actual
  have limitEq : limit = ctx - 64 + size := Except.ok.inj (actual.read64.symm.trans expected.read64)
  refine ⟨left, mem', base, limit, run, post, ready, ?_⟩
  rw [limitEq, add_word_toNat, Nat.mod_eq_of_lt (by omega)]
  have lower := ready.context_before
  omega

/-- **The cells relation after `cx_init`**: the empty heap at `Heap true`, no root. -/
theorem CellsHeapState.init {config : Rt.Config} {F : Fir.Program}
    {bodies : Src.NatMap Own.Plain.Code} {P : Program} {borrows : Own.Plain.BorrowSigs}
    {uniqs : Own.Plain.UniqSigs} {ll : ListLayout} {slow : Rt.NatCells.NatSlow}
    {lowered : Public.Lowered}
    (accepted : ArrayInline.lowerPublic config F bodies P borrows uniqs ll true slow = .ok lowered)
    (pairs : List (Nat × Cfg.Fun)) {size budget context : Lir.Word} {memory : X86.Memory}
    (region : Rt.Proof.RegionOk context size) (readable : Rt.Proof.LirRegion memory context size) :
    ∃ left initialized base limit,
      (∀ clock, Lir.eval { lowered.runtime.program with main := lowered.runtime.init }
        clock [size, budget] memory context = .ok ([left], initialized)) ∧
      Rt.Proof.InitPost context budget memory initialized ∧
      CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) initialized (fun _ => 0) []
        context base base limit size.toNat [] (fun _ => []) := by
  obtain ⟨left, initialized, base, limit, execution, post, ready, extent⟩ :=
    cxInit_ready_extent_cells (q := { lowered.runtime.program with main := lowered.runtime.init })
      (cells_accepted_init accepted) rfl region readable
  refine ⟨left, initialized, base, limit, execution, post, CellsHeapState.of_arr
    ⟨?_, Own.Rc.heapOk_empty, arrHeapCtorOk_empty _, extent⟩
    (PackedLitsAt.of_noArr fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)⟩
  exact ready.toUnified (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)

/-- Placing naturals keeps a property of the live bodies that every canonical leaf cell has. -/
theorem placeNats_bodies {Q : Own.Body → Prop}
    (hQ : ∀ n, Own.natCellMin ≤ n → Q (Own.natBody n)) :
    ∀ (ns : List Nat) (H : Own.Heap true),
      (∀ l rc m b, H.cell? l = some (.live rc m b) → Q b) →
      ∀ l rc m b, (placeNats H ns).2.cell? l = some (.live rc m b) → Q b
  | [], _, h => h
  | n :: ns, H, h => by
    show ∀ l rc m b, (placeNats (Own.Plain.placeNat H n).2 ns).2.cell? l = some (.live rc m b) → Q b
    generalize hpn : Own.Plain.placeNat H n = p
    obtain ⟨r, H''⟩ := p
    obtain ⟨-, hkeep, hnew⟩ := placeNat_cells hpn
    refine placeNats_bodies hQ ns H'' ?_
    intro l rc m b hc
    by_cases hl : l < H.size
    · rw [hkeep l hl] at hc
      exact h l rc m b hc
    · have hb := hnew l rc m b hc (Nat.le_of_not_lt hl)
      subst hb
      refine hQ n ?_
      by_cases hn : n < 2 ^ 63
      · rw [placeNat_small H hn] at hpn
        cases hpn
        exact absurd (Own.Proof.cell?_some hc) hl
      · simp only [Own.natCellMin]
        omega

/-- **Placing a root's naturals** (`Rt.placeNatArgs`, as `Rt.Loaded.callBig` does) after
`cx_init` realises the model's placement `placeNats {} ns`, every placed value named by its
argument word and owned by the root, and keeps the cells relation with the placed values as the
roots. -/
theorem CellsHeapState.place {P : Program} {pairs : List (Nat × Cfg.Fun)} {mem : X86.Memory}
    {ctx base limit : Lir.Word} {regionBytes : Nat} {ns : List Nat} {ws : List Lir.Word}
    {mem' : X86.Memory}
    (h : CellsHeapState P pairs ({} : Own.Heap true) (fun _ => none) mem (fun _ => 0) [] ctx base
      base limit regionBytes [] (fun _ => []))
    (hp : Rt.placeNatArgs ctx mem ns = some (ws, mem')) :
    ∃ (vs : List Own.RVal) (H' : Own.Heap true) (addresses' : AddressMap) (bump' : Lir.Word)
      (slots' : List Slot),
      placeNats ({} : Own.Heap true) ns = (vs, H') ∧
      Rt.Proof.ListRel (fun v w => valueWord addresses' v = some w) vs ws ∧
      CellsHeapState P pairs H' addresses' mem' (fun _ => 0) vs ctx base bump' limit regionBytes
        slots' (fun _ => []) := by
  obtain ⟨vs, H', addresses', bump', slots', hplace, hwords, ready, hHok, -⟩ :=
    placeNatArgs_ready (fun _ => rfl) h.arr.ready h.arr.ordered hp
  have hbodies : ∀ {Q : Own.Body → Prop}, (∀ n, Own.natCellMin ≤ n → Q (Own.natBody n)) →
      ∀ l rc m b, H'.cell? l = some (.live rc m b) → Q b := fun hQ l rc m b hc => by
    have := placeNats_bodies hQ ns ({} : Own.Heap true)
      (fun _ _ _ _ hc => by simp [Own.Heap.cell?] at hc)
    rw [hplace] at this
    exact this l rc m b hc
  have hfields : ∀ (tables : RTables) n, ∀ value ∈ (Own.natBody n).fields,
      ArrValueCtorOk tables value := by
    intro tables n value hv
    simp only [Own.natBody, List.mem_singleton] at hv
    subst hv
    trivial
  have hnotArr : ∀ n, (Own.natBody n).ctor ≠ Fir.arrInfo (Own.natBody n).fields.length := by
    intro n
    simp [Own.natBody, Own.natInfo, Fir.arrInfo]
  refine ⟨vs, H', addresses', bump', slots', hplace, hwords, CellsHeapState.of_arr ⟨?_, hHok,
    fun l rc m b hc => hbodies (fun n hn => ⟨.inr (.inr ⟨n, rfl, hn⟩), hfields _ n⟩) l rc m b hc,
    h.arr.extent⟩ (PackedLitsAt.of_noArr fun l rc m b hc =>
      hbodies (Q := fun b => b.ctor ≠ Fir.arrInfo b.fields.length) (fun n _ => hnotArr n)
        l rc m b hc)⟩
  exact ready.congr_external (funext fun k => by simp [Own.Rc.holdRoots, Own.Rc.refsIn])

end IxCC.Cfg.Rc.Proof.Array.Cells
